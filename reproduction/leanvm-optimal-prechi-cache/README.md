# Optimal single-step pre-chi caching for the stable Keccak prover

The 24 pre-chi states are numbered 1 through 24. The pinned implementation retains all 24 and the initial input in every held 512-instance block. This modification keeps round 1, evicts selected other rounds, and restores each evicted round once from its immediately preceding retained pre-chi state. The product, skip and table passes all read the same materialized layer. Each worker fuses chi, iota, theta, rho and pi across one bit position at a time, carrying the five previous column parities. Restoring a slice allocates one output and uses bounded stack arrays for columns and lanes. Original code and licenses come from the [pinned leanVM revision](https://github.com/leanEthereum/leanVM/tree/daa959283d51d0c63bb85b475db02f271df5ba84).

| Commitment depth | Retained slices | Maximum retained plus current layer | Restored slices per proof |
|---:|---:|---:|---:|
| 1 | 24 | 24 | 0 |
| 2 | 14 | 19 | 10 |
| 3 | 12 | 16 | 12 |
| 4 | 13 | 16 | 11 |
| 6 | 13 | 15 | 11 |
| 8 | 13 | 15 | 11 |
| 12 | 13 | 14 | 11 |
| 24 | 12 | 13 | 12 |

Multiply slice counts by 12,800 u64 words and the number of held blocks. At depth 24 this reduces the layer peak from 2,560,000 to 1,331,200 trace bytes per held block. The constructor uses one more full slice per worker than the retained layout. It fits the displayed layer peak for depths above 1. At depth 1 the constructor can reach 25 slices per concurrently built block. The reported counts cover the trace buffers. The commitment, sumcheck tables, metadata, small fixed-size kernel arrays and allocator overhead have separate costs.

For one-step restoration the omitted rounds cannot be consecutive and the first round must remain in memory. Thus at most twelve rounds can be omitted. At twelve omissions, every even round must be omitted. For a fixed omission count, dividing it among the depth's layer cohorts gives a second ceiling bound on simultaneous reconstruction. The Lean proof combines these bounds and exhibits a layout reaching the minimum. Among layouts tied on layer peak it minimizes total restorations. It also proves that reading the packed cache yields the official EthLib pre-chi state for every input and all 24 rounds. The Python search enumerates the layouts independently.

## Reproduce

Apply the patch in a clean checkout of leanVM at commit `daa959283d51d0c63bb85b475db02f271df5ba84`. Use that project's Rust toolchain and dependency lockfile.

```sh
git apply --check compact-witness.patch
git apply compact-witness.patch
cargo test --locked --release -p stable_keccak_gkr --lib -- --nocapture
cargo test --locked --release -p stable_keccak_gkr --lib compact_replay_timing -- --ignored --nocapture
python3 frontier.py
```

The patch contains two prover modules and tests. The normal suite passed 10 tests. An additional paired benchmark ran separately. The differential test compared 88,473,600 individual u64 reads across 72 batch and depth combinations, including empty inputs, shared padding, block boundaries and nonzero arbitrary words past the real inputs in the final written block. It checked actual u64 vector capacities at every layer. A second test compared the openings and proof stream against the dense reference at every supported depth.

## Timing on the test machine

Five measured passes per variant followed warmup. Execution order alternated with four workers on the same pinned release build. Each pair produced identical GKR openings and proof streams. Times below are medians in milliseconds.

| Instances | Depth | Pinned rebuild | Compact rebuild | Pinned GKR reduction | Compact GKR reduction |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 2 | 0.788 | 0.623 | 106.228 | 106.173 |
| 4,096 | 4 | 1.425 | 1.219 | 384.546 | 387.817 |
| 4,096 | 8 | 1.252 | 1.241 | 387.054 | 387.911 |
| 8,192 | 12 | 2.449 | 2.406 | 782.783 | 777.228 |
| 8,192 | 24 | 2.433 | 2.189 | 779.130 | 775.227 |

The reduction measurements varied in both directions. The proved improvement is the trace-storage bound. The benchmark covers witness reconstruction and the GKR reduction separately. Full applications also perform commitment and opening work.

# Cache one half of the first stable Keccak field-table round

The first post-skip sumcheck round has to send its polynomial before it learns the challenge. The patch caches the low row and computes the high row in worker scratch. Once the transcript yields the challenge, it regenerates the high row from the witness and binds it into the cached low row. The rest of the post-skip table folds in place. Repeated padding blocks use one representative per segment, including when the claim coordinate is zero.

For 262,144 inputs with commitment depth one, 24 segments of 512 blocks need 12,288 persistent 1,600-element rows at 16 bytes per field element, or 300 MiB. The preceding compact layout needs two such rows per pair, or 600 MiB. Worker scratch, per-segment padding, the witness, and commitments are separate allocations.

In the field-row model, if `p` pairs have no input available for a reread and `r` pairs can regenerate only their high rows, a challenge-independent summary must distinguish at least `|F|^((2p+r)w)` states at row width `w`. Caching both rows of the first group and only the lows of the second attains the bound. The lower bound ranges over arbitrary field rows and requires correctness at both challenges zero and one. Witness-generated rows can have additional structure.

The selected theorem checks all three field-score coordinates, the regenerated rows and the memory bound. `CachedTranscript.lean` additionally composes the first round with the earlier compact tail and proves full adaptive transcript equality for the three-quarter layouts. It can be replayed as one file with Lean 4.36.0 and the project's Mathlib environment. Its last line displays the axioms of `FirstFold.complete`.

## Reproduction

Use a checkout of leanVM at `daa959283d51d0c63bb85b475db02f271df5ba84`. `PARALLEL` and `COMPACT` denote the two earlier reproduction directories. Set `HERE` to this directory. The original prover and all variants use the same deterministic proof fixture and verifier. [Pinned source](https://github.com/leanEthereum/leanVM/tree/daa959283d51d0c63bb85b475db02f271df5ba84) · [Parallel parent](https://github.com/sofakingdom82/keccak-proving/tree/25bbca3bc61916862f5f5765a2cecdbad6cec6a8/reproduction/leanvm-parallel-inplace-gkr-fold) · [Compact parent](https://github.com/sofakingdom82/keccak-proving/tree/8181c8d2e1271c825a6144e1991df38b2923c38e/reproduction/leanvm-keccak-zero-segment-fold)

```sh
cat "$PARALLEL/common-test.rs" >> crates/stable_prover/keccak_gkr/src/tests.rs
export RUSTFLAGS='-C target-cpu=native'
LAYOUT_OUTPUT=/tmp/keccak-original cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
git apply "$PARALLEL/parallel-fold.patch"
git apply "$COMPACT/compact-segments.patch"
git apply --check "$HERE/first-fold.patch"
git apply "$HERE/first-fold.patch"
cargo test --locked --release -p stable_keccak_gkr --lib
LAYOUT_OUTPUT=/tmp/keccak-cached cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
diff -rq /tmp/keccak-original /tmp/keccak-cached
```

Thirteen tests passed. The dense-reference first-round test covers exceptional and ordinary coordinates, all-zero, all-one and random challenges, repeated padding, one surviving row, every stored field entry and both next-round scores. Eight complete proofs at all supported commitment depths verified and matched the original prover byte-for-byte, totaling 1,632,148 bytes. `comparisons.json` records their hashes and the benchmark samples.

## Timing

`benchmark.patch` adds an ignored test containing the preceding first-round implementation. It measures scoring, binding the first challenge, and computing the next score. It excludes witness construction, persistent table allocation, and subsequent rounds. Each run uses four threads and reports an initial warm-up followed by five measured samples.

```sh
git apply "$HERE/benchmark.patch"
for mode in full-cached full-stored padded-cached padded-stored; do
  (
    unset FULL_BATCH STORED_TABLE
    case "$mode" in full-*) export FULL_BATCH=1 ;; esac
    case "$mode" in *-stored) export STORED_TABLE=1 ;; esac
    cargo test --locked --release -p stable_keccak_gkr --lib table::tests::measure_first_round -- --ignored --exact --nocapture
  )
done
```

The local median first-round times for a full 16,384-input batch were 315.5 ms with both rows stored and 484.3 ms with one cached row. For 4,097 inputs at the same padded capacity they were 131.9 ms and 201.2 ms. The respective persistent tables were 37.5 MiB and 18.75 MiB. The actual checksum agreed in each comparison. These are single-machine first-round measurements.

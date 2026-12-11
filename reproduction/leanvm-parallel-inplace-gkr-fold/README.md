# One-table parallel folding for the stable Keccak prover

The pinned stable prover allocates two field-element vectors for the sumcheck rounds after the skip. The second vector holds half as many rows as the first. This patch stores each 1,600-element row at its bit-reversed logical index. Each round writes its result in the lower half of the current active prefix. This removes the second vector across all layers. The production change is confined to the stable prover’s table module. [Pinned leanVM implementation](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/table.rs)

For an active table with four quarters, a task at the same offset in each quarter takes the first and third rows as one interpolation pair, and the second and fourth rows as the other. The first and second output rows are logical neighbors. The same worker can therefore accumulate their zero and infinity scores immediately, using the bit-reversed logical index to look up the equality weight. When a claim coordinate is zero, the prover reads the active upper half for the extra round value. The last interpolation produces a single row.

| Inputs | Commit depth | Blocks | Padded segment count | Reference field-table payload | New payload | Saved |
|---:|---:|---:|---:|---:|---:|---:|
| 262,144 | 1 | 512 | 32 | 1,200 MiB | 800 MiB | 400 MiB |

For every shape, multiply 1,600 by the number of 512-instance blocks, the padded segment count and 16 bytes to obtain the exact eliminated payload. The commitment, witness, equality weights, shared padding rows and final copied row have their own allocations. The example is an allocation calculation. The eight differential runs below use smaller batches.

The Lean artifact proves equality of all three score coordinates, the final state row and the adaptive transcript state for arbitrary input rows, weights and challenge responses. It includes worker-order independence, four-quarter disjointness, immediate availability of a worker’s nonlinear score and the word-level implementation of the bit reversal. The formal result compares table algorithms. The Rust integration is checked by differential and verifier tests.

## Reproduce

Use the [pinned source and its original licenses](https://github.com/leanEthereum/leanVM/tree/daa959283d51d0c63bb85b475db02f271df5ba84). In a clean checkout at that revision, set CAPSULE to the absolute path to this directory. Run with the project toolchain on a supported CPU.

```sh
git rev-parse HEAD
cat "$CAPSULE/common-test.rs" >> crates/stable_prover/keccak_gkr/src/tests.rs
export RUSTFLAGS='-C target-cpu=native'
LAYOUT_OUTPUT=/tmp/keccak-fold-reference cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
git apply --check "$CAPSULE/parallel-fold.patch"
git apply "$CAPSULE/parallel-fold.patch"
cargo test --locked --release -p stable_keccak_gkr --lib
LAYOUT_OUTPUT=/tmp/keccak-fold-candidate cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
diff -qr /tmp/keccak-fold-reference /tmp/keccak-fold-candidate
```

The modified suite passed ten tests. Its additional kernel test checks every intermediate field element, every weighted score pair and the frozen upper half for powers of two from 2 to 512 rows, using zero, one and random challenges. The independently built provers produced and verified eight matching serialized proofs, totaling 1,632,148 bytes. The inputs include empty and partially filled batches, and arbitrary spare commitment data.

The proof test uses four threads and times construction of the complete proof. One warm-up and five paired runs were made at each size, alternating which binary ran first. Across the eight cases the change in local median time ranged from 2.5% faster to 3.2% slower. The timing covers other prover stages too. See the proof byte counts, hashes and times in comparisons.json.

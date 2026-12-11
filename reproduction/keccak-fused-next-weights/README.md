# Fused Keccak next-layer weights

The stable GKR prover and verifier build the weights for the following Keccak layer from the eleven position challenges and the batching challenge β. This patch uses one routine for both field implementations at leanEthereum/leanVM commit `daa959283d51d0c63bb85b475db02f271df5ba84`. The verifier already separates the six slice coordinates from the five lane coordinates. We credit that implementation for the factorization. [Original verifier](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/verifier/src/keccak.rs) · [Original stable prover](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/protocol.rs)

For a lane `l`, the β-batched lane scale is `A[l] = L[l] + β (L[l−1] + β L[l−2])`. A shift stays within its five-column row. Write `Z[z]` for the slice equality weights. The 64 products `A[l] Z[z]` sum to `A[l]`. In characteristic two the product at slice zero is the lane scale plus the sum of the other 63 products. The patch writes each product directly at its rotated and permuted position, accumulates the five theta columns and applies their correction to the same output buffer.

## Exact scope of the lower bound

For the mixed cost, one input block contains the six slice challenges and the other contains the five lane challenges and β. Arbitrary separate preprocessing and fixed linear operations are free. Each counted joint scalar may depend on both blocks. This includes arithmetic circuits that count each field multiplication mixing the blocks. The output is the complete 1,600-element transposed weight vector.

At β zero, choose Boolean challenges for one live lane and one slice, or for a padded lane. The padded lane makes a zero vector. Varying the slice between zero and any of the other 63 positions yields 25 × 63 independent mixed differences. The pinned transposed theta, rho and pi map is linear and injective in characteristic two, so its application preserves this dimension. The fused construction attains **1,575** using ordinary products.

The pin's stable prover constructs the eleven-variable equality table with 2,047 scalar products and scatters two scaled weights for each of 1,600 positions. Its count is 5,247, excluding squaring β. The fused prover needs 94 equality-table products, 50 lane-batching products and 1,575 mixed products, for **1,719 per layer**. A proof with 24 GKR layers saves **84,672 products**. The pinned verifier already forms separate equality tables and 25 lane scales. It saves 25 mixed products per layer and now writes the final field table in place. These are arithmetic counts for this update; the timings below include its allocations and additions.

## Differential replay

Use the pinned leanVM checkout with its Rust toolchain. Set `REPRO` to this directory. Build baseline proofs before applying the implementation patch. Each case is verified in the test before its proof bytes are written.

```sh
git apply "$REPRO/proof-fixtures.patch"
export RUSTFLAGS='-C target-cpu=native'
export LAYOUT_OUTPUT=/tmp/weights-before
cargo test --locked --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --ignored --exact
git apply "$REPRO/fused-weights.patch"
cargo test --locked --release -p stable_keccak_gkr -p verifier --lib
export LAYOUT_OUTPUT=/tmp/weights-after
cargo test --locked --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --ignored --exact
diff -qr /tmp/weights-before /tmp/weights-after
cargo test --locked --release -p stable_keccak_gkr --lib protocol::weight_tests::next_weight_benchmark -- --ignored --exact --nocapture
cargo test --locked --release -p verifier --lib keccak::transition_weight_tests::verifier_weight_benchmark -- --ignored --exact --nocapture
```

All 2,048 Boolean position words and 64 general field challenge vectors were compared against the pinned stable prover. Tests also replayed the portable verifier's weight arithmetic. Eight complete proofs spanning all supported commitment depths matched byte-for-byte, totaling 1,632,148 bytes.

On one Linux x86-64 machine, the median complete stable-prover update fell from **37.20 µs to 9.34 µs**. Porting the pinned verifier’s original factored schedule to that same prover field took 13.82 µs. On the actual portable verifier field the updated weight loop fell from **82.72 µs to 71.15 µs**, with the preexisting slice and lane tables supplied to both variants. `comparisons.json` contains the raw alternating-order samples and the proof hashes.

# Compact segment tables for the stable Keccak GKR prover

At commitment depths 1, 2, 4 and 8, the 24-round stable prover uses 24, 12, 6 and 3 real segments respectively. In each case one quarter of the segment cube is padding. The compact layout skips those zero rows from allocation through the final fold, reducing the field-table payload by 25% beyond the accepted parallel single-table layout. For 262,144 inputs at depth one, the accepted layout uses 800 MiB and this layout uses 600 MiB. The original two-table implementation uses 1,200 MiB. These are field-table allocation sizes. The implementation also uses a read-only 1,600-element zero row and has separate allocations for commitments and witnesses.

Bit reversal maps the missing logical quarter to physical indices congruent to three modulo four. The physical index of stored row i is i + floor(i/3). Each ordinary parallel task can skip the same one-in-four indices in all four quarters. At four and eight remaining virtual rows, the quarters have different stored lengths. The code handles these last stages explicitly. The Lean theorem establishes the complete equality-weighted Keccak transcript for every challenge, including its third coordinate when a claim point is zero, and the equality of the final 1,600-element row.

## Reproduce

Use pinned leanVM commit daa959283d51d0c63bb85b475db02f271df5ba84 with the toolchain specified by that checkout. Set PARENT to the directory containing the previously published parallel-fold.patch and common-test.rs. Set CAPSULE to this directory. [Pinned leanVM](https://github.com/leanEthereum/leanVM/tree/daa959283d51d0c63bb85b475db02f271df5ba84) · [Immutable parent patch and test](https://github.com/sofakingdom82/keccak-proving/tree/25bbca3bc61916862f5f5765a2cecdbad6cec6a8/reproduction/leanvm-parallel-inplace-gkr-fold)

```sh
git rev-parse HEAD
cat "$PARENT/common-test.rs" >> crates/stable_prover/keccak_gkr/src/tests.rs
export RUSTFLAGS='-C target-cpu=native'
LAYOUT_OUTPUT=/tmp/keccak-segment-reference cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
git apply "$PARENT/parallel-fold.patch"
git apply --check "$CAPSULE/compact-segments.patch"
git apply "$CAPSULE/compact-segments.patch"
cargo test --locked --release -p stable_keccak_gkr --lib
LAYOUT_OUTPUT=/tmp/keccak-segment-candidate cargo test --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
diff -qr /tmp/keccak-segment-reference /tmp/keccak-segment-candidate
```

Twelve tests passed. Two new kernel tests exercise physical sizes up to 512 virtual rows, all intermediate field entries, both weighted score components, zero/one/random challenges, preserved upper halves, and the exceptional third score. The independently built reference and compact provers produced and verified eight identical serialized proofs totaling 1,632,148 bytes. The fixtures cover all eight supported commitment depths. comparisons.json gives individual sizes and SHA-256 hashes. The verifier, statement, transcript and proof encoding use the pinned upstream implementation.

The patch extends the accepted parallel layout and the stable leanVM prover under their existing attribution and licenses. [Accepted parent result](https://github.com/MuncleUscles/keccak-proving/pull/529)

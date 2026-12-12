# Compute all 40 Keccak shift correlations together

Reproduction of `SharedRho.result`. Target [leanVM stable verifier](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/verifier/src/keccak.rs). The verifier patch integrates the [weight fusion from #676](https://github.com/MuncleUscles/keccak-proving/pull/676) with a new shared evaluator for the correlations. The independent carry method in [#706](https://github.com/MuncleUscles/keccak-proving/pull/706) motivated the comparison.

## Radix-two recurrence

R(r) is the dot product of the two six-bit equality tables at positions (z+r) mod 64 and z. Start with the most significant bit and prepend one lower bit at a time. Let X be the previously computed cyclic correlation table of length N. For the next pair of coordinates a,b write

    d = a + b
    t = b(1+a)
    h[i] = d X[i]
    j = (i+1) mod N.

Splitting the dot product by parity of z gives

    Y[2i]   = X[i] + h[i]
    Y[2i+1] = h[i] + t (X[i] + X[j])
            = h[j] + (d+t) (X[i] + X[j]).

An even rotation preserves the low bit. An odd rotation flips it and carries exactly when the low bit of z is one. The coefficients of X[i] and X[j] in the odd result are a(1+b) and b(1+a). The two expressions let an odd node borrow whichever neighboring even product is available. No division or genericity assumption on the field coordinates is needed.

The correlation entries sum to one. At each full stage the even positions sum to 1+d and the odd ones to d. Compute every pair except the last and recover it by addition. The two-bit table of length four costs 1+2 products, the tables of lengths eight and sixteen cost 1+6 and 1+14. The first length-two table is [1+d,d].

## Pruning for Keccak

Take the union of KECCAK_RHO and its one-step shifts. For every even position take its parent i. For every odd position take both i and j. Propagate these demands backward. In the last two stages each selected odd position has an incident selected even position. This is specific to the demand pattern and is checked by the Lean theorem.

| Output length | Requested positions | Products | Odd indices i borrowing from j |
| ---: | ---: | ---: | --- |
| 2 | 2 | 0 | full |
| 4 | 4 | 3 | full |
| 8 | 8 | 7 | full |
| 16 | 16 | 15 | full |
| 32 | 27 | 28 | 13 |
| 64 | 40 | 41 | 12, 19, 27, 30 |

This gives **94** field products. The last two masks, little-endian by output position, are `0xf8fcffff` and `0xe3807fb03e7dcfdf`. The other slots in the returned array are zero placeholders, never requested by the contraction. `audit.py` derives the masks directly from the rotations.

The Lean result includes equality with the literal cyclic dot products at every required shift, validity of the sparse schedules and their count. It uses the equality product in high-to-low coordinate order. Rust uses the little-endian point directly and starts at index 5. Costs count each retained shared node once. A separate instrumented Rust run increments an atomic counter inside the field multiplication method to check the schedule independently.

## Relation to the verifier

For intermediate transitions retain the 25 lane coefficients, six old z coordinates and their 64-entry equality table. Leave the first claim and terminal opening weights dense. Use #676's transpose identity in the next position check and its 11-lane expression for each segment's iota correction. All proof reads, challenges and checks stay in place. The new Lean theorem covers the correlation replacement. Rust integration with the previous fusion and end-to-end verification are tested separately.

| Calculation | Counted E × E |
| --- | ---: |
| 40 direct dot products using existing equality tables | 2560 |
| Optimized two-state carry comparison | 726 |
| Shared schedule | 94 |
| Pin, materialization plus position contraction | 3225 |
| New fused position contraction including shared schedule | 169 |
| Extra round-constant contraction per segment | 11 |

The carry comparison is our implementation. It uses a shared product for b(1+a), derives a(1+b) and the same-bit factor by addition, then pays three products per bit and shift, giving 6 + 3×6×40. The uniform count in #706 is 984. The fused position contraction adds 75 products to the shared schedule. Common work such as building the equality tables, lane coefficients and segment weighting is excluded. For depth 12 there are two segments and 11 intermediate transitions, so the selected part costs 11×(169+22) = 2101 products versus 11×3225 = 35475 on the pin.

## Reproduce

Use a disposable checkout of leanVM at `daa959283d51d0c63bb85b475db02f271df5ba84`. Set D to the absolute path of this directory. Rust 1.100.1, cached dependencies, workspace native flags. Apply instrumentation last and use the single filtered test to isolate its process-wide counter.

```sh
set -eu
tmp=$(mktemp -d)
fixtures() {
  export LAYOUT_OUTPUT="$tmp/$1"
  cargo test --offline --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
  (cd "$LAYOUT_OUTPUT" && sha256sum -c "$D/proofs.sha256")
}
tests() { cargo test --offline --locked --release -p verifier --lib "$@"; }
git apply "$D/proof-fixtures.patch"
fixtures pin
git apply "$D/verifier.patch"
git apply "$D/checks.patch"
tests
fixtures shared
diff -qr "$tmp/pin" "$tmp/shared"
tests rho_benchmark -- --ignored --nocapture
python3 "$D/audit.py"
git apply "$D/instrument.patch"
tests counted_rho_schedule -- --ignored --nocapture --test-threads=1
```

All 4096 pairs of Boolean points and 256 deterministic extension-field cases passed. The random cases compare the full lane contraction with the original linear transpose and all 24 round constants. Nine verified transcripts matched the unmodified pin byte for byte across all eight depths.

On an i7-10700K, the medians of 18 trials (512 calls per trial, rotating order after a warm-up) were 103112.5 ns for direct dots, 30240.5 ns for the optimized carry comparison and 4334 ns for the shared schedule. These are timings of the 40 correlations only. The direct baseline gets prebuilt equality tables. `samples.txt` contains all measured samples.

Original contributions by sofakingdom82 with OpenAI Codex under CC0-1.0 OR MIT OR Apache-2.0. Includes leanEthereum/leanVM code under the included MIT license. The proof fixture comes from the author's earlier Keccak tests with expanded shapes.

# Independent replay of the 48- and 64-channel packing bounds

In ETHPQ's original binary polynomial packing model, 48 independent coordinate products fit in coefficient width `d` exactly when `83 ≤ d`. At 64 channels every such packing requires at least 111 coefficients. Together with the existing width-115 construction, this leaves the 64-channel optimum in the interval 111–115. The encoder has coefficient width `d` when each encoded input polynomial has degree strictly less than `d`. The decoder reads the unreduced product. [Original-model theorems](OriginalWidth48.lean) · [Original model](https://github.com/MuncleUscles/keccak-proving/pull/7) · [Upper construction](../PackingWidth37.lean)

Playfaculty published these endpoints earlier in the companion to PR 254, building on sofakingdom82's exact width-46 result. Their four-field bound and independent projective elimination also cover the local degree-27 obstruction used here. This directory supplies a second derivation with its own 48-channel certificate and a quotient-decoder argument. Credit for first publishing the 48-channel optimum and the width-111 lower bound belongs to playfaculty. [Earlier endpoint theorem](https://github.com/playfaculty/keccak-proving/blob/88f4b87a0fbdb7eb1e2cea6b1910ec503e05be0c/research/companions/binary-packing-field-cut/OriginalPacking48.lean) · [Credited intermediate field result](https://github.com/MuncleUscles/keccak-proving/pull/254)

## Why a 48-channel obstruction raises the 64-channel bound

The preceding companion showed that a 64-channel packing at width 110 implies a 48-channel packing at width 82. At width 82, assign each of the 48 output coordinates to one of the polynomial blocks that can read it. Disjoint divisor cuts, counts of small irreducibles and the dimension of a relation space constrain the possible collections of blocks. A finite certificate reduces them to 39 rows. Lean checks 1,234 obstruction witnesses and 809 parts of the finite search tree. The Python generator supplies the certificate and Lean verifies its coverage and every witness. [Earlier reduction](../width47/OriginalWidth47.lean) · [Generator](generate-census48.py) · [Certificate soundness](CertifyProfiles48.lean)

Quintic and septic reader bounds, weighted counts of zero coordinates and a projective quintic bound eliminate all but one row. The survivor has ten quintic blocks, one septic block and one degree-27 block, apart from possible weight-one blocks. Counting the remaining readers forces the degree-27 block to carry at least 14 products. It has no quadratic divisor and avoids all eleven rational, cubic and quintic places. [Row classification](ProfileReduction48.lean) · [Cubic and nonic case](Width48CubicNonicProfile.lean) · [Forced degree-27 residue](TenQuinticResidue.lean)

The degree-27 obstruction is local. Factoring the block reduces the critical cases to one sextic field with three septic fields, or one quartic field with two septic fields and one nonic field. A repeated odd factor is handled by descent. For distinct factors, a quotient of the decoder bounds the number of active columns. Counting the columns supported by each odd field then rules out 14 independent products. This eliminates the last row. The existing construction supplies the sufficient direction at 48 channels. [Factorization](Degree27Shape.lean) · [Four-field obstruction](EvenOddTriple.lean) · [Local degree-27 theorem](CleanDegree27.lean)

## Reproduce the proof

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The parent driver verifies the SHA-256 digests of the seven public input bundles. Use a fresh directory for each build. If the parent width-46 and width-47 builds already exist, the final command reuses them. [Parent replay instructions](../replay.py) · [Width-47 driver](../width47/replay.py) · [Width-48 driver](replay.py)

```sh
lake env python3 "$COMPANION/replay.py" --original46 "$INPUTS" "$BUILD46"
lake env python3 "$COMPANION/width47/replay.py" "$BUILD46" "$BUILD47"
lake env python3 "$COMPANION/width48/replay.py" "$BUILD46" "$BUILD47" "$BUILD48"
```

The last module prints the axioms of `OriginalWidth48.exact48` and `OriginalWidth48.lower64`. The trust-zero replay reports `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## Authorship and provenance

sofakingdom82 directed this research with Codex. Codex developed the 48-channel census, local field obstructions and original-model proofs in an offline sandbox. The model, upper construction, field bounds, shortening infrastructure and prior proofs retain their existing authorship, including work by MuncleUscles, leekt and Kimpers. The previous companion records the 47-channel obstruction and the two-branch reduction used here. [Width-47 companion](../width47/README.md) · [Packing reduction](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Odd-field obstruction](https://github.com/MuncleUscles/keccak-proving/pull/93) · [Mixed-place bound](https://github.com/MuncleUscles/keccak-proving/pull/102) · [Uniform lower bound](https://github.com/MuncleUscles/keccak-proving/pull/203)

# 59 binary channels require at least 104 coefficients

An additive shared encoder for 59 independent binary products cannot fit its inputs into 103 polynomial coefficients. The theorem applies to every encoder and decoder in the project's original PolyRMFE model. It advances the shortening argument toward the remaining widths at 64 channels. [Original-model theorem](Original59.lean) · [Earlier bound at 64 channels](../width113/README.md)

The proof assigns readers to pairwise coprime projective divisors. At width 103 the possible nontrivial tight divisors have weights 3, 5, 7, 9, 11 and 13. Three reader counts give a lower bound on the number of degree-nine blocks once the five other counts are fixed. The finite cover has 1,442 certificates. Lean checks the arithmetic of each certificate and verifies that every admissible profile contains one. [Reader counts and final cover](Frontier59.lean) · [Certificate types](FourthWitness.lean)

Two geometric constraints complete the cover.

* At degree seven, finite septic divisors give distinct parameter words whose leading coefficient is one. There are at most eight such words in a four-dimensional binary space. When the sum of any two small kernels spans the space, at most one lies inside the zero-coefficient hyperplane. Each remaining small kernel supplies at least two additional words outside it. [Affine count](AffineFlagCount.lean) · [Projective application](SepticFlagProfile.lean)
* At degree eight, two cubic divisors and two quintic divisors with the indicated kernel ranks force all four cubic–quintic products to occur. Each cubic must divide the projective sum of the quintics. The two cubics are coprime and their combined degree exceeds five. [Polynomial obstruction](TwoCubicQuintics.lean) · [Profile application](TwoCubicProfile.lean)

## Replay and attribution

Build the preceding width-113 companion first. With Lean 4.36.0 and its pinned Mathlib, run the following command using a fresh final output directory. All 61 new modules were replayed at trust level zero. The original-model theorem uses propositional extensionality, classical choice and quotient soundness. [Prerequisite replay](../width113/README.md)

```sh
lake env python3 "$COMPANION/frontier59/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112" "$BUILD_DIAGONAL63" "$BUILD113" "$BUILD59"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the two exclusions and the six-degree cover. The proof builds on the project's reader-shortening theorem and the public interpolation and packing companions. [Reader shortening](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Earlier proofs and attribution](../width113/README.md)

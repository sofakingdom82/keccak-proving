# Sixty binary product channels require at least 106 coefficients

Every unrestricted shared additive encoder for 60 independent binary products needs at least 106 coefficients. The theorem quantifies over the project's original PolyRMFE encoder and decoder. The preceding companion reduced width 105 to three exact profiles. This extension excludes all three. [Original-model theorem](Original60.lean) · [Three-profile reduction](../profile60/README.md)

The remaining profiles have respectively (3, 5, 7), (4, 3, 8), and (5, 3, 8) tight divisors of degrees five, seven and nine. The last contains the second as a subprofile. In each case the projective interpolation argument gives a four-dimensional space of binary polynomials of degree at most seven. Each chosen quintic divisor has a kernel of dimension at least two. Each chosen septic is represented by a distinct nonzero word in the space. [Final case split](Frontier60.lean) · [Parameter construction](../profile60/SepticParameters60.lean)

## Closing the cases

1. A rational point dividing a quintic must miss every septic. In the four-dimensional parameter space, at most eight words lie outside that point's hyperplane. If there are h quintics, their disjoint planes supply at least 2(h−1) additional words there. Both (3, 5) and (4, 3) require at least nine words. Thus the quintics avoid all three rational points. This leaves eight possible quintic coefficient words. [Rational-point argument](QuinticRationalFreedom.lean)
2. A two-dimensional kernel of quintic multiples contains a binary line of quadratic multipliers. There are seven possible lines. Two distinct quintics and a line for each give a grid of sixteen sums. The certificate checks that all sixteen are distinct. The actual parameter space has exactly sixteen words, so the grid contains every possible septic word and every other quintic line. [Bridge from divisors to words](SepticWordBridge.lean)
3. Lean checks 2,744 grids, from 56 ordered pairs of distinct quintics and 49 pairs of lines. At most three quintics occur with a line in any grid. This removes both profiles containing the four-quintic subprofile. When three quintics occur, fewer than five words outside the two base lines are compatible with using at most one of the eleven marked sites. The three-quintic profile saturates the reader budget, which gives precisely that site restriction. It needs five distinct septic words. [Grid check and its inputs](SepticWordCheck.lean) · [Certificate](SepticWordCertificate.lean) · [Counting proof](SepticWordExclusion.lean)

## Replay and attribution

Build the three-profile companion first. In the same pinned Lean 4.36.0 and Mathlib environment, use a fresh output directory for the final argument below. The extension has 15 modules. The original-model theorem was checked at trust level zero and uses propositional extensionality, classical choice and quotient soundness. [Prerequisite replay](../profile60/README.md)

```sh
lake env python3 "$COMPANION/frontier60/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112" "$BUILD_DIAGONAL63" "$BUILD113" "$BUILD59" "$BUILD_PROFILE60" "$BUILD60"
```

sofakingdom82 directed the research with Codex. Codex derived the reduction to rational-free quintics, the finite line enumeration and its kernel-checked connection to the original packing model. The proof uses earlier ETHPQ reader shortening, interpolation, polynomial-word encodings and marked-site counting. The earlier companion identifies their sources. [Earlier work and attribution](../profile60/README.md) · [Shifted-residue theorem submitted for project review](https://github.com/MuncleUscles/keccak-proving/pull/376)

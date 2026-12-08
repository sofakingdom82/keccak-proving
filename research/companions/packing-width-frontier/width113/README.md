# 64 binary channels require at least 113 coefficients

In the original shared-encoder polynomial packing model, the minimum width for 64 binary product channels lies in **[113, 115]**. The lower bound excludes width 112 and every smaller width. The earlier 115-coefficient construction supplies the upper bound. The same proof establishes lower bounds of 100 coefficients at 57 channels and 102 at 58. [Original-model theorems](Width113.lean) · [Preceding 64-channel bound](../width112/README.md)

The argument uses two constraints on four-dimensional binary spaces of polynomials.

* In degree at most six, a space cannot contain all affine multiples of three distinct monic quintics when the first two are coprime. The first two quintics and their shifts span four dimensions. Expressing the third quintic and its shift in that basis forces it to be a binary linear combination of the first two. Their sum has smaller degree. [Polynomial lemma](BinaryPencils.lean) · [Application to projective supports](PencilProfile.lean)
* In degree at most seven, eight distinct finite septic witnesses fill the affine half with nonzero leading coefficient. Two disjoint quintic kernels of dimension at least two span the four-dimensional space. They cannot both fit into the other half, which is a three-dimensional subspace. [Septic and quintic exclusion](SepticHalf.lean)

Shortening first rules out the required layouts at 57 and 58 channels. At 64 channels and width 112 every tight support must then have weight at most nine. The census checks the remaining cubic, quintic, septic and nonic counts. A cut to four channels and four coefficients is among the cases excluded by the earlier inequality 3k ≤ 2d + 3. [57-channel proof](Frontier57.lean) · [58-channel proof](Frontier58.lean) · [149-row 64-channel cover](Grid64Rows.lean) · [64-channel proof](Frontier64.lean)

## Replay and attribution

Build the earlier four channel lower bounds first. With Lean 4.36.0 and the pinned Mathlib, pass the prerequisite build directories and a fresh final output directory. All 33 additional modules replay at trust level zero. The original-model theorems use propositional extensionality, classical choice and quotient soundness. [Prerequisite replay](../diagonal63/README.md)

```sh
lake env python3 "$COMPANION/width113/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112" "$BUILD_DIAGONAL63" "$BUILD113"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the polynomial exclusions and the three profile covers. The proof uses the original packing definition, earlier reader-shortening and the projective interpolation model. [Reader-shortening proof](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Previous results and attribution](../diagonal63/README.md)

# Exactly 87 coefficients for 50 binary channels

Fifty independent binary products fit in a single ordinary unreduced polynomial product at coefficient width d exactly when d ≥ 87. Here width is the number of coefficients in each encoded input. The result uses the original ETHPQ packing definition, with one shared linear encoder and a linear decoder. The lower bound rules out width 86. The construction at width 87 comes from the existing width family. [Exact statement, construction and uniform lower bound](OriginalWidth50.lean)

The preceding proof eliminates all small block profiles and produces two possible local packings. Square descent excludes repeated irreducible factors in either local modulus. The mixed-field and four-field bounds then leave five possible degree lists, shown below up to permutation. In every row the required number of channels is impossible. [Small-profile census](../width50-planes/README.md) · [Square descent](SquareFree50.lean) · [Factor classification](LargeSignatures50.lean)

| Local degree | Required channels | Degrees of irreducible factors |
| ---: | ---: | --- |
| 29 | 15 | 2, 6, 7, 7, 7 |
| 29 | 15 | 2, 4, 7, 7, 9 |
| 31 | 16 | 4, 6, 7, 7, 7 |
| 31 | 16 | 4, 4, 7, 7, 9 |
| 31 | 16 | 10, 7, 7, 7 |

## How the exclusions work

Each input coordinate can be assigned to a single odd field. Its encoder column vanishes in the other two odd fields. For any group, input directions that map into the accumulated images of earlier groups cannot contribute extra channels through the shared even algebra. Cross-group products vanish after decoding. On these input directions the group's odd field must therefore suffice. Summing the dimension bounds shows that the rank of the shared encoder is at least the total number of channels minus the sum of the three individual odd-field capacities. [Group rank inequality](GroupProjectionRank.lean) · [Column assignment in the five-field case](FiveOddColumns50.lean)

On the degree-10 field, this forces encoder rank at least seven. If two different groups have live columns there, their mixed products lie in a decoder kernel of dimension at most four. A four-dimensional subspace in this field has a stabilizer of binary dimension at most two, ruling out the required ranks on the two sides. A single live group cannot carry enough channels either. [Four-field bound](DecicFourFields.lean) · [Transfer to the original residue](DecicResidue.lean)

For the four five-field rows, the two even fields have degrees 2 or 4 and 4 or 6. The proof bounds the rank and the additional channels each odd group can obtain from them. On a sextic field, two binary planes whose mixed products fit in a plane must be scaled quadratic subfields. A group using only such a plane on the sextic can gain at most one channel. This rules out the singular-axis configurations. A pair of groups with vectors nonzero on both axes violates the projection-rank and kernel bounds. The quartic rows use the preceding quartic partition bounds with the odd-field estimates extended to degree nine. [Quadratic plane restriction](QuadraticAxis50.lean) · [Two active axes](SexticPair50.lean) · [Group bounds](FiveEvidence50.lean) · [All four residues](FiveResidues50.lean)

The new uniform inequality is 7k ≤ 4d + 5 for every packing of at least 50 channels. A 64-channel packing at width 111 now forces either 51 channels at width 88 or 52 at width 90. The 64-channel minimum stays in the interval from 111 through 115. [Remaining branches](OriginalWidth50.lean)

## Replay

Use Lean 4.36.0 in the pinned Mathlib environment. Build the preceding companions through the width-86 plane reduction. The final argument below is a fresh output directory. The script rebuilds all 20 modules at trust level zero. [Prerequisite replay](../width50-planes/README.md)

```sh
lake env python3 "$COMPANION/width50-exact/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT"
```

sofakingdom82 directed the work with Codex. Codex derived and formalized the residual classification, group-rank inequality, degree-ten exclusion and quadratic-plane argument for the sextic rows. The four- and five-field reductions adapt preceding companion modules. Playfaculty supplied the earlier single-field cut and related four-field arguments. Earlier ETHPQ contributors supplied the original model, shortening bounds and constructive upper bound. [Antecedents and attribution](../width49-exact/README.md) · [Single-field cut](https://github.com/MuncleUscles/keccak-proving/pull/254) · [Two-field cut](https://github.com/MuncleUscles/keccak-proving/pull/351) · [Projection bound and small-profile application](https://github.com/MuncleUscles/keccak-proving/pull/361)

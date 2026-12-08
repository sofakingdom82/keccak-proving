# Reducing 51 channels at width 88 to two local packings

Suppose a binary linear encoder packs 51 independent coordinate products into one ordinary polynomial multiplication using 88 coefficients in each input. In the original ETHPQ model, at least one of the following quotient algebras must then admit the indicated number of independent products. In each row the modulus has no divisor of degree 1, 3 or 5. [Lean statement](SmallResidues51.lean) · [Definitions of the two alternatives](PlaneEndpoint51.lean)

| Degree of modulus | Binary quadratic factor | Required local channels |
| ---: | --- | ---: |
| 31 | Contains the irreducible quadratic | 16 |
| 33 | Coprime to the irreducible quadratic | 17 |

The existence of these two local packings remains open in this companion. Ruling out both would eliminate the 51-channel branch of the width-111 problem for 64 channels. The other branch requires 52 channels at width 90. [Width-111 reduction](../width50-exact/OriginalWidth50.lean)

## How the small profiles disappear

The first census yields 36 possible profiles of odd block degrees. Of those, 33 have the smaller degree total. The large profiles give the alternatives above after excluding the quadratic-free degree-31 case. For the small profiles, the binary relation plane must satisfy constraints from both the available polynomial factors and the required local readers. An incidence bound in degree eight limits the number of pairs of cubic factors and quartic factors that can occur together. Counting the available places leaves four degree-five blocks, eight degree-seven blocks and two degree-nine blocks. There are three possible relation planes. [Profile census](ProfileReduction51.lean) · [Incidence bound](EighthDegreeIncidence.lean) · [Three-plane reduction](ThreePlanes51.lean)

All six irreducible quintics must occupy distinct blocks among the four degree-five and two degree-nine blocks. The marked cubic therefore lands in a degree-seven block, which must recover four independent products. Its modulus has one of four binary coefficient words, 151, 173, 217 or 227. After rescaling by a unit, the relation on this block is described by the top-coefficient functional. Each of the twelve combinations of modulus and plane admits exactly sixteen possible input words. For each combination, the finite certificate gives a nonzero word on which every possible rank-one coordinate reader vanishes on the diagonal. Four independent binary coordinates would distinguish that word from zero. [Marked cubic](MarkedCubic51.lean) · [Normalization](SepticFrobenius51.lean) · [Finite certificates](CubicChecks51.lean) · [Decoder contradiction](SepticCapacity51.lean)

## Replay

Use Lean 4.36.0 and the pinned Mathlib environment. First build the preceding companions through the exact 50-channel theorem. Supply a fresh output directory as the final argument. The script compiles all 154 modules with Lean trust level zero. [Prerequisites](../width50-exact/README.md)

```sh
lake env python3 "$COMPANION/width51-planes/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the width-88 census, incidence and place constraints, and the marked cubic obstruction. The construction uses the original project packing definition, earlier shortening and interpolation arguments, and the preceding public width companions. [Prior contributions and attribution](../width50-exact/README.md) · [Single-field cut](https://github.com/MuncleUscles/keccak-proving/pull/254) · [Two-field projection and earlier companion results](https://github.com/MuncleUscles/keccak-proving/pull/361)

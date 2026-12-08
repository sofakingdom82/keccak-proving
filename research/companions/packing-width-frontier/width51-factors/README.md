# Three local possibilities for 51 channels at width 88

If 51 coordinate products can be recovered from one polynomial product at width 88, a squarefree binary modulus must support one of the three local packings below. Each entry lists the degrees of its distinct irreducible factors. The theorem uses the original model with one shared linear encoder. [Theorem](ThreeResidues51.lean) · [Preceding reduction to degrees 31 and 33](../width51-planes/README.md)

| Required channels | Modulus degree | Factor degrees |
| ---: | ---: | --- |
| 16 | 31 | 2, 8, 7, 7, 7 |
| 17 | 33 | 4, 8, 7, 7, 7 |
| 17 | 33 | 6, 6, 7, 7, 7 |

## Why the list is short

A repeated factor would permit square descent to a quotient already excluded. Separating three odd factors, applying the critical field bounds and transporting through the Chinese remainder theorem first leaves six degree patterns. All six have three septic fields. [Square descent](SquareFree51.lean) · [Classification](LargeShapes51.lean) · [Six patterns](SixShapes51.lean)

Two patterns use an extra pair of quartics at degree 31 or a triple of quartics at degree 33. To exclude these it matters which other blocks occur in the same original packing. Every rational, irreducible cubic and irreducible quintic place must belong to its own assigned block. In the degree-31 profile, the large block already uses the quadratic. Both cubic places outside it must then lie on degree-seven blocks with different quartic cofactors. Only three irreducible binary quartics exist, so at most one can occur in the large block. In the degree-33 profile at least one quartic must occur outside the large block, which also rules out the triple. [Assignment](LargeAssignment51.lean) · [Matching](LargeMatching51.lean) · [External quartics](OutsideQuartics51.lean)

The remaining exclusion concerns a degree-12 field with three septics. Columns can be assigned to their odd field, and the shared degree-12 field must carry at least eight dimensions. Its decoder kernel has dimension at most five. If two sides are active, their mixed products belong to that kernel. A subspace of dimension five has trivial scalar stabilizer in this field because 31 and 4095 are coprime. A linear Kemperman transform then forces each active side into a scaled copy of the quartic subfield. Each of the three groups can carry at most five binary inputs, short of the required seventeen. A single active group also violates the separate field capacities. [Transform](SmallProductTransform.lean) · [Quartic-line bound](DodecicLines51.lean) · [Degree-12 product exclusion](DodecicFour51.lean)

## Replay and attribution

Use Lean 4.36.0 and the pinned Mathlib environment. Build the width-88 small-profile companion first. The final path below is a fresh output directory. The replay compiles 21 modules at trust level zero. [Prerequisites](../width51-planes/README.md)

```sh
lake env python3 "$COMPANION/width51-factors/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the local classification, the quartic allocation argument and the shared-field packing application. The product-space transform specializes the work of Shalom Eliahou and Cédric Lecouvey. The formalization reuses the stabilizer argument, assignment methods and field-capacity lemmas in the preceding packing companions, including the earlier field cut by playfaculty. [Eliahou and Lecouvey](https://arxiv.org/abs/0802.3523) · [Earlier width results and credit](../width50-exact/README.md) · [Playfaculty's field cut](https://github.com/MuncleUscles/keccak-proving/pull/254)

# Exactly 77 coefficients for 45 binary products

In the unrestricted binary polynomial packing model of ETHPQ PR 7, the minimum input width for 45 independent products is **77**. A construction attains width 77. A shared binary-linear encoder into 76 coefficients cannot recover all 45 coordinate products with any binary-linear decoder. The same obstruction gives **7k ≤ 4d + 10** whenever k ≥ 45 and a width-d packing exists. For example, 49 channels require at least 84 coefficients. At 64 channels the current bracket is still 110 to 115. [Original-model theorems](OriginalWidth45.lean) · [PR 7 model](https://github.com/MuncleUscles/keccak-proving/pull/7) · [Matching construction](https://github.com/MuncleUscles/keccak-proving/pull/140)

## Where the extra coefficient goes

Suppose a width-76 packing exists. Assign each of its 45 output coordinates to a block of the polynomial reader decomposition. A block of odd weight w can receive at most (w + 1)/2 coordinates. Reaching that upper limit on a block containing none of the rational, cubic or quintic places would give a local packing with (w + 1)/2 products. Every block here has weight at most 21. The local theorem rules out equality on each such block. Across the other blocks there are just eleven marked places available. [Reader assignments and local prices](PackingWidth45Counts.lean) · [Local capacity theorem](PackingOddFactors.lean)

The proof of the local theorem has two cases. A polynomial of odd degree at most 21 with these exclusions either has one odd-degree irreducible occurrence, or is the product of three degree-seven irreducibles. In the first case, every remaining irreducible has even degree. Their quotient algebra contains a root of t² + t + 1 even when factors repeat. Cancelling that part leaves a paired binary subspace in two copies of the odd field. A hypothetical packing at equality forces four successive scalar multiples in this subspace. The recovered binary coordinate pairs forbid those four multiples. This argument covers the odd degrees 7, 9, 11, 13, 15, 17, 19 and 21. [Paired subspace proof](PackingCriticalFrames.lean) · [Quadratic cancellation](QuadraticResidual.lean)

For three distinct degree-seven factors, an encoder column nonzero on all three would force k ≤ 7. A column nonzero on exactly two would force four products in the omitted degree-seven field. Hence each column can use only one field, and each field can support at most three such columns. If a degree-seven factor repeats, removing its square reduces an alleged eleven-product packing to the same impossible four-product packing in a degree-seven field. [Three-factor proof](PackingOddFactors.lean) · [Field obstruction, PR 93](https://github.com/MuncleUscles/keccak-proving/pull/93) · [Square descent, PR 225](https://github.com/MuncleUscles/keccak-proving/pull/225)

The resulting integer census leaves three candidate profiles. The entries below count blocks of each weight. All counts at weights 11 and above are zero.

| Weight 3 | Weight 5 | Weight 7 | Weight 9 | Reason for exclusion |
| ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 10 | 1 | The available small places cannot supply 45 readers. |
| 4 | 4 | 6 | 1 | The three-dimensional space of binary relations forces more zero coordinates, counted with their weights, than the width permits. |
| 4 | 3 | 8 | 0 | The available small places cannot supply 45 readers. |

The generator produces 450 exclusion witnesses and 249 parts of the finite case split. Lean checks the witnesses, the coverage of the split, and the contradiction at each of the three endpoints. The earlier shortening theorem then propagates the width-76 exclusion to the stated bound for all k ≥ 45. [Certificate generator](generate-width-45.py) · [Width-44 starting result](width-44.md)

## Replay and attribution

Use Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and the seven public input JSON files specified by the replay driver. Build the required pinned Mathlib modules, including `Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative`. From the Mathlib environment run the following command with a fresh output directory.

```sh
lake env python3 /path/to/replay.py /path/to/input-json /path/to/new-build --original45
```

The final declarations are `OriginalWidth45.exact45` and `OriginalWidth45.rate`. The local Lean kernel checked both at trust level zero with `propext`, `Classical.choice`, and `Quot.sound`. Project six-checker receipts on earlier PRs apply to the declarations selected in those PRs. [Replay driver and pinned inputs](replay.py)

sofakingdom82 directed this work with Codex. The proof builds on the project’s unrestricted polynomial model, reader decomposition, field obstruction, earlier width bounds and construction. The earlier mixed-factor note discusses the linear product-space literature and the finite-field calculation that motivated the proof. [Prior work and references](mixed-odd-degree.md) · [Earlier two-factor result, PR 154](https://github.com/MuncleUscles/keccak-proving/pull/154) · [Uniform width lower bound, PR 203](https://github.com/MuncleUscles/keccak-proving/pull/203)

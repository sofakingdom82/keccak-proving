# The 44-channel boundary at 74 input coefficients

The minimum input width for **44 independent binary products is 75 coefficients**. The same proof raises the **64-channel lower bound from 109 to 110 coefficients**. Lean checks both statements for unrestricted encoders and decoders. The width-75 construction was already available. A separate Python program replays the finite calculation and prints the five surviving profiles and their reader caps. [Exact theorem and 64-channel bound](PackingWidth44.lean) · [Width-75 construction](https://github.com/MuncleUscles/keccak-proving/pull/140) · [Prior bound](PackingWidth43.lean) · [Python replay](check-width-74.py)

## Which packings are covered

One binary linear encoder sends each input vector to a polynomial of degree at most 73. One binary linear decoder must recover all 44 coordinatewise products from each ordinary product of two encoded inputs. The maps are unrestricted. A narrower packing could be padded to width 74. [Packing model](TrackWidth32.lean)

A hypothetical width-74 packing has maximal tight projective divisors. These are blocks cut out by divisibility conditions, including possible vanishing at infinity. Each coordinate reader belongs to a block. Distinct blocks have disjoint places. The allowed weights are the odd numbers from 1 to 19. A weight-`w` block costs `(w+1)/2` dimensions to cut and can account for at most that many readers. A clean block contains none of the three rational, two cubic or six quintic places. At weights up to 15, the local residue theorems lower its reader cap to `(w−1)/2`. At weights 17 and 19, the calculation initially grants every block the larger cap. [Reader accounting and interpolation](PackingCensus44.lean) · [Low-weight residue bounds](PackingResidues17.lean)

## A finite check of the block multiplicities

For each choice of blocks, shortening gives a remaining packing with at least 44 minus the sum of their costs in channels, at width 74 minus the sum of their weights whenever the remaining channel count is positive. The script checks the known lower bounds on this smaller packing. It also tests for impossible linear relations between checks on disjoint blocks. For a subset of blocks with total weight W, any selected pair of weights a and b satisfying W ≤ 74 + a + b has disjoint puncturing kernels in the relation space. Their nonzero vectors must fit. The equality case uses all 74 polynomial coefficients. For example, four cubic, seven quintic and five septic blocks have W = 82. In a three-dimensional relation space, one cubic and five quintics require at least 3 + 5 = 8 distinct nonzero vectors. The space has seven. Lean checks this specific exclusion and the general counting lemma. [Interpolation and geometric exclusion](PackingCensus44.lean)

The replay bounds multiplicities one weight at a time and tests every profile within those bounds. For each surviving profile it enumerates integer partitions of each block weight. Its state records the numbers of degree-one through degree-five places consumed. The capacities are 3, 1, 2, 3 and 6, respectively, including the rational place at infinity. Factors of larger degree have unlimited supply in this upper bound. Repetition within a block normally counts only once per degree. Unused rational places may each support a weight-one block. These relaxations give potential packings extra room. [Replay script](check-width-74.py)

| Non-singleton blocks | Reader upper bound |
| --- | ---: |
| Eleven of weight 7 | 39 |
| Nine of weight 5, two of weight 7, one of weight 17 | 43 |
| Ten of weight 5, one of weight 9, one of weight 17 | 43 |
| Ten of weight 5, one of weight 7, one of weight 19 | 43 |
| Four of weight 3, four of weight 5, seven of weight 7 | 43 |

## Why the quartics matter

A clean block of weight 17 carrying nine readers must contain the quadratic place. Its modulus must be squarefree and have irreducible factor degrees (2, 4, 4, 7). A clean block of weight 19 carrying ten readers and missing the quadratic must have degrees (4, 4, 4, 7), again squarefree. The computation still grants the full ten-reader allowance whenever a clean weight-19 modulus contains the quadratic. [Squarefree descent](PackingSquareFactors.lean) · [Four-factor classification](PackingFourFactors.lean)

There are exactly three monic irreducible quartics over the binary field. They are X⁴ + X + 1, X⁴ + X³ + 1 and X⁴ + X³ + X² + X + 1. A degree-17 exceptional block spends two distinct quartics. A degree-19 exceptional block without the quadratic spends all three. The remaining blocks then compete for the same scarce places. For example, in the row with nine quintics and two septics, an exceptional degree-17 block takes the only quadratic. To reach 44, the quintic blocks must then occupy all six quintic places and the three rational places. Each septic needs a cubic paired with a quartic to earn its fourth reader. Two septics need two distinct quartics and only one remains. The enumeration also handles all ways to trade a reader from one block for a place elsewhere. [Local field arguments](PackingFourFactors.lean) · [Place allocation](check-width-74.py)

## How the finite argument enters Lean

For any alleged width-74 packing, Lean assigns each reader to one maximal block. A certificate with 318 arithmetic or linear-relation witnesses reduces the possible block counts to the five rows above. Every branch of the finite certificate is checked by the kernel. Each witness derives its contradiction from a real selection of blocks in the packing. [Soundness of the finite checks](PackingProfileChecks44.lean) · [Exhaustive five-row theorem](PackingCensusCases44.lean)

The final count can be done with small sets of places. For eleven septics, or for four cubics, four quintics and seven septics, take the three rational places, the quadratic, and the two cubics. Every singleton uses one of these six places. Every cubic block uses one, and every septic carrying four readers uses one. Give every septic its first three readers, every cubic its first reader, and every quintic up to three. At most six more readers fit. This gives 39 and 43 for these two rows.

The other three rows have a base allowance of 32 readers. At most eleven additional readers can be assigned to distinct rational, cubic or quintic places. Reaching 44 therefore requires a clean high-weight block to attain its exceptional local maximum. With ten quintics, the quadratic is already required by a quintic block, eliminating the degree-17 option. For an exceptional degree-17 block in the nine-quintic row, the remaining blocks can draw their extra readers from at most ten places, namely three rational places, six quintics and one remaining quartic. For an exceptional degree-19 block, those ten places are the three rational places, six quintics and the quadratic. These budgets leave at most 43 readers in either case. [Quartic and septic place lemmas](PackingQuarticPlaces.lean) · [Reader accounting](PackingWidth44.lean)

## Why 64 channels now need 110 coefficients

The previous bound was `7k ≤ 4d + 12` for at least 43 channels. To prove `7k ≤ 4d + 11` for at least 44, only equality in the old bound remains. Equality forces `k` to be a multiple of four. At 44 channels it would mean width 74, which the five-row proof excludes. From 48 channels onward, the earlier shortening bounds force a cut of weight seven losing at most four channels. Its child therefore still has at least 44 channels, and induction on the smaller width gives the strengthened inequality. At 64 channels it reads `448 ≤ 4d + 11`, hence `d ≥ 110`. The known construction at 64 uses 115 coefficients. [Uniform lower bound](PackingWidth44.lean) · [Construction family](https://github.com/MuncleUscles/keccak-proving/pull/140)

## Reproduction and credit

Run the finite calculation with Python 3.9 or later. It has no external dependencies.

```sh
python3 -I check-width-74.py
```

The Lean replay uses Lean 4.36.0 and the pinned Mathlib and public inputs in the companion driver. The complete Lean proof was checked at trust level zero. Its three reported axioms are propext, Classical.choice and Quot.sound. The Python output can be reproduced independently. Lean establishes the five-row census and its application directly. [Replay driver](replay.py)

For the original unbundled `Packing32.PolyRMFE` predicate, include the PR 7 artifact pinned in the 32-channel guide, along with the six standard replay inputs. Run this from the pinned Mathlib checkout with a fresh output directory. The final module checks `PolyRMFE 44 d ↔ 75 ≤ d`, `PolyRMFE 64 d → 110 ≤ d`, and the existence of a 64-channel packing at width 115. [Original-model audit](OriginalWidth44.lean) · [Pinned PR 7 input](optimal-width-32.md)

```sh
lake env python3 "$COMPANION/replay.py" --original44 "$INPUTS" "$BUILD"
```

Sofakingdom82 directed this work with Codex. The project’s original packing formulation, MuncleUscles’s earlier constructions and bounds, and Leekt’s single-field theorem supply parts of the argument. The prime-degree product-space estimate used in the new three-field arguments is a binary specialization of the linear Cauchy–Davenport theorem. A separate submission by playfaculty investigates sharper single-field bounds. [Original packing formulation](https://github.com/MuncleUscles/keccak-proving/pull/7) · [Field bound](https://github.com/MuncleUscles/keccak-proving/pull/93) · [Linear product-space theorem](https://arxiv.org/abs/0802.4186) · [Further single-field work](https://github.com/MuncleUscles/keccak-proving/pull/204)

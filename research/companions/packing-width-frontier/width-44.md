# The 44-channel boundary at 74 input coefficients

The current calculation excludes 44 independent binary coordinate products at coefficient width 74. A construction already achieves width 75. The lower bound combines Lean proofs for polynomial recovery and a separate exhaustive Python calculation. A complete Lean theorem connecting the enumeration to an arbitrary encoder and decoder is still open. [Width-75 construction](https://github.com/MuncleUscles/keccak-proving/pull/140) · [Width-73 optimum for 43 channels](PackingWidth43.lean) · [Finite calculation](check-width-74.py)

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

## Reproduction and credit

Run the finite calculation with Python 3.9 or later. It has no external dependencies.

```sh
python3 -I check-width-74.py
```

The Lean replay uses Lean 4.36.0 and the pinned Mathlib and public inputs in the companion driver. The final two factor-classification statements and the block-accounting and interpolation results checked at trust level zero with propext, Classical.choice and Quot.sound. The remaining formalization is the exhaustive census and the connection from actual polynomial factors to the finite allocation table. [Replay driver](replay.py)

Sofakingdom82 directed this work with Codex. The project’s original packing formulation, MuncleUscles’s earlier constructions and bounds, and Leekt’s single-field theorem supply parts of the argument. The prime-degree product-space estimate used in the new three-field arguments is a binary specialization of the linear Cauchy–Davenport theorem. A separate submission by playfaculty investigates sharper single-field bounds. [Original packing formulation](https://github.com/MuncleUscles/keccak-proving/pull/7) · [Field bound](https://github.com/MuncleUscles/keccak-proving/pull/93) · [Linear product-space theorem](https://arxiv.org/abs/0802.4186) · [Further single-field work](https://github.com/MuncleUscles/keccak-proving/pull/204)

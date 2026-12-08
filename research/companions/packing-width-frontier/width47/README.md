# The 47-channel binary packing problem

The endpoint in this directory is `OriginalWidth47.exact47`. It states that in ETHPQ’s original `PolyRMFE` model, 47 independent binary coordinate products fit in width `d` exactly when `d ≥ 81`. The lower bound applies to every additive encoder and decoder. The width-81 construction comes from the projective packing family in PR 140. [Endpoint and original-model equivalence](OriginalWidth47.lean) · [Original model](https://github.com/MuncleUscles/keccak-proving/pull/7) · [Matching construction](https://github.com/MuncleUscles/keccak-proving/pull/140)

The 46-channel companion proved that a 64-channel packing at width 110 would give either 47 channels at width 80 or 48 at width 82. The theorem `OriginalWidth47.remaining` eliminates the first branch. To raise the 64-channel lower bound to 111 along this route, it remains to exclude 48 channels at width 82. [Previous reduction](../PackingFrontierApplications.lean)

## How the lower bound works

Suppose that a width-80 packing exists. Assign each output coordinate to a block of the polynomial on which its decoder can read that coordinate. Blocks compete for the same small irreducible factors, and the checks applied to different blocks must fit in a common space of linear functionals. The proof uses both restrictions. [Reader assignments](AssignedReaders47.lean) · [Counting restrictions](ReaderCharges47.lean)

Two local lemmas control the high-degree blocks. A degree-23 block that avoids the rational, cubic, and quintic places supports at most eleven independent products. A degree-25 block avoiding those same places supports at most twelve if it also avoids the unique quadratic place. The proof treats repeated factors, along with products of three distinct septic fields and one quadratic or quartic field. A decoder can mix outputs from the different field components. [Degree 23](CriticalDegree23.lean) · [Degree 25](CriticalDegree25.lean) · [Quadratic and three septics](QuadraticThreeSeptics.lean) · [Quartic and three septics](QuarticThreeSeptics.lean)

The generated certificate covers all block multiplicities allowed by the initial bounds. It uses 880 witnesses and 527 pieces of the search tree and leaves 21 terminal profiles. Lean checks the coverage and the individual witnesses. The classification then applies the local capacity bounds, weighted linear relations, or a finite-place argument to rule out each terminal profile. In the latter argument at least five finite weight-five blocks need distinct non-liftable vectors in a three-dimensional binary relation space. At most four vectors lie outside its liftable hyperplane. [Certificate generator](generate-width-47.py) · [Profile classification](Width47Classification.lean) · [Finite-place obstruction](QuinticLift47.lean) · [Final exclusion](ConditionalWidth47.lean)

## Reproducing the proof

Use Lean 4.36.0 and the Mathlib commit pinned in the parent replay driver. Build the previous endpoint against its seven digest-checked public artifacts. Then run the width-47 driver with the resulting build and a fresh directory. The second driver generates the finite certificate and compiles the sources at trust level zero. The endpoint module prints the axioms of both original-model theorems. [Pinned input requirements](../replay.py) · [Compilation order](replay.py)

```sh
lake env python3 "$COMPANION/replay.py" --original46 "$INPUTS" "$WIDTH46_BUILD"
lake env python3 "$COMPANION/width47/replay.py" "$WIDTH46_BUILD" "$WIDTH47_BUILD"
```

sofakingdom82 directed the work with Codex. Codex developed the new local obstructions, certificate and formal proof in an isolated VM. The construction, original packing model, shortening, field-capacity and prior width results retain the credits in the preceding companion and the upstream contributions. [Previous companion](../width-46.md) · [Original 37-channel proof](https://github.com/MuncleUscles/keccak-proving/pull/129) · [Uniform packing law](https://github.com/MuncleUscles/keccak-proving/pull/203)

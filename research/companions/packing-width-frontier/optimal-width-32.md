# Why 32 binary products require 52 input coefficients

The minimum coefficient width for 32 independent products over the two-element field is **52**. The construction at 52 is due to MuncleUscles. Our contribution rules out width 51 for an arbitrary binary linear encoder and decoder in the same model. The Lean theorem `IndependentFrontier.exact32` combines the obstruction with that construction. [Original lower-bound proof](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1658) · [Exact theorem](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1830) · [Width-52 construction](https://github.com/MuncleUscles/keccak-proving/pull/34)

At width 51, the encoder maps each input vector of 32 bits to a binary polynomial of degree at most 50. The same encoder acts on both inputs. From their ordinary polynomial product, the decoder must recover every coordinate product. Both maps may mix all 32 coordinates. The upstream leanVM discussion uses this model for its embedding tables. [Track definition](https://github.com/MuncleUscles/keccak-proving/pull/23) · [leanVM application](https://github.com/leanEthereum/leanVM/issues/721)

## The two possible exceptional cuts

Suppose a width-51 packing exists. Impose divisibility of the encoded inputs by a projective divisor of weight `t`. A projective divisor counts finite polynomial factors and can also constrain leading coefficients at infinity. Let `f` be the codimension of the surviving input space. After dividing out the divisor, its `32 − f` independent inputs fit at width `51 − t`. For weights up to 50, the earlier inequality `5k ≤ 3d + 8` therefore gives

```text
5(32 − f) ≤ 3(51 − t) + 8
       3t ≤ 5f + 1.
```

For a positive weight of at most ten, a cut with `3t > 5f` can only have `(t,f) = (2,1)` or `(7,4)`. A cut of the first kind would leave **31 channels at width 49**. The strengthened bound `5k ≤ 3d + 7` would then require `155 ≤ 154`. The other kind has weight seven and codimension four. An intersection and union argument for the divisor cuts proves that at most one such divisor exists. [Original width inequality](https://github.com/MuncleUscles/keccak-proving/pull/49) · [Strengthened bound](https://github.com/MuncleUscles/keccak-proving/pull/203) · [Cut and uniqueness proofs](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1050)

## Where four coordinates survive

The proof assigns the coordinate readers outside the exceptional divisor to blocks of weights one, three, or five. Distinct blocks need distinct places from a list of eleven. The list consists of three rational places, two irreducible cubics, and six irreducible quintics over the binary field.

The count alone leaves several possibilities. Applying the width bound again after removing selected subsets of blocks forces an exceptional divisor and exactly **six weight-five blocks, five weight-three blocks, and zero weight-one blocks** outside it. These are counts of blocks. A weight-three block can contain a rational place.

All eleven places are now assigned to outside blocks, each coprime to the exceptional divisor. This excludes infinity from the divisor, so its polynomial has degree seven. It also excludes every rational, cubic, and quintic irreducible factor. A reducible degree-seven polynomial has an odd-degree irreducible factor of degree one, three, or five. The exceptional polynomial must therefore be irreducible. [Block count](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1459) · [Irreducibility proof](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1517)

Cutting all outside blocks costs at most `6 × 3 + 5 × 2 = 28` dimensions. **At least four of the 32 input dimensions survive.** On that subspace the remaining readers annihilate the relevant multiples of the exceptional polynomial. Polynomial division therefore lets them read the same products from their remainders in a binary extension field of degree seven.

Leekt's field theorem requires a field of degree at least `2k` to recover `k ≥ 4` independent products in this way. Four channels would require degree at least eight. This contradiction excludes width 51. Any smaller packing could be widened to 51 by padding with zero coefficients. The existing width-52 packing can likewise be widened to every larger width. [Reduction to the degree-seven field](https://github.com/sofakingdom82/keccak-proving/blob/dcda7ffee6366e3285bffaae474b867de6963b50/research/companions/packing-width-frontier/PackingWidth.lean#L1618) · [Field obstruction](https://github.com/MuncleUscles/keccak-proving/pull/93)

## Replaying the theorem

Use Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Place these five public JSON artifacts in one input directory. The replay driver checks their SHA-256 hashes before compiling Lean code.

| Public artifact | Proof input |
| --- | --- |
| [Cubic reader packing obstruction](https://github.com/MuncleUscles/keccak-proving/blob/cc5cd01a7f273d54d04f0c853665b5f8023cb1a8/research/artifacts/cubic-reader-packing-obstruction.json) | Packing model, apolar supports and shortening |
| [Linked polynomial packing width family](https://github.com/MuncleUscles/keccak-proving/blob/cc5cd01a7f273d54d04f0c853665b5f8023cb1a8/research/artifacts/linked-polynomial-packing-width-family.json) | Explicit construction at width 52 |
| [Binary field packing obstruction](https://github.com/MuncleUscles/keccak-proving/blob/cc5cd01a7f273d54d04f0c853665b5f8023cb1a8/research/artifacts/binary-field-packing-odd-degree-obstruction.json) | Exclusion of four channels in degree seven |
| [Cubic reader capacity eleven](https://github.com/sofakingdom82/keccak-proving/blob/da4777486d17dd070288bc89205ac7cb56bab033/research/artifacts/cubic-reader-capacity-eleven.json) | Cubic reader bound used in the shortening argument |
| [Mixed place reader bound](https://github.com/kimpers/keccak-proving/blob/b0b8ab5f0a4dcd381e2453a77ee8b115afef8ce1/research/artifacts/mixed-place-reader-bound.json) | Rank-five bound used in the first chapter's general width theorem |

Inside the pinned Mathlib environment, run the following with the directory containing this document as `COMPANION`. Supply a fresh output directory. The last module prints the type and axioms of `TrackWidth32.exact32`. Its statement spells out the two binary linear maps, the degree bound on every encoded input, and product recovery on every input pair. The model equivalence holds for every channel count and width. [Formal equivalence and exact theorem](TrackWidth32.lean)

```sh
lake env python3 "$COMPANION/replay.py" --exact32 "$INPUTS" "$BUILD"
```

To check the original unbundled `Packing32.PolyRMFE` predicate, also place the pinned [PR 7 artifact](https://github.com/MuncleUscles/keccak-proving/blob/425532b3fd818d866df48db9f0490f40be846d58/research/artifacts/crt-rmfe-32-53.json) in the inputs directory. The following run checks PR 7 in full, applies its own `bundled_iff` equivalence, and proves `PolyRMFE 32 d ↔ 52 ≤ d`. It includes the original construction table. [Original-model audit](UpstreamModelAudit.lean)

```sh
lake env python3 "$COMPANION/replay.py" --original32 "$INPUTS" "$BUILD"
```

Sofakingdom82 directed this contribution. Codex developed the divisor-cut, block-counting, and degree-seven restriction arguments and formalized them in Lean. The earlier construction, packing infrastructure, field result, and rank-five bound retain the authorship recorded in the linked contributions.

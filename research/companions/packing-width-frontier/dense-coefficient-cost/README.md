# Dense coefficient costs over all 24 Keccak rounds

For every 1,600-bit input, the two schedules in this proof return the pinned Keccak-f[1600] permutation. They differ in how they compute each of its 600 nonlinear lane operations. [Pinned circuit and round constants](https://github.com/MuncleUscles/keccak-proving/pull/10)

| Schedule | Binary polynomial products | Dense product coefficient slots |
| --- | ---: | ---: |
| Split each word into two 32-bit halves at width 52 | 1,200 | 123,600 |
| Use one 64-bit packing at any admissible fixed width | 600 | At least 125,400 |

Splitting saves at least 1,800 coefficient slots per permutation and doubles the number of polynomial products. The account measures cumulative output length when every unreduced product is materialized in a fixed-width dense buffer, including its zero entries. Each decoder reads a polynomial reconstructed from the buffer. The proof establishes the numerical tradeoff for arbitrary binary-linear encoders and decoders in the stated layouts. It leaves runtime, peak memory, data movement on particular hardware and cryptographic prover cost unmeasured. The established Boolean upper bound remains 38,400 ANDs.

PR 34 supplies a width-52 binary packing for 32 channels. Its unreduced products occupy 103 slots. PR 203 proves that a single 64-channel layout requires width at least 105 and therefore at least 209 slots per product. The circuit performs 25 lane operations per round for 24 rounds. [32-channel construction](https://github.com/MuncleUscles/keccak-proving/pull/34) · [Universal lower bound](https://github.com/MuncleUscles/keccak-proving/pull/203)

## Proof and replay

The selected declaration is `FullRoundPackingCost.result`. It was kernel-checked with Lean 4.36.0 at trust level zero and uses `propext`, `Classical.choice` and `Quot.sound`. The stronger proof exceeds the current production verifier’s two-million-node limit during canonical import. This companion records the proof and authorship. It carries no separate points award. [Full proof artifact](proof.json)

Use Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Place the six public JSON artifacts named in the replay script in an input directory. The script verifies every SHA-256 digest and compiles all seven modules, including the comparison theorem. [Input digests and replay driver](replay.py) · [Upstream research artifacts](https://github.com/MuncleUscles/keccak-proving/tree/research/research/artifacts)

```sh
lake env python3 /path/to/replay.py /path/to/input-artifacts /path/to/fresh-build
```

sofakingdom82 directed the work with Codex. Codex developed the dense-buffer model and the formal comparison. The credited circuit, construction, and lower bound retain their respective authorship.

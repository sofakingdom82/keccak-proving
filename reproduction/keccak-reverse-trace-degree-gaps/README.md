# A lower bound for reconstructing the full Keccak round trace

Suppose a binary XOR–AND circuit receives the 1,600 bits of the **final** Keccak-f[1600] state. It must expose every earlier round-boundary bit by affine readout, including the original state. We obtain a lower bound of **38,403 binary AND gates** with arbitrary fanout and depth. Lean proves that three rank conditions suffice. The included exact rank calculations discharge those conditions computationally. The existing explicit reverse circuit uses 46,080 gates. A forward circuit produces the same 25 boundaries for exactly 38,400 gates under the published forward-trace rank certificate. [Reverse circuit by dhozil](https://github.com/MuncleUscles/keccak-proving/pull/512) · [Forward trace by Hrishikesh Huilgolkar](https://github.com/MuncleUscles/keccak-proving/blob/research/research/notes/full-keccak-round-trace-and-count.md)

## Three additional gates

Write S₀ through S₂₄ for the successive states and W for the span of the final affine inputs and all requested output coordinates. Degree is measured in the final input bits. The estimate counts one shared circuit across all 24 reverse transitions.

An inverse chi coordinate is cubic in its five input bits. The other inverse steps are affine. Lean proves that coordinates of S₂₃ have degree at most 3 and coordinates of S₂₂ have degree at most 9. For the inverse linear layer, its injectivity on the finite state space and the forward linearity of its bits imply equality of the forward and inverse coordinate spans. The polynomial identity for inverse chi is also used in the earlier reverse construction. [Inverse chi formula](https://github.com/MuncleUscles/keccak-proving/pull/512)

The three rank tests imply that W contains no functions of degrees 2, 4–6, or 10–18. They also show that all 38,400 historical output bits are independent modulo the final affine coordinates. To see the first assertion, a combination of degree at most 18 loses all its S₀ through S₂₁ coefficients by the 19th-order test. The remaining coordinates have degree at most 9. The seventh-order test gives the analogous reduction to degree 3. A combination of degree at most 2 loses its S₂₃ coefficients by the cubic test.

For each d in {1, 3, 9}, take the first gate with degree greater than d. Such a gate exists because a historical coordinate has degree above 18. Both operands have degree at most d, so this gate's degree lies between d+1 and 2d. Its class is independent of W and of all previously chosen gates. Otherwise its difference with a combination of the earlier chosen gates would belong to W and would have the same forbidden degree. These three independent gates add to the 38,400 independent readouts. The proof in proof.lean uses the official EthLib rounds for both the final inputs and the earlier boundaries.

## Exact finite observations

Each matrix row is a sum of the historical outputs over an affine face in final input coordinates. Output blocks and lanes are in increasing FIPS round and lane order. The third-order matrix uses 1,664 affine three-dimensional cubes. The next matrix uses high coefficients from one 16-dimensional affine cube. The largest calculation evaluates all 16,777,216 vertices of one 24-dimensional cube, streaming coefficient rows with at most five missing axes.

| Observed states | Orders retained | Matrix size | Binary rank | SHA-256 of row-major little-endian words |
| --- | --- | --- | --- | --- |
| S₂₃ | 3 | 1,664 × 1,600 | 1,600 | `54f02f991d47c25515b686102bb5a5e598119e591e2dc57366dad44bf65e82a2` |
| S₀ … S₂₂ | ≥7 | 36,928 × 36,800 | 36,800 | `7d4a7c5a88fd383125ead6f23aea0e6aa904dfd405a5a27c5d37c77245f8fd74` |
| S₀ … S₂₁ | ≥19 | 35,328 × 35,200 | 35,200 | `688baf73da5d1c5e28140302cb5a94352cde3745e82d14688b046715835dd16f` |

The eight-column block elimination and M4RI PLUQ with reversed row and word order agreed on all three ranks. The matrix generator is shared. Every computed inverse round was checked by running the forward round on the recovered state. The forward implementation agreed with XKCP on 48 intermediate states covering 1,200 lanes. Two complete degree-19 rows are also recomputed by direct vertex summation. [Pinned XKCP vectors](https://github.com/XKCP/XKCP/blob/d789b57c26dd7d5f628f7527c2bd006bc33b6a93/tests/TestVectors/KeccakF-1600-IntermediateValues.txt)

## Replay

Use a little-endian host, C++20 and OpenMP. Keep assertions enabled.

```sh
c++ -O3 -std=c++20 trace.cpp -o ranks
c++ -O3 -fopenmp -std=c++20 high19.cpp -o high19
REVERSE_TRACE_MATRIX=cubic.bin ./ranks cubic
REVERSE_TRACE_MATRIX=order7.bin ./ranks
REVERSE_TRACE_MATRIX=order19.bin ./high19
sha256sum cubic.bin order7.bin order19.bin
```

To reproduce the independent elimination, build the same sources with `-DUSE_M4RI` and link `-lm4ri` after the source file. The tested M4RI release was 20200125. Build and run vectors.cpp to print the two XKCP trajectories. For every line labeled “After iota” in the pinned reference, concatenate the next five rows of five hexadecimal lane words and compare them with the next output line.

Hrishikesh Huilgolkar supplied the forward C++ round, SplitMix sample generator and block elimination. The Lean affine-wire definitions, Boolean coefficient machinery and earlier full-round degree work are credited in the proof. The reverse witness, three derivative matrices and degree-gap gate count are the contribution of sofakingdom82 with OpenAI Codex. The finite elimination runs are outside the Lean kernel. This bound applies to reconstructing the complete internal trace.

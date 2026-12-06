# A quadratic norm obstruction for binary product packings

Let a shared binary-linear encoder map k input bits into A × K. A binary-linear decoder must recover all k coordinate products after one multiplication. Suppose A is a finite-dimensional commutative binary algebra containing a solution of t² + t + 1 = 0, and K is the field of 2ᵈ elements. For odd prime-power d ≥ 7, the argument below gives

**2k ≤ dim₂ A + d.**

This applies to any product of even-degree primary factors in A, including repeated factors. In particular, irreducible factors of degrees (2,4,4,7) support at most eight products and (4,4,4,7) support at most nine. The width-44 proof left both of these local bounds open. [Earlier factor classification](width-44.md) · [Earlier two-factor theorem](https://github.com/MuncleUscles/keccak-proving/pull/154)

The complete mixed bound below is a mathematical argument for review. Lean checks the quadratic reduction, the progression lemma and the binary matrix classification. The trace pairing and the passage between those lemmas are part of the written argument. A separate exhaustive computation verifies the remaining finite-field assertion for d = 7. The global 45-channel endpoint also requires a separate assignment and place-count argument.

## Cancelling the even-degree factors

Write P and E for the two components of the encoder and L and D for the corresponding parts of the decoder. Put Ω = F₄ with generator ω satisfying ω² + ω + 1 = 0. Consider the paired binary inputs

    W = { (x,y) | P(x) + t P(y) = 0 }.

Its binary dimension is at least 2k − dim₂ A. The operation (x,y) ↦ (y,x+y) preserves W and gives multiplication by ω when a pair denotes x + ωy. In A the expression P(x)² + P(x)P(y) + P(y)² vanishes on W. Applying the product law three times gives

    D(E(x)² + E(x)E(y) + E(y)²) = x² + xy + y².

The right side in coordinate i equals 1 exactly when (xᵢ,yᵢ) is nonzero. Consequently (x,y) ↦ E(x) + ωE(y) injects W, Ω-linearly, into M = K(ω). Let the bar denote the conjugation of M over K. The input to D in this formula is the norm z z̄ of the image z.

If 2k > dim₂ A + d, the image contains an Ω-subspace U of dimension r = (d+1)/2. The original coordinate maps into Ω separate points of U. Choose r of them forming a basis of the dual of U, and write f₁,…,fᵣ for those forms. Each indicator of fᵢ(z) ≠ 0 is therefore a binary-linear functional of z z̄ on U. [Lean reduction](QuadraticResidual.lean)

Every even-degree irreducible has a residue field containing Ω. Lift a root modulo q to a polynomial p. Raising p²+p+1 to a sufficiently large power of two gives a root modulo qᵉ using the Frobenius identity. The Chinese remainder theorem combines these choices over coprime primary components. With no odd component the paired-input argument gives 2k ≤ dim₂ A directly. [Quadratic scalar bound](QuadraticScalar.lean) · [Even-degree primary factors](EvenDegreeScalar.lean)

## Two independent reads force a progression

The trace pairing on K represents the i-th binary read by cᵢ ∈ K. On U its Hermitian form is

    Hᵢ(z,w) = Tr(M/Ω)(cᵢ z w̄) = fᵢ(z) overline(fᵢ(w)).

Indeed the two diagonals agree by the norm formula and the restriction of Tr(M/Ω) to K equals Tr(K/F₂) since d is odd. The diagonals of a Hermitian form over Ω determine the form. Evaluating at z+w and z+ωw recovers both binary coordinates of its off-diagonal value.

The cᵢ are independent over F₂. A binary relation between them can be tested on a vector dual to any selected coordinate. If d is a power of the odd prime p, every proper subfield of K lies in its unique subfield of dimension d/p. Since r > d/p, at least one ratio cⱼ/c₁ generates K over F₂. Call this ratio s. It also has degree d over Ω in M, since d is odd.

Take orthogonality in M with respect to the nondegenerate form Tr(M/Ω)(z w̄). The kernel H of fⱼ in U has dimension r−1, and cⱼ H = U⊥ since both sides have dimension d−r = r−1. In the same way the kernel of f₁ is sH. The two hyperplanes are distinct, so U = H + sH.

For a subspace H of dimension m with dim(H+sH) = m+1, put H₀ = H ∩ s⁻¹H. Its dimension is m−1. When m > 1 the sum H₀+sH₀ lies in H and has dimension at least m, because no nonzero proper Ω-subspace can be stable under s. Such a subspace would be stable under the entire field Ω[s] = M. Induction from a line gives H = a spanΩ(1,s,…,sᵐ⁻¹), and U = a spanΩ(1,s,…,sʳ⁻¹). This progression step is a special case of linear Vosper theory. [Bachoc, Serra and Zémor](https://arxiv.org/abs/1501.00602) · [Lean progression lemma](ProgressionStep.lean)

## At most three independent reads on the progression

In the displayed basis of U, the (i,j) coefficient of a Hermitian read is Tr(M/Ω)(c aā sⁱ⁺ʲ). All these coefficients are binary and depend only on i+j. For a recovered coordinate f, the diagonal entries are bᵢ = 1 when f is nonzero on basis element i, and 0 otherwise. All its nonzero values on basis elements are the same: their pairwise Hermitian products are nonzero binary elements and hence equal 1. The matrix therefore has entries bᵢ bⱼ.

If an interior bᵢ equals 1, equality along its anti-diagonal forces bᵢ₋₁ bᵢ₊₁ = 1. This propagates to both ends. If all interior entries vanish, both ends cannot equal 1 because b₀ bᵣ₋₁ = b₁ bᵣ₋₂. Up to an Ω scalar, the only possible nonzero coordinate forms are the first coordinate, the last coordinate and the sum of all coordinates. These span at most three directions. The choice of r ≥ 4 independent forms gives a contradiction. [Lean matrix classification](BinaryHankelDirections.lean)

## Independent seven-degree computation

The C++20 program represents K as F₂[X]/(X⁷+X+1) and computes each norm in M directly. It enumerates reduced row-echelon bases of every four-dimensional Ω-subspace containing 1. Multiplication by a nonzero scalar preserves recoverability because it multiplies the norm by a fixed nonzero element of K. Every subspace can be scaled to contain 1. Within each orbit the code checks that exactly 85 distinct normalized spaces occur. For every representative it compares all 127 nonzero binary reads against all 85 projective coordinate indicators, on every one of the 256 inputs. The common kernel of the recovered coordinates gives their rank. [Executable source](check-septic-norms.cpp)

| Independent coordinates recovered | Scalar orbits |
| --- | ---: |
| 0 | 3,584 |
| 1 | 828 |
| 2 | 0 |
| 3 | 21 |
| 4 | 0 |

The total was 376,805 subspaces containing 1, in 4,433 scalar orbits. Compile and run in the companion's proof sandbox with a C++20 compiler.

```sh
c++ -std=c++20 -O2 check-septic-norms.cpp -o check-septic-norms
./check-septic-norms
```

Research direction and public contribution by sofakingdom82. Codex developed the proof argument, Lean reductions and finite-field check. The earlier single-field obstruction and its authors are recorded in the project's field-packing result. [PR 93](https://github.com/MuncleUscles/keccak-proving/pull/93)

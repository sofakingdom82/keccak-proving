import FiveEvidence51

namespace ScaledPrices51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit AlgebraGroupImages
variable {K : Type} [CommRing K] [Algebra F K] [FiniteDimensional F K]
variable {J : Fin 3→Type} [∀ j,Field (J j)] [∀ j,Algebra F (J j)] [∀ j,FiniteDimensional F (J j)]
variable {k : ℕ} (E : V k→ₗ[F] K) (P : V k→ₗ[F] (∀ j,J j))
    (D : K→ₗ[F] V k) (L : (∀ j,J j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem bound (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0)
    (g : Fin 3→ℕ) (j : Fin 3) (degree : finrank F (J j)=2*g j+1) (opt : g j=3 ∨ g j=4 ∨ g j=5)
    (S : Subalgebra F K) (dim : finrank F S=4) (root : ∃ t : S,t*t+t+1=0) (u : Kˣ)
    (inside : ∀ x∈image E pick j,(↑u⁻¹:K)*x∈S) : OddGroupPrices51.fee pick g j≤2 := by
  let G := group pick j
  let enc : G→ₗ[F] S := (((Algebra.lmul F K (↑u⁻¹:K)).comp E).comp G.subtype).codRestrict
    S.toSubmodule (fun x => inside _ ⟨x.val,x.property,rfl⟩)
  let dec := D.comp ((Algebra.lmul F K ((u:K)*u)).comp S.val.toLinearMap)
  let T := ((LinearMap.proj j).comp P).comp G.subtype
  let B := L.comp (LinearMap.single F J j)
  have works (x y : G) : dec (enc x*enc y)+B (T x*T y)=x.val*y.val := by
    change D (((u:K)*u)*(((↑u⁻¹:K)*E x.val)*((↑u⁻¹:K)*E y.val)))+B _=_
    rw [show ((u:K)*u)*(((↑u⁻¹:K)*E x.val)*((↑u⁻¹:K)*E y.val))=
      ((u:K)*(↑u⁻¹:K))*((u:K)*(↑u⁻¹:K))*(E x.val*E y.val) by ring,Units.mul_inv,one_mul,one_mul]
    exact GroupSepticPrices.local_law E P D L law pick only j x.val y.val x.property
  have pk : PackA (finrank F G) (S×J j) := from_subspace G (enc.prod T) (dec.coprod B) works le_rfl
  obtain ⟨t,ht⟩ := root
  have cap := OddCaps51.mixed t ht (show finrank F (J j)=7 ∨ finrank F (J j)=9 ∨ finrank F (J j)=11 by omega) pk
  change finrank F G-g j≤2
  omega

#print axioms bound
end
end ScaledPrices51

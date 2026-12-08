import AlgebraGroupImages
import IsolatedSeptic

namespace GroupSepticPrices
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit AlgebraGroupImages
variable {k : ℕ} {J : Fin 3→Type} [∀ j,Field (J j)] [∀ j,Algebra F (J j)] [∀ j,FiniteDimensional F (J j)]
variable {Q : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,J j)) (D : Q→ₗ[F] V k) (L : (∀ j,J j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
variable (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0)

def fee (pick : Fin k→Fin 3) (j : Fin 3) := finrank F (group pick j)-3

theorem covers (pick : Fin k→Fin 3) : k≤9+∑ j,fee pick j := by
  classical
  have total : (∑ j,finrank F (group pick j))=k := by
    trans ∑ j : Fin 3,(Finset.univ.filter fun i => pick i=j).card
    · exact Finset.sum_congr rfl (fun j _ => ResidualCoordinates.dim (fun i => pick i=j))
    have eq := Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin 3))) (g:=pick)
    simpa using eq
  simp only [Fin.sum_univ_three,fee] at *
  omega

include law only in
theorem local_law (j : Fin 3) (x y : V k) (hx : x∈group pick j) :
    D (E x*E y)+(L.comp (LinearMap.single F J j)) (P x j*P y j)=x*y := by
  rw [←law]
  congr 1
  apply congrArg L
  funext t
  by_cases eq : t=j
  · subst t; simp
  · simp [Pi.single_eq_of_ne eq,Pi.mul_apply,outside P pick only eq hx]

include law only in
theorem cap {q : ℕ} (j : Fin 3) (degree : finrank F Q=2*q) (root : ∃ u : Q,u*u+u+1=0)
    (seven : finrank F (J j)=7) : fee pick j≤q := by
  obtain ⟨u,hu⟩ := root
  let G := group pick j
  let enc := E.prod ((LinearMap.proj j).comp P)
  let dec := D.coprod (L.comp (LinearMap.single F J j))
  have pack : PackA (finrank F G) (Q×J j) := from_subspace G (enc.comp G.subtype) dec
    (fun x y => local_law E P D L law pick only j x.val y.val x.property) le_rfl
  have bd := PrimeNormDescent.bound (K:=J j) u hu (by rw [seven]; decide) (by rw [seven]) pack
  change finrank F (group pick j)-3≤q
  dsimp [G] at bd
  omega

variable {K H : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Field H] [Algebra F H] [FiniteDimensional F H]

private theorem component_cap {q : ℕ} (j : Fin 3) (enc : V k→ₗ[F] K) (dec : K→ₗ[F] V k)
    (localLaw : ∀ x y : group pick j,dec (enc x.val*enc y.val)+(L.comp (LinearMap.single F J j)) (P x.val j*P y.val j)=x.val*y.val)
    (degree : finrank F K=2*q) (seven : finrank F (J j)=7) : fee pick j≤q := by
  obtain ⟨u,hu⟩ := EvenDegreeScalar.field_root K degree
  let G := group pick j
  let e := enc.prod ((LinearMap.proj j).comp P)
  let d := dec.coprod (L.comp (LinearMap.single F J j))
  have pack : PackA (finrank F G) (K×J j) := from_subspace G (e.comp G.subtype) d localLaw le_rfl
  have bd := PrimeNormDescent.bound (K:=J j) u hu (by rw [seven]; decide) (by rw [seven]) pack
  change finrank F (group pick j)-3≤q
  dsimp [G] at bd
  omega

variable (A : V k→ₗ[F] K) (C : V k→ₗ[F] H) (B : K→ₗ[F] V k) (N : H→ₗ[F] V k)
    (works : ∀ x y,B (A x*A y)+N (C x*C y)+L (P x*P y)=x*y)

include works only in
theorem axis {a b : ℕ} (j : Fin 3) (dk : finrank F K=2*a) (dh : finrank F H=2*b) (seven : finrank F (J j)=7) :
    ((∀ z∈image (A.prod C) pick j,z.2=0) → fee pick j≤a) ∧
    ((∀ z∈image (A.prod C) pick j,z.1=0) → fee pick j≤b) := by
  have recover := local_law (A.prod C) P (B.coprod N) L works pick only j
  constructor
  · intro zero
    apply component_cap P L pick j A B _ dk seven
    intro x y
    have stop : C x.val=0 := zero _ ⟨x.val,x.property,rfl⟩
    have h := recover x.val y.val x.property
    change B _+N (C x.val*C y.val)+_=_ at h
    simpa [stop] using h
  · intro zero
    apply component_cap P L pick j C N _ dh seven
    intro x y
    have stop : A x.val=0 := zero _ ⟨x.val,x.property,rfl⟩
    have h := recover x.val y.val x.property
    change B (A x.val*A y.val)+N _+_=_ at h
    simpa [stop] using h

#print axioms axis
end
end GroupSepticPrices

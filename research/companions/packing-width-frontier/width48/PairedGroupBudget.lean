import QuadraticCriticalShare

namespace PairedGroupBudget
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev I := Fin 3
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
variable {Q : Type} [Field Q] [Algebra F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,K j))
    (D : Q→ₗ[F] V k) (L : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem count (g : I→ℕ) (extra : ℕ) (pick : Fin k→I)
    (only : ∀ i j,j≠pick i → P (unit i) j=0) (anchor : I)
    (silent : ∀ i,pick i≠anchor → E (unit i)=0)
    (single : ∀ j,¬PackA (g j+1) (K j)) (pair : ∀ j,¬PackA (g j+extra+1) (Q×K j)) :
    k≤(∑ j,g j)+extra := by
  classical
  have bound (j : I) : (Finset.univ.filter fun i => pick i=j).card≤(g j+if j=anchor then extra else 0) := by
    let S := CoordinatePartition.space (fun i => pick i=j)
    let T := (LinearMap.proj j).comp P
    let M := L.comp (LinearMap.single F K j)
    have recover (x y : S) : D (E x.val*E y.val)+M (T x.val*T y.val)=x.val*y.val := by
      rw [←law]; congr 1
      change L (Pi.single j (T x.val*T y.val))=L _
      congr 1
      funext t
      by_cases h : t=j
      · subst t; simp [T]
      · have vanished : P x.val t=0 := by
          apply CoordinatePartition.from_units (fun i => pick i=j) ((LinearMap.proj t).comp P) _ x.val x.property
          intro i hi; exact only i t (hi ▸ h)
        simp [Pi.single_eq_of_ne h,Pi.mul_apply,vanished]
    by_cases h : j=anchor
    · simp only [if_pos h]
      by_contra! many
      apply pair j
      apply from_subspace S ((E.prod T).comp S.subtype) (D.coprod M) _ (by rw [ResidualCoordinates.dim]; omega)
      exact recover
    · simp only [if_neg h]
      by_contra! many
      apply single j
      apply from_subspace S (T.comp S.subtype) M _ (by rw [ResidualCoordinates.dim]; omega)
      intro x y
      have eq : E x.val=0 := by
        apply CoordinatePartition.from_units (fun i => pick i=j) E _ x.val x.property
        intro i hi; exact silent i (hi ▸ h)
      simpa [eq] using recover x y
  have total := Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset I)) (g:=pick)
  have upper := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => bound j)
  simp at total
  have sum : (∑ j : I,(g j+if j=anchor then extra else 0))=(∑ j,g j)+extra := by
    simp [Finset.sum_add_distrib]
  omega
#print axioms count
end
end PairedGroupBudget

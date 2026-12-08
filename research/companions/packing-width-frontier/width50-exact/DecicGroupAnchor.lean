import DecicGroup

namespace DecicGroupAnchor
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {K : Fin 3→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
variable {Q : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,K j))
    (D : Q→ₗ[F] V k) (L : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
/-- If the degree-ten field has encoder rank at least seven and kernel dimension at
most three, all its live columns belong to the same odd-field group. -/
theorem anchor (degree : finrank F Q=10) (high : 7≤finrank F (range E)) (thin : finrank F (ker D)≤4)
    (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0) :
    ∃ j : Fin 3,∀ i,pick i≠j → E (unit i)=0 := by
  classical
  by_cases hit : ∃ a,E (unit a)≠0
  · obtain ⟨a,live⟩ := hit
    refine ⟨pick a,?_⟩
    intro b diff
    by_contra survives
    let p := fun i => pick i=pick a
    apply DecicGroup.separate p a b rfl diff E D live survives degree high thin
    intro x hx y hy
    have full : P x*P y=0 := by
      funext t
      by_cases inGroup : t=pick a
      · subst t
        have zero : P y (pick a)=0 := by
          apply CoordinatePartition.from_units (fun i => ¬p i) ((LinearMap.proj (pick a)).comp P) _ y hy
          intro i outside
          exact only i _ (Ne.symm outside)
        simp [Pi.mul_apply,zero]
      · have zero := GroupImageBudget.outside P pick only inGroup hx
        simp [Pi.mul_apply,zero]
    simpa [full,CoordinatePartition.mixed p x y hx hy] using law x y
  · exact ⟨0,fun i _ => by by_contra live; exact hit ⟨i,live⟩⟩

#print axioms anchor
end
end DecicGroupAnchor

import GroupImageBudget

namespace TwoDimensionalGroups
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit GroupImageBudget
variable {K : Fin 3→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
variable {Q : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,K j))
    (D : Q→ₗ[F] V k) (L : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem anchor (g : Fin 3→ℕ) (single : ∀ j,¬PackA (g j+1) (K j))
    (large : 2<finrank F (range E)) (thin : finrank F (ker D)≤2)
    (surplus : (∑ j,g j)+5≤k) (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0) :
    ∃ j : Fin 3,∀ i,pick i≠j → E (unit i)=0 := by
  classical
  by_contra! many
  let U := image E pick
  have cap (i : Fin 3) : finrank F (U i)≤2 := by
    obtain ⟨a,diff,nz⟩ := many i
    have mem : E (unit a)∈U (pick a) := ⟨_,SmallFieldGroup.unit_mem (show pick a=pick a from rfl),rfl⟩
    have prod (x) (hx : x∈U i) : E (unit a)*x∈ker D :=
      GroupImageBudget.cross E P D L law pick only diff mem hx
    exact (finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (U i) (ker D) nz prod)).trans thin
  have fees := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => GroupImageBudget.price E P D L law pick only j (g j) (single j))
  have groupDim (j : Fin 3) : finrank F (group pick j)=(Finset.univ.filter fun i => pick i=j).card :=
    ResidualCoordinates.dim _
  have counted : (∑ j : Fin 3,finrank F (group pick j))=k := by
    simp_rw [groupDim]
    simpa using (Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin 3))) (g:=pick))
  rw [counted,Finset.sum_add_distrib] at fees
  have sum : 5≤∑ j,finrank F (U j) := by
    change _≤(∑ j,g j)+(∑ j,finrank F (U j)) at fees
    omega
  rw [Fin.sum_univ_three] at sum
  have cross (i j : Fin 3) (ne : i≠j) (x) (hx : x∈U i) (y) (hy : y∈U j) : x*y∈ker D :=
    GroupImageBudget.cross E P D L law pick only ne hx hy
  have collapse := ThreeGroupDimension.bound (U 0) (U 1) (U 2) (ker D) thin (cap 0) (cap 1) (cap 2) sum
    (cross 0 1 (by decide)) (cross 0 2 (by decide)) (cross 1 2 (by decide))
  have le := Submodule.finrank_mono (GroupImageBudget.spans E pick)
  change finrank F (range E)≤finrank F (U 0⊔U 1⊔U 2 : Submodule F Q) at le
  omega

#print axioms anchor
end
end TwoDimensionalGroups

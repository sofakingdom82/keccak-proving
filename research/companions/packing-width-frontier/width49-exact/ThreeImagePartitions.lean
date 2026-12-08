import TwoAxisPartitions

namespace ThreeImagePartitions
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (T : Fin 3→Submodule F (K×H))

def all := T 0⊔T 1⊔T 2
def rest := ![T 1⊔T 2,T 0⊔T 2,T 0⊔T 1]

theorem partition (i : Fin 3) : T i⊔rest T i=all T := by
  fin_cases i <;> simp [all,rest,sup_assoc,sup_comm] <;> exact sup_left_comm .. 

theorem other {i j : Fin 3} (ne : j≠i) : T j≤rest T i := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact le_sup_left | exact le_sup_right

theorem reg_mono {U V : Submodule F (K×H)} (sub : U≤V) (u : Regular U) : Regular V := by
  obtain ⟨x,hx,nz⟩ := u; exact ⟨x,sub hx,nz⟩

theorem dim_sum {Q : Type} [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]
    (X Y : Submodule F Q) : finrank F (X⊔Y : Submodule F Q)≤finrank F X+finrank F Y := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

theorem size (i : Fin 3) : finrank F (all T)≤finrank F (T i)+finrank F (rest T i) := partition T i ▸ dim_sum (T i) (rest T i)

theorem size_first (i : Fin 3) : finrank F (first (all T))≤finrank F (first (T i))+finrank F (first (rest T i)) := by
  rw [←partition T i]; change finrank F ((T i⊔rest T i).map (LinearMap.fst F K H))≤_
  rw [Submodule.map_sup]; exact dim_sum _ _

theorem size_second (i : Fin 3) : finrank F (second (all T))≤finrank F (second (T i))+finrank F (second (rest T i)) := by
  rw [←partition T i]; change finrank F ((T i⊔rest T i).map (LinearMap.snd F K H))≤_
  rw [Submodule.map_sup]; exact dim_sum _ _

variable (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (cross : ∀ i j : Fin 3,i≠j → ∀ x∈T i,∀ y∈T j,D (x.1*y.1)+M (x.2*y.2)=0)

include cross in
private theorem pair_cross (i j l : Fin 3) (nj : i≠j) (nl : i≠l) (x : K×H) (hx : x∈T i)
    (y : K×H) (hy : y∈T j⊔T l) : D (x.1*y.1)+M (x.2*y.2)=0 := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  have h := congrArg₂ (· + ·) (cross i j nj x hx v hv) (cross i l nl x hx w hw)
  simpa [mul_add,map_add,add_assoc,add_left_comm,add_comm] using h

include cross in
theorem part_cross (i : Fin 3) : ∀ x∈T i,∀ y∈rest T i,D (x.1*y.1)+M (x.2*y.2)=0 := by
  fin_cases i
  · exact pair_cross T D M cross 0 1 2 (by decide) (by decide)
  · exact pair_cross T D M cross 1 0 2 (by decide) (by decide)
  · exact pair_cross T D M cross 2 0 1 (by decide) (by decide)

end
end ThreeImagePartitions

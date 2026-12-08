import ThinProductPlanes

namespace ThreeGroupDimension
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem bound (A B C W : Submodule F K) (thin : finrank F W≤2)
    (da : finrank F A≤2) (db : finrank F B≤2) (dc : finrank F C≤2)
    (total : 5≤finrank F A+finrank F B+finrank F C)
    (ab : ∀ a∈A,∀ b∈B,a*b∈W) (ac : ∀ a∈A,∀ c∈C,a*c∈W) (bc : ∀ b∈B,∀ c∈C,b*c∈W) :
    finrank F (A⊔B⊔C : Submodule F K)≤2 := by
  have an : A≠⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have bn : B≠⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have cn : C≠⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  by_cases a : finrank F A=2
  · by_cases b : finrank F B=2
    · obtain ⟨eq,sub⟩ := ThinProductPlanes.collapse A B C W (by omega) (by omega) an cn ab ac bc
      subst B
      rw [sup_idem,sup_of_le_left sub]
      exact da
    · obtain ⟨eq,sub⟩ := ThinProductPlanes.collapse A C B W (by omega) (by omega) an bn ac ab
        (fun c hc b hb => mul_comm b c ▸ bc b hb c hc)
      subst C
      rw [sup_of_le_left sub,sup_idem]
      exact da
  · obtain ⟨eq,sub⟩ := ThinProductPlanes.collapse B C A W (by omega) (by omega) bn an bc
      (fun b hb a ha => mul_comm a b ▸ ab a ha b hb)
      (fun c hc a ha => mul_comm a c ▸ ac a ha c hc)
    subst C
    rw [sup_of_le_right sub,sup_idem]
    exact db

#print axioms bound
end
end ThreeGroupDimension

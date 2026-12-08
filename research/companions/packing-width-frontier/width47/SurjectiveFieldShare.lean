import PackingOddDegree23

namespace SurjectiveFieldShare
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [CommRing R] [Algebra F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
variable (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y) (onto : Function.Surjective E)

include law onto in
private theorem support (f : Module.Dual F (V k)) (kill : range L≤ker f) (nonzero : f≠0) (i : Fin k) :
    f (unit i)=0 ↔ E (unit i)=0 := by
  have read (x y : V k) : f (D (E x*E y))=f (x*y) := by
    have h := congrArg f (law x y)
    rw [map_add,show f (L (P x*P y))=0 from kill ⟨_,rfl⟩,add_zero] at h
    exact h
  constructor
  · intro fi
    by_contra u
    have vanish (q : Q) : f (D q)=0 := by
      obtain ⟨y,hy⟩ := onto (q/E (unit i))
      have eq : E (unit i)*E y=q := by rw [hy,mul_comm,div_mul_cancel₀ _ u]
      rw [←eq,read,mul_comm,SmallFieldGroup.supported_mul,map_smul,fi,smul_zero]
    apply nonzero
    apply LinearMap.ext
    intro x
    have h := read x 1
    rw [mul_one] at h
    exact h.symm.trans (vanish _)
  · intro ei
    have h := read (unit i) 1
    simpa only [ei,zero_mul,map_zero,mul_one] using h.symm

include law onto in
/-- When the whole field is reached, the rest of the decoder misses at most one binary output dimension. -/
theorem bound : k≤finrank F (range L)+1 := by
  classical
  let U := (range L).dualAnnihilator
  have rank := Subspace.finrank_add_finrank_dualAnnihilator_eq (range L)
  rw [finrank_fin_fun] at rank
  have small : finrank F U≤1 := by
    by_cases empty : U=⊥
    · have zero : finrank F U=0 := Submodule.finrank_eq_zero.mpr empty
      omega
    obtain ⟨g,hg,gn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot empty
    have sub : U≤Submodule.span F {g} := by
      intro f hf
      by_cases zero : f=0
      · rw [zero]; exact Submodule.zero_mem _
      have eq : f=g := by
        apply LinearMap.ext
        intro x
        rw [←sum_unit x,map_sum,map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,map_smul]
        congr 1
        have same := (support E P D L law onto f ((range L).mem_dualAnnihilator f |>.mp hf) zero i).trans
          (support E P D L law onto g ((range L).mem_dualAnnihilator g |>.mp hg) gn i).symm
        have bits (z : F) : z=0 ∨ z=1 := by revert z; decide
        rcases bits (f (unit i)) with a|a <;> rcases bits (g (unit i)) with b|b <;> simp_all
      rw [eq]
      exact Submodule.subset_span (Set.mem_singleton g)
    have h := Submodule.finrank_mono sub
    rwa [finrank_span_singleton gn] at h
  change finrank F (range L).dualAnnihilator≤1 at small
  omega

#print axioms bound
end
end SurjectiveFieldShare

import ThreeSepticGroups
import HyperplaneFieldShare

namespace ThinDecoderGroups
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev I := Fin 3
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
variable {Q : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,K j))
    (D : Q→ₗ[F] V k) (L : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem anchor (large : 2<finrank F (range E)) (thin : finrank F (ker D)≤1) (pick : Fin k→I)
    (only : ∀ i j,j≠pick i → P (unit i) j=0) :
    ∃ j : I,∀ i,pick i≠j → E (unit i)=0 := by
  classical
  let e (i : Fin k) := E (unit i)
  have cross (i j : Fin k) (diff : pick i≠pick j) : e i*e j∈ker D := by
    have ne : i≠j := fun eq => diff (congrArg pick eq)
    have zero : P (unit i)*P (unit j)=0 := by
      funext t; by_cases h : t=pick i
      · simp [Pi.mul_apply,only j t (h ▸ diff)]
      · simp [Pi.mul_apply,only i t h]
    have apart : unit i*unit j=0 := by
      funext t; by_cases h : t=i
      · subst t; simp [unit,ne,Ne.symm ne]
      · simp [unit,h,Ne.symm h]
    simpa [e,zero,apart] using law (unit i) (unit j)
  have shared (a b : Fin k) (ea : e a≠0) (eb : e b≠0) : pick a=pick b := by
    by_contra ne
    let z : ker D := ⟨_,cross a b ne⟩
    have nz : z≠0 := fun h => mul_ne_zero ea eb (congrArg Subtype.val h)
    have pos : 0<finrank F (ker D) := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨z,nz⟩
    have one : finrank F (ker D)=1 := by omega
    let S := Submodule.span F ({e a,e b} : Set Q)
    have all (i : Fin k) : e i∈S := by
      by_cases live : e i=0
      · rw [live]; exact S.zero_mem
      by_cases h : pick i=pick a
      · let w : ker D := ⟨_,cross i b (h ▸ ne)⟩
        have nw : w≠0 := fun t => mul_ne_zero live eb (congrArg Subtype.val t)
        have eq : e i=e a := mul_right_cancel₀ eb (congrArg Subtype.val (HyperplaneFieldShare.line_eq one nw nz))
        exact eq ▸ Submodule.subset_span (Set.mem_insert _ _)
      · let w : ker D := ⟨_,cross a i (Ne.symm h)⟩
        have nw : w≠0 := fun t => mul_ne_zero ea live (congrArg Subtype.val t)
        have eq : e i=e b := mul_left_cancel₀ ea (congrArg Subtype.val (HyperplaneFieldShare.line_eq one nw nz))
        exact eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have sub : range E≤S := by
      rintro _ ⟨x,rfl⟩; rw [←sum_unit x,map_sum]
      apply S.sum_mem; intro i _
      rw [map_smul]; exact S.smul_mem _ (all i)
    have bounded := Submodule.finrank_mono sub
    have room := finrank_span_le_card (R:=F) ({e a,e b} : Set Q)
    have two : ({e a,e b} : Set Q).toFinset.card≤2 := by
      by_cases eq : e a=e b <;> simp [eq]
    change finrank F S≤_ at room
    omega
  by_cases live : ∃ a,e a≠0
  · obtain ⟨a,ea⟩ := live
    exact ⟨pick a,fun i h => by by_contra ei; exact h (shared i a ei ea)⟩
  · exact ⟨0,fun i _ => by by_contra ei; exact live ⟨i,ei⟩⟩

#print axioms anchor
end
end ThinDecoderGroups

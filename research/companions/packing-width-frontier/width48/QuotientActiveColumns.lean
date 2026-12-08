import QuarticCriticalShare

namespace QuotientActiveColumns
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
/-- Modding out the complementary decoder leaves a diagonal identity. If the
encoder rank exceeds the quotient decoder's kernel dimension, every active
input is detected in the quotient and the active columns are independent. -/
theorem support (strong : finrank F (ker ((range L).mkQ.comp D))<finrank F (range E)) :
    finrank F (space fun i => E (unit i)≠0)=finrank F (range E) := by
  classical
  let T := (range L).mkQ.comp D
  let p := fun i => E (unit i)≠0
  let S := space p
  have diag (i : Fin k) (x : V k) : T (E (unit i)*E x)=x i • (range L).mkQ (unit i) := by
    have h := congrArg (range L).mkQ (law (unit i) x)
    have vanish (r : R) : (range L).mkQ (L r)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,rfl⟩
    rw [map_add,vanish,add_zero,
      mul_comm (unit i) x,SmallFieldGroup.supported_mul,map_smul] at h
    exact h
  have detects (i : Fin k) (hi : p i) : (range L).mkQ (unit i)≠0 := by
    intro zero
    have inc (x) (hx : x∈range E) : E (unit i)*x∈ker T := by
      obtain ⟨y,rfl⟩ := hx
      change T (E (unit i)*E y)=0
      rw [diag,zero,smul_zero]
    have le := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (range E) (ker T) hi inc)
    exact (Nat.not_le_of_gt strong) le
  have inj : Function.Injective (E.comp S.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have z : E x.val=0 := hx
    apply Subtype.ext
    funext i
    by_cases live : p i
    · have d := diag i x.val
      rw [z,mul_zero,map_zero] at d
      exact (smul_eq_zero.mp d.symm).resolve_right (detects i live)
    · exact x.property i live
  have eq : range (E.comp S.subtype)=range E := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro _ ⟨x,rfl⟩
      have sil : x-mask p x∈space (fun i => ¬p i) := by
        intro i h
        have a : p i := not_not.mp h
        simp [mask_apply,a]
      have killed := CoordinatePartition.from_units (fun i => ¬p i) E
        (fun i hi => not_not.mp hi) (x-mask p x) sil
      have hit : E (mask p x)=E x := by rwa [map_sub,sub_eq_zero,eq_comm] at killed
      exact ⟨⟨mask p x,fun i h => by simp [mask_apply,h]⟩,hit⟩
  have d := LinearMap.finrank_range_of_inj inj
  rw [eq] at d
  exact d.symm

#print axioms support
end
end QuotientActiveColumns

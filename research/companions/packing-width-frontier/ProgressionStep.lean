import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace ProgressionStep
noncomputable section
open Module Submodule
variable {F K : Type} [Field F] [AddCommGroup K] [Module F K] [FiniteDimensional F K]

/-- Starting at a single line and adjoining its translate m times generates
the span of v, T v, ..., T^m v. -/
def progression (T : K≃ₗ[F]K) (v : K) : ℕ→Submodule F K
  | 0 => span F {v}
  | m+1 => progression T v m  ⊔  (progression T v m).map T.toLinearMap

/-- The dimension-two case of linear Vosper rigidity. The hypothesis excludes
nonzero invariant subspaces up through the dimension under consideration. -/
theorem of_small_growth (T : K≃ₗ[F]K) (m : ℕ) (S : Submodule F K)
    (size : finrank F S=m+1) (growth : finrank F ↥(S ⊔ S.map T.toLinearMap)=m+2)
    (unstable : ∀ (V : Submodule F K),0 < finrank F V → finrank F V ≤ m+1 → ¬V.map T.toLinearMap ≤ V) :
    ∃ v : K,S=progression T v m := by
  induction m generalizing S with
  | zero =>
    obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank F S)
    have nz : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    refine ⟨v.val,Eq.symm (Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (by intro x h; rw [Set.mem_singleton_iff.mp h]; exact v.property)) ?_)⟩
    change finrank F S  ≤  finrank F ↥(Submodule.span F {v.val})
    rw [finrank_span_singleton nz]; omega
  | succ m ih =>
    let H := S ⊓ S.comap T.toLinearMap
    have mapped : H.map T.toLinearMap=S.map T.toLinearMap ⊓ S := by
      change (S ⊓ S.comap T.toLinearMap).map T.toLinearMap=_
      rw [Submodule.map_inf _ T.injective,Submodule.map_comap_eq_of_surjective T.surjective]
    have dimH : finrank F H=m+1 := by
      have dims := Submodule.finrank_sup_add_finrank_inf_eq S (S.map T.toLinearMap)
      have image := T.finrank_map_eq S
      have eq := T.finrank_map_eq H
      rw [mapped,inf_comm] at eq
      omega
    have low : H ⊔ H.map T.toLinearMap ≤ S :=
      sup_le inf_le_left (mapped ▸ inf_le_right)
    have strict : finrank F H < finrank F ↥(H ⊔ H.map T.toLinearMap) := by
      by_contra! bad
      have equal := Submodule.eq_of_le_of_finrank_le (le_sup_left : H ≤ H ⊔ H.map T.toLinearMap) bad
      exact unstable H (by omega) (by omega) ((le_sup_right : H.map T.toLinearMap ≤ H ⊔ H.map T.toLinearMap).trans equal.symm.le)
    have le := Submodule.finrank_mono low
    have dimSum : finrank F ↥(H ⊔ H.map T.toLinearMap)=m+2 := by omega
    have all := Submodule.eq_of_le_of_finrank_le low (by omega)
    obtain ⟨v,hv⟩ := ih H dimH dimSum (fun V pos small => unstable V pos (by omega))
    exact ⟨v,by rw [←all,hv]; rfl⟩

#print axioms of_small_growth
end
end ProgressionStep

import QuadraticChannelCut
import SurjectiveFieldShare

namespace QuadraticCriticalShare
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (degree : finrank F Q=2) (large : 2≤k)
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
variable (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y) (cap : ¬PackA (k-1) R)

include degree large law cap in
theorem maps : Function.Surjective E ∧ Function.Injective D ∧ Function.Injective P := by
  have same : k-2+1=k-1 := by omega
  have sizes := FactorRankBounds.bounds E P D L law (n:=k-2) (by rwa [same])
  have room := Submodule.finrank_le (range E)
  have onto : Function.Surjective E := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  have rank := D.finrank_range_add_finrank_ker
  have inj : Function.Injective D := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨onto,inj,?_⟩
  intro x y eq
  apply sub_eq_zero.mp
  by_contra nz
  exact cap (QuadraticChannelCut.cut degree E P D L law (x-y) nz (by rw [map_sub,eq,sub_self]))

include degree large law cap in
/-- A critical anchor missing the quadratic field cannot act injectively on the complement. -/
theorem misses (critical : finrank F R+3=2*k) (i : Fin k) (zero : E (unit i)=0)
    (regular : Function.Injective (fun x : R => P (unit i)*x)) : False := by
  have guards := maps degree large E P D L law cap
  have encoder : finrank F (range P)=k := (finrank_range_of_inj guards.2.2).trans (finrank_fin_fun F)
  have decoder := SurjectiveFieldShare.bound E P D L law guards.1
  have blocked := ZeroComponents.ranks P E L D (fun x y => (add_comm ..).trans (law x y)) i zero regular
  omega

#print axioms misses
end
end QuadraticCriticalShare

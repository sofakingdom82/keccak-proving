import KernelComplement

namespace DivisorIncidence
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
variable {r m : ℕ} (v : (Fin r→F)→ₗ[F] D m) (inj : Function.Injective v)
abbrev K (d : Divisor) := (multiples m d).comap v

include inj
theorem incompatible {a b : Divisor} (sep : Apart a b)
    (wa : wt a≤m) (wb : wt b≤m) (high : m<wt a+wt b) : K v a⊓K v b=⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot _).mpr
  by_contra ne
  have non : (v x:P)≠0 := fun h=>ne (inj ((Subtype.ext h).trans (map_zero v).symm))
  have left := (DivisorAmbient.membership a wa _ non).mp hx.1
  have right := (DivisorAmbient.membership b wb _ non).mp hx.2
  have limit := factor_wt (NineQuintics.combine sep left right)
  rw [wt_mul,wt_lift _ (v x).property] at limit; omega

theorem intersection_bound {a b : Divisor} (sep : Apart a b) (wa : wt a≤m) (wb : wt b≤m) :
    finrank F ↥(K v a⊓K v b)≤m+1-(wt a+wt b) := by
  by_cases low : wt a+wt b≤m
  · let L := K v a⊓K v b
    have le : L.map v≤multiples m (mulD a b) := by
      rw [←DivisorAmbient.intersect sep low]
      rintro y ⟨x,hx,rfl⟩; exact hx
    have eq := (Submodule.equivMapOfInjective v inj L).finrank_eq
    have dim := Submodule.finrank_mono le
    rw [DivisorAmbient.rank _ (by rwa [wt_mul]),wt_mul] at dim
    change finrank F L≤_
    omega
  · rw [incompatible v inj sep wa wb (by omega),finrank_bot]; omega

end
end DivisorIncidence

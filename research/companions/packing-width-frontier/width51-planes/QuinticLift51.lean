import FiniteQuinticBudget

namespace QuinticLift51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts CountProfiles ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {c : Code (V 51) 51 87}
def Bad (p : Profile 16) := total p weight=94 ∧ 40≤total p (fun i => i.val+1) ∧ 6≤p 1
instance (p : Profile 16) : Decidable (Bad p) := by unfold Bad; infer_instance

theorem exclude (hyp : Hyp 51 87) (I : Finset (Block c)) (profile : Profile 16) (fit : Fits profile (counts I))
    (bad : Bad profile) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I profile fit
  let T := classSet c J 5
  let infinity := T.filter fun q => q.val.e≠0
  let finite := T\infinity
  have six : 6≤T.card := (jr.numbers (1:Fin 16)).symm ▸ bad.2.2
  have one : infinity.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have xp := (Finset.mem_filter.mp hx).2
    have yp := (Finset.mem_filter.mp hy).2
    have both := separate c hyp (by rw [finrank_fin_fun]) (by decide)
      x.property y.property (fun eq => ne (Subtype.ext eq))
    exact both.2.elim xp yp
  have many : 5≤finite.card := by
    rw [show finite=T\infinity from rfl,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change 5≤T.card-infinity.card
    omega
  have cap := FiniteQuinticBudget.four hyp (by decide) J finite
    (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1)
    (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2)
    (fun i hi => by
      by_contra no
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,no⟩))
    (by rw [weight_sum jr,bad.1] <;> decide) (by rw [weight_sum jr,bad.1] <;> decide)
    (by rw [deficit_sum jr]; exact bad.2.1)
  omega

#print axioms exclude
end
end QuinticLift51

import Rows50
import Profiles50
import Boundary50
import MiddleCharges50
import WeightedProfile50
import QuinticLift50
import ReaderCharges50

namespace ProfileReduction50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders50 NonicFactors

private inductive Reason where
  | keep (i : Fin 17)
  | small | middle
  | lift (p : Row)
  | weighted (r : ℕ) (p : Row)
deriving Inhabited
private def Valid (x : Row) : Reason→Prop
  | .keep i => x=retained i
  | .small => total x SmallCharges50.low_price+6<50
  | .middle => total x MiddleCharges50.price+9<50
  | .lift p => Fits p x ∧ QuinticLift50.Bad p
  | .weighted r p => Fits p x ∧ WeightedProfile50.Bad p r
private instance (x : Row) (r : Reason) : Decidable (Valid x r) := by cases r <;> unfold Valid <;> infer_instance
private def reasons : Array Reason := #[
.keep 6,
.small,
.small,
.small,
.small,
.lift ![0,6,6,1,1,0,0,0,0,0,0,0,0,0,0],
.keep 1,
.weighted 5 ![0,6,7,2,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,0,1,0,0,0,0,0,0,0,0,0],
.weighted 5 ![0,6,8,0,1,0,0,0,0,0,0,0,0,0,0],
.keep 2,
.keep 10,
.weighted 3 ![4,6,6,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,6,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,6,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![5,6,6,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,6,0,1,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,1,1,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,6,1,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,5,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,5,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,5,2,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,5,2,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,6,2,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,2,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,6,1,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,0,1,0,1,0,0,0,0,0,0,0,0],
.keep 12,
.weighted 3 ![4,3,7,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,7,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,7,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,7,0,0,1,0,0,0,0,0,0,0,0,0],
.small,
.keep 15,
.weighted 3 ![3,4,7,0,0,0,1,0,0,0,0,0,0,0,0],
.keep 8,
.keep 16,
.small,
.keep 13,
.small,
.small,
.weighted 3 ![5,5,8,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,8,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,8,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,8,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 11,
.small,
.keep 14,
.lift ![0,6,5,3,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,3,0,0,0,0,0,0,0,0,0,0,0],
.keep 9,
.weighted 3 ![4,4,3,3,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,4,3,1,0,0,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![4,3,5,1,2,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,6,0,2,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,3,2,2,0,0,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![4,4,5,1,0,0,0,1,0,0,0,0,0,0,0],
.small,
.weighted 3 ![4,4,6,0,0,0,0,0,1,0,0,0,0,0,0],
.lift ![0,7,4,2,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,4,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,3,3,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,5,0,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,1,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,6,5,3,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,6,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,6,1,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,1,1,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,0,1,0,0,0,0,0,0,0,0],
.lift ![0,7,5,0,2,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,7,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,0,1,0,0,0,0,0,0,0,0,0],
.keep 4,
.lift ![0,7,5,1,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,0,2,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,0,1,0,0,0,0,0,0,0,0],
.weighted 4 ![0,8,7,1,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,2,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,0,3,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.weighted 4 ![5,4,9,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.keep 0,
.small,
.keep 3,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.weighted 3 ![4,4,5,0,0,2,0,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![4,3,3,5,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,4,4,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,3,4,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,5,4,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,1,6,0,0,0,0,0,0,0,0,0,0,0],
.middle,
.weighted 3 ![4,4,2,4,1,0,0,0,0,0,0,0,0,0,0],
.middle,
.lift ![0,7,3,4,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 5,
.keep 7]
set_option maxRecDepth 16384 in
private theorem checked : ∀ i,Valid (Exhaustive50.endpoint i) reasons[i.val]! := by decide +kernel

set_option maxRecDepth 32768 in
theorem classify {c : Full 50 85} (id : c.bits=LinearMap.id) (a : Assignment c) :
    ∃ i,counts a.pool=retained i := by
  let hyp := Boundary50.boundary
  have fees := ReaderCharges50.bound hyp a id
  have prices : ReaderCharges50.price=(![1,2,3,4,5,6,7,8,9,10,11,12,13,15,16] : Row) := by
    funext i; fin_cases i <;> decide +kernel
  rw [prices] at fees
  have many : 39≤CertifyProfiles50.loads (counts a.pool) := by unfold CertifyProfiles50.loads; omega
  obtain ⟨i,hi⟩ := Exhaustive50.sampled hyp a.pool many
  have h := checked i
  rw [←hi] at h
  cases r : reasons[i.val]! with
  | keep j =>
    rw [r] at h
    exact ⟨j,h⟩
  | small =>
    rw [r] at h
    exact (Nat.not_lt_of_ge (SmallCharges50.small_total hyp a id) h).elim
  | middle =>
    rw [r] at h
    exact (Nat.not_lt_of_ge (MiddleCharges50.bound hyp a id) h).elim
  | lift p =>
    rw [r] at h
    have ok : Fits p (counts a.pool) ∧ QuinticLift50.Bad p := h
    exact (QuinticLift50.exclude hyp a.pool p ok.1 ok.2).elim
  | weighted r' p =>
    rw [r] at h
    have ok : Fits p (counts a.pool) ∧ WeightedProfile50.Bad p r' := h
    exact (WeightedProfile50.exclude hyp a.pool p ok.1 r' ok.2).elim

#print axioms classify
end
end ProfileReduction50

import Rows51
import Profiles51
import Boundary51
import MiddleCharges51
import WeightedProfile51
import QuinticLift51
import ReaderCharges51

namespace ProfileReduction51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors

private inductive Reason where
  | keep (i : Fin 36)
  | small | middle
  | lift (p : Row)
  | weighted (r : ℕ) (p : Row)
deriving Inhabited
private def Valid (x : Row) : Reason→Prop
  | .keep i => x=retained i
  | .small => total x SmallCharges51.low_price+6<51
  | .middle => total x MiddleCharges51.price+9<51
  | .lift p => Fits p x ∧ QuinticLift51.Bad p
  | .weighted r p => Fits p x ∧ WeightedProfile51.Bad p r
private instance (x : Row) (r : Reason) : Decidable (Valid x r) := by cases r <;> unfold Valid <;> infer_instance
private def reasons : Array Reason := #[
.small,
.lift ![0,6,6,0,2,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,0,0,1,0,0,0,0,0,0,0,0,0],
.keep 5,
.weighted 5 ![0,6,8,0,0,1,0,0,0,0,0,0,0,0,0,0],
.keep 17,
.weighted 3 ![4,3,6,0,1,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,0,1,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,0,0,1,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,6,0,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,6,0,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![5,6,6,0,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,6,0,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,0,2,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,6,0,2,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 29,
.weighted 3 ![4,5,7,0,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,7,0,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,7,0,0,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,7,0,0,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,8,0,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,8,0,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 19,
.small,
.small,
.keep 24,
.keep 32,
.small,
.small,
.weighted 3 ![4,3,6,0,0,2,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,6,0,0,0,0,0,0,1,0,0,0,0,0,0],
.weighted 3 ![4,7,4,0,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,5,0,0,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,0,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,6,0,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,6,0,1,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,0,2,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,0,0,1,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,0,0,1,0,0,0,0,0,0,0,0,0],
.keep 9,
.weighted 4 ![3,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0],
.keep 25,
.weighted 4 ![3,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,0,1,1,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,0,0,1,0,0,0,0,0,0,0,0],
.weighted 4 ![0,8,7,0,1,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.small,
.keep 2,
.keep 33,
.weighted 4 ![4,5,9,0,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 4 ![4,5,9,0,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.weighted 4 ![3,4,10,0,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.weighted 4 ![3,4,10,0,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 4 ![3,4,10,0,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 6,
.small,
.small,
.small,
.weighted 4 ![0,10,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.weighted 3 ![4,3,5,0,3,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.middle,
.keep 0,
.lift ![0,6,5,2,1,0,0,0,0,0,0,0,0,0,0,0],
.keep 3,
.weighted 5 ![0,6,6,3,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,1,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 5 ![0,6,7,1,1,0,0,0,0,0,0,0,0,0,0,0],
.keep 4,
.keep 16,
.weighted 3 ![4,6,5,1,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,5,1,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,2,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![5,6,5,2,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,5,1,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,3,2,1,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,5,2,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,4,3,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,4,3,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,4,3,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,4,3,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,5,3,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,3,3,0,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,5,2,0,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,1,1,0,1,0,0,0,0,0,0,0,0,0],
.keep 22,
.weighted 3 ![4,3,6,3,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,6,2,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,6,2,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,6,1,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,6,2,0,1,0,0,0,0,0,0,0,0,0,0],
.keep 28,
.weighted 3 ![3,4,6,1,0,0,1,0,0,0,0,0,0,0,0,0],
.keep 13,
.keep 31,
.keep 26,
.keep 23,
.weighted 3 ![4,3,7,1,1,0,0,0,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![5,5,7,1,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,7,1,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,7,1,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,6,7,1,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 18,
.keep 30,
.keep 27,
.lift ![0,6,4,4,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0],
.keep 15,
.weighted 3 ![4,4,2,4,0,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,3,4,1,0,0,0,0,0,0,0,0,0,0,0],
.keep 34,
.weighted 3 ![4,3,4,2,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,5,1,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,2,3,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,6,1,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,2,0,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,6,1,0,0,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,1,0,0,0,0,1,0,0,0,0,0,0,0],
.lift ![0,7,3,3,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,3,2,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,2,4,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,4,1,0,1,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,2,0,1,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,4,4,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,5,2,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,5,2,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,5,2,1,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,1,0,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,1,2,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,6,1,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,1,0,1,0,0,0,0,0,0,0,0,0,0],
.keep 8,
.lift ![0,7,4,2,0,1,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,1,2,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,1,0,0,1,0,0,0,0,0,0,0,0,0],
.weighted 5 ![0,8,6,2,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,3,3,1,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,3,1,3,0,0,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.weighted 4 ![5,4,8,1,0,0,0,0,0,0,0,0,0,0,0,0],
.keep 35,
.keep 21,
.keep 1,
.keep 14,
.keep 7,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.keep 20,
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
.weighted 3 ![4,4,4,1,0,2,0,0,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![4,3,2,6,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,3,5,0,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,2,5,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,4,5,0,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,0,7,0,0,0,0,0,0,0,0,0,0,0,0],
.middle,
.weighted 3 ![4,4,1,5,1,0,0,0,0,0,0,0,0,0,0,0],
.middle,
.lift ![0,7,2,5,0,0,0,0,0,0,0,0,0,0,0,0],
.small,
.keep 10,
.keep 11,
.keep 12]
set_option maxRecDepth 16384 in
private theorem checked : ∀ i,Valid (Exhaustive51.endpoint i) reasons[i.val]! := by decide +kernel

set_option maxRecDepth 16384 in
theorem classify {c : Full 51 87} (id : c.bits=LinearMap.id) (a : Assignment c) :
    ∃ i,counts a.pool=retained i := by
  let hyp := Boundary51.boundary
  have fees := ReaderCharges51.bound hyp a id
  have prices : ReaderCharges51.price=(![1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17] : Row) := by
    funext i; fin_cases i <;> decide +kernel
  rw [prices] at fees
  have many : 40≤CertifyProfiles51.loads (counts a.pool) := by unfold CertifyProfiles51.loads; omega
  obtain ⟨i,hi⟩ := Exhaustive51.sampled hyp a.pool many
  have h := checked i
  rw [←hi] at h
  have eliminate (why : Reason) (valid : Valid (counts a.pool) why) : ∃ j,counts a.pool=retained j := by
    cases why with
    | keep j => exact ⟨j,valid⟩
    | small => exact (Nat.not_lt_of_ge (SmallCharges51.small_total hyp a id) valid).elim
    | middle => exact (Nat.not_lt_of_ge (MiddleCharges51.bound hyp a id) valid).elim
    | lift p => exact (QuinticLift51.exclude hyp a.pool p valid.1 valid.2).elim
    | weighted n p => exact (WeightedProfile51.exclude hyp a.pool p valid.1 n valid.2).elim
  exact eliminate _ h

#print axioms classify
end
end ProfileReduction51

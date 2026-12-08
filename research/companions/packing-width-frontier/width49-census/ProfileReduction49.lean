import Profiles49
import Boundary49
import MiddleCharges49
import WeightedProfile49
import QuinticLift49
import ExceptionalRows49

namespace ProfileReduction49
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders49 NonicFactors

abbrev Row := Profile 14
def smallRow : Fin 6→Row := ![![0,5,8,1,0,0,0,0,0,0,0,0,0,0],
![0,7,8,0,0,0,0,0,0,0,0,0,0,0],
![1,4,7,2,0,0,0,0,0,0,0,0,0,0],
![1,4,8,0,1,0,0,0,0,0,0,0,0,0],
![2,4,8,1,0,0,0,0,0,0,0,0,0,0],
![3,3,7,2,0,0,0,0,0,0,0,0,0,0]]

def ten27 : Row := ![0,10,0,1,0,0,0,0,0,0,0,0,1,0]
def large27 : Row := ![0,9,2,0,0,0,0,0,0,0,0,0,1,0]
def large29 : Row := ![0,10,1,0,0,0,0,0,0,0,0,0,0,1]

private inductive Reason where
  | keep (j : Fin 6)
  | ten27 | large27 | large29 | small | middle
  | lift (p : Row)
  | weighted (r : ℕ) (p : Row)
deriving Inhabited
private def Valid (x : Row) : Reason→Prop
  | .keep j => x=smallRow j
  | .ten27 => x=ten27
  | .large27 => x=large27
  | .large29 => x=large29
  | .small => total x SmallCharges49.low_price+6<49
  | .middle => total x MiddleCharges49.price+9<49
  | .lift p => Fits p x ∧ QuinticLift49.Bad p
  | .weighted r p => Fits p x ∧ WeightedProfile49.Bad p r
private instance (x : Row) (r : Reason) : Decidable (Valid x r) := by cases r <;> unfold Valid <;> infer_instance
private def reasons : Array Reason := #[
.weighted 3 ![4,4,5,0,1,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,5,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,1,0,0,0,0,0,0,0,0],
.lift ![0,7,6,0,0,1,0,0,0,0,0,0,0,0],
.small,
.weighted 3 ![3,7,7,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,7,7,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![5,6,7,0,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,1,0,0,0,0,0,0,0,0,0],
.lift ![0,6,7,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,7,0,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,7,0,0,1,0,0,0,0,0,0,0,0],
.small,
.small,
.weighted 4 ![0,8,8,0,0,0,0,0,0,0,0,0,0,0],
.keep 1,
.weighted 3 ![4,5,8,0,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,5,8,0,0,0,0,0,0,0,0,0,0,0],
.keep 3,
.small,
.small,
.small,
.weighted 3 ![4,4,6,0,0,0,0,1,0,0,0,0,0,0],
.weighted 3 ![4,3,6,0,2,0,0,0,0,0,0,0,0,0],
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.weighted 3 ![4,3,4,4,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,3,3,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,2,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,4,1,2,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,5,1,0,0,1,0,0,0,0,0,0,0],
.weighted 3 ![3,4,5,3,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,5,2,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,2,6,3,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,3,6,1,0,1,0,0,0,0,0,0,0,0],
.weighted 3 ![3,4,6,1,1,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,6,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,6,6,1,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,6,2,0,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,2,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,7,4,2,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,3,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,1,1,0,0,0,0,0,0,0,0,0],
.lift ![0,6,6,2,0,0,0,0,0,0,0,0,0,0],
.lift ![0,7,5,1,1,0,0,0,0,0,0,0,0,0],
.lift ![0,7,4,3,0,0,0,0,0,0,0,0,0,0],
.weighted 3 ![4,4,2,5,0,0,0,0,0,0,0,0,0,0],
.middle,
.keep 2,
.keep 5,
.small,
.small,
.small,
.keep 4,
.small,
.keep 0,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.small,
.large29,
.large27,
.ten27]

private theorem checked : ∀ i,Valid (Exhaustive49.endpoint i) reasons[i.val]! := by decide +kernel

theorem classify {c : Full 49 83} (hyp : Hyp 49 83) (id : c.bits=LinearMap.id) (a : Assignment c) :
    (∃ j,counts a.pool=smallRow j) ∨ counts a.pool=ten27 ∨ counts a.pool=large27 ∨ counts a.pool=large29 := by
  have fees := ReaderCharges49.bound hyp a id
  have prices : ReaderCharges49.price=(![1,2,3,4,5,6,7,8,9,10,11,12,14,15] : Row) := by
    funext i; fin_cases i <;> decide +kernel
  rw [prices] at fees
  have many : 38≤CertifyProfiles49.loads (counts a.pool) := by unfold CertifyProfiles49.loads; omega
  obtain ⟨i,hi⟩ := Exhaustive49.sampled hyp a.pool many
  have h := checked i
  rw [←hi] at h
  generalize r : reasons[i.val]! = reason at h
  cases reason with
  | keep j => exact Or.inl ⟨j,h⟩
  | ten27 => exact Or.inr (Or.inl (h))
  | large27 => exact Or.inr (Or.inr (Or.inl (h)))
  | large29 => exact Or.inr (Or.inr (Or.inr (h)))
  | small => exact (Nat.not_lt_of_ge (SmallCharges49.small_total hyp a id) (h)).elim
  | middle => exact (Nat.not_lt_of_ge (MiddleCharges49.bound hyp a id) (h)).elim
  | lift p =>
    have ok : Fits p (counts a.pool) ∧ QuinticLift49.Bad p := h
    exact (QuinticLift49.exclude hyp a.pool p ok.1 ok.2).elim
  | weighted t p =>
    have ok : Fits p (counts a.pool) ∧ WeightedProfile49.Bad p t := h
    exact (WeightedProfile49.exclude hyp a.pool p ok.1 t ok.2).elim

/-- The only non-small local alternatives are the two explicit five-place residues. -/
theorem remaining {c : Full 49 83} (hyp : Hyp 49 83) (id : c.bits=LinearMap.id) (a : Assignment c) :
    (∃ j,counts a.pool=smallRow j) ∨
    (∃ z : Divisor,Clear z ∧ wt z=27 ∧ FivePlaceShape.Shape z.p 2 ∧ NonicResidual.Residue 14 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ FivePlaceShape.Shape z.p 4 ∧ NonicResidual.Residue 15 z.p) := by
  rcases classify hyp id a with done|other
  · exact Or.inl done
  have lower : total (counts a.pool) (fun i : Fin 14 => i.val+1)+11<49 := by
    rcases other with h|h|h <;> rw [h] <;> decide +kernel
  rcases ExceptionalRows49.alternative hyp id a with bad|⟨b,hb,w,cl,sub,no2⟩|⟨b,hb,w,cl,sub,no2⟩
  · omega
  · have rs := FivePlaceShape.required cl (Or.inl w) (fun eq => by omega) (by omega : wt b.val+1=2*14) sub
    rw [w] at rs
    exact Or.inr (Or.inl ⟨b.val,cl,w,rs,sub⟩)
  · have pos := positive_count a hb (13 : Fin 14) w
    have ten : (classSet c a.pool 5).card=10 := by
      rcases other with h|h|h
      · exact congrFun h (1 : Fin 14)
      · rw [h] at pos
        exact (by decide +kernel : ¬(0<large27 13)) pos |>.elim
      · exact congrFun h (1 : Fin 14)
    have rs := FivePlaceShape.required cl (Or.inr w) (fun _ => no2 ten) (by omega : wt b.val+1=2*15) sub
    rw [w] at rs
    exact Or.inr (Or.inr ⟨b.val,cl,w,rs,sub⟩)

#print axioms remaining
end
end ProfileReduction49

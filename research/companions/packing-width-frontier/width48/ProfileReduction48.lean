import Profiles48
import ReaderCharges48
import SmallCharges48
import WeightedProfile48
import QuinticLift48
import Width48FirstProfile
import Width48CubicNonicProfile

namespace ProfileReduction48
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles AssignedReaders48

def ten : Profile 13 := ![0,10,1,0,0,0,0,0,0,0,0,0,1]
def cubic : Profile 13 := ![1,4,8,1,0,0,0,0,0,0,0,0,0]
def five : Profile 13 := ![0,5,9,0,0,0,0,0,0,0,0,0,0]

private def q1 : Profile 13 := ![0,6,7,1,0,0,0,0,0,0,0,0,0]
private def q2 : Profile 13 := ![0,7,5,2,0,0,0,0,0,0,0,0,0]
private def q3 : Profile 13 := ![0,7,6,0,1,0,0,0,0,0,0,0,0]

private theorem classify : ∀ j, let x := Exhaustive48.endpoint j
    x=ten ∨ x=cubic ∨ x=five ∨ total x SmallCharges48.low_price+6<48 ∨
    WeightedProfile48.Bad x 3 ∨ WeightedProfile48.Bad x 4 ∨
    Fits q1 x ∨ Fits q2 x ∨ Fits q3 x := by decide +kernel

theorem remaining {c : Full 48 81} (hyp : Hyp 48 81) (id : c.bits=LinearMap.id) (a : Assignment c) :
    counts a.pool=ten := by
  have fees := ReaderCharges48.bound hyp a id
  have prices : ReaderCharges48.price=(![1,2,3,4,5,6,7,8,9,10,11,12,14] : Profile 13) := by
    funext i; fin_cases i <;> decide +kernel
  rw [prices] at fees
  have many : 37≤CertifyProfiles48.loads (counts a.pool) := by unfold CertifyProfiles48.loads; omega
  obtain ⟨j,row⟩ := Exhaustive48.sampled hyp a.pool many
  have cases := classify j
  dsimp only at cases
  rw [←row] at cases
  rcases cases with h|h|h|h|h|h|h|h|h
  · exact h
  · exfalso
    apply Width48CubicNonicProfile.exclude hyp id a.pool a.readers a.covers a.uses
    · intro b hb
      obtain w|⟨i,w⟩ := weights hyp b
      · exact Or.inl w
      · have pos := positive_count a hb i w
        rw [h] at pos
        have allowed : ∀ t : Fin 13, 0<cubic t → weight t=3 ∨ weight t=5 ∨ weight t=7 ∨ weight t=9 := by decide +kernel
        rw [w]
        exact Or.inr (allowed i pos)
    · exact congrFun h (0:Fin 13)
    · exact congrFun h (1:Fin 13)
    · exact congrFun h (2:Fin 13)
    · exact congrFun h (3:Fin 13)
  · exfalso
    apply Width48FirstProfile.exclude hyp id a.pool a.readers a.covers a.uses
    · intro b hb
      obtain w|⟨i,w⟩ := weights hyp b
      · exact Or.inl w
      · have pos := positive_count a hb i w
        rw [h] at pos
        have allowed : ∀ t : Fin 13, 0<five t → weight t=5 ∨ weight t=7 := by decide +kernel
        rw [w]
        exact Or.inr (allowed i pos)
    · exact congrFun h (1:Fin 13)
    · exact congrFun h (2:Fin 13)
  · exact (Nat.not_lt_of_ge (SmallCharges48.small_total hyp a id) h).elim
  · exact (WeightedProfile48.exclude hyp a.pool _ (fun _ => le_rfl) 3 h).elim
  · exact (WeightedProfile48.exclude hyp a.pool _ (fun _ => le_rfl) 4 h).elim
  · exact (QuinticLift48.exclude hyp a.pool q1 h (by decide +kernel)).elim
  · exact (QuinticLift48.exclude hyp a.pool q2 h (by decide +kernel)).elim
  · exact (QuinticLift48.exclude hyp a.pool q3 h (by decide +kernel)).elim

#print axioms remaining
end
end ProfileReduction48

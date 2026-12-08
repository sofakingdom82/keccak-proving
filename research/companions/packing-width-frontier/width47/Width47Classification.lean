import SmallCharges47
import ReaderCharges47
import WeightedProfile47
import QuinticLift47
import Data47

namespace Width47Classification
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders47

def ten : Profile 12 := ![0,10,1,0,0,0,0,0,0,0,0,1]
def Low (p : Profile 12) := ∀ i,0<p i → weight i=3 ∨ weight i=5 ∨ weight i=7 ∨ weight i=9 ∨ weight i=11 ∨ weight i=13
instance (p : Profile 12) : Decidable (Low p) := by unfold Low; infer_instance

theorem classify : ∀ j,
      QuinticLift47.Bad (Exhaustive47.endpoint j) ∨ Exhaustive47.endpoint j=ten ∨
      WeightedProfile47.Bad (Exhaustive47.endpoint j) 3 ∨ WeightedProfile47.Bad (Exhaustive47.endpoint j) 4 ∨
      (Low (Exhaustive47.endpoint j) ∧ total (Exhaustive47.endpoint j) SmallCharges47.low_price+6<47) := by decide +kernel

end
end Width47Classification

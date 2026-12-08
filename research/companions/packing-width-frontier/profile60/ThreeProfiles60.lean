import FourProfiles60
import TwoQuinticProfile60

namespace ThreeProfiles60
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32
open Packing37 BoundaryBlocks BoundaryReaders CountProfiles

/-- Counts of tight divisors of weights 3,5,7,9,11,13,15. -/
def endpoint (i : Fin 3) : Profile 7 := FourProfiles60.endpoint i.succ

theorem necessary {c : Full 60 104} (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c) :
    ∃ i : Fin 3,(counts A.pool : Profile 7)=endpoint i := by
  obtain ⟨i,h⟩ := FourProfiles60.necessary id A
  cases i using Fin.cases with
  | zero =>
    exact (TwoQuinticProfile60.exclude Profile60.geometry A.pool (by rw [h]; intro j; exact le_rfl)).elim
  | succ i => exact ⟨i,h⟩

/-- Every unrestricted shared additive packing at 60 channels and width 105
has a normalized assignment with one of three explicit degree profiles. -/
theorem reduction (h : PolyRMFE 60 105) :
    ∃ (c : Full 60 104) (A : DiagonalCharges.Assignment c) (i : Fin 3),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile 7)=endpoint i := by
  obtain ⟨c,A,_,id,_⟩ := Original60Reduction.reduction h
  obtain ⟨i,row⟩ := necessary id A
  exact ⟨c,A,i,id,row⟩

#print axioms ThreeProfiles60.reduction
end
end ThreeProfiles60

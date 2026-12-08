import FifteenProfiles61
import OcticProfile61

namespace FourteenProfiles61
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32
open Packing37 BoundaryBlocks BoundaryReaders CountProfiles

/-- Counts of tight divisors of weights 3,5,7,9,11,13,15,17. -/
def endpoint (i : Fin 14) : Profile 8 := FifteenProfiles61.endpoint i.succ

theorem necessary {c : Full 61 106} (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c) :
    ∃ i : Fin 14,(counts A.pool : Profile 8)=endpoint i := by
  obtain ⟨i,h⟩ := FifteenProfiles61.necessary id A
  cases i using Fin.cases with
  | zero =>
    exact (OcticProfile61.absent Profile61.geometry A.pool (by rw [h]; decide)).elim
  | succ i => exact ⟨i,h⟩

/-- Every unrestricted shared additive packing at 61 channels and width 107
has a normalized assignment with one of fourteen explicit degree profiles. -/
theorem reduction (h : PolyRMFE 61 107) :
    ∃ (c : Full 61 106) (A : DiagonalCharges.Assignment c) (i : Fin 14),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile 8)=endpoint i := by
  obtain ⟨c,A,_,id,_⟩ := Original61Reduction.reduction h
  obtain ⟨i,row⟩ := necessary id A
  exact ⟨c,A,i,id,row⟩

#print axioms FourteenProfiles61.reduction
end
end FourteenProfiles61

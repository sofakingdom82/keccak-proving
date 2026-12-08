import Original60Reduction
import MixedShiftProfile
import SaturatedSlots

namespace FourProfiles60
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32
open Packing37 BoundaryBlocks BoundaryReaders CountProfiles ExactBlocks

/-- The remaining four profiles list counts in degrees 3,5,7,9,11,13,15. -/
def endpoint (i : Fin 4) : Profile 7 := Profile60.endpoint i.succ

/-- At the middle profile with three quintics and five septics, every
divisor in the assignment can contain at most one of the eleven sites. -/
theorem unique_site {c : Full 60 104} (id : c.bits=LinearMap.id) (a : DiagonalCharges.Assignment c)
    (row : (counts a.pool : Profile 7)=endpoint 1) (b : BoundaryBlocks.Block c)
    (u v : Slot) (hu : factor (place u) b.val) (hv : factor (place v) b.val) : u=v := by
  apply SaturatedSlots.unique_at Profile60.geometry id a _ b u v hu hv
  rw [row]
  decide

/-- Every normalized 60-channel reader assignment at width 105 has one of
four exact profiles. A separate rank obstruction removes the fifth
profile returned by the arithmetic certificate. -/
theorem necessary {c : Full 60 104} (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c) :
    ∃ i : Fin 4,(counts A.pool : Profile 7)=endpoint i := by
  obtain ⟨i,h⟩ := Profile60.necessary id A
  cases i using Fin.cases with
  | zero =>
    exact (MixedShiftProfile.exclude Profile60.geometry A.pool (by rw [h]; intro j; exact le_rfl)).elim
  | succ i => exact ⟨i,h⟩

/-- Original-model statement with no structural restrictions on the encoder. -/
theorem reduction (h : PolyRMFE 60 105) :
    ∃ (c : Full 60 104) (A : DiagonalCharges.Assignment c) (i : Fin 4),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile 7)=endpoint i := by
  obtain ⟨c,A,_,id,_⟩ := Original60Reduction.reduction h
  obtain ⟨i,row⟩ := necessary id A
  exact ⟨c,A,i,id,row⟩

#print axioms FourProfiles60.reduction
#print axioms FourProfiles60.unique_site
end
end FourProfiles60

import Original61Reduction
import Profile61Cuts

namespace Filtered61
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32
open Packing37 BoundaryBlocks BoundaryReaders CountProfiles

def retained : Fin 20→Fin 26 := ![1,3,5,6,8,9,11,12,13,14,15,17,18,19,20,21,22,23,24,25]
def endpoint (i : Fin 20) : Profile61.Row := Profile61.endpoint (retained i)

theorem necessary {c : Full 61 106} (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c) :
    ∃ i,(counts A.pool : Profile61.Row)=endpoint i := by
  obtain ⟨i,row⟩ := Profile61.necessary id A
  fin_cases i
  · exact (Profile61Cuts.no0 Profile61.geometry A row).elim
  · exact ⟨0,row⟩
  · exact (Profile61Cuts.no2 Profile61.geometry A row).elim
  · exact ⟨1,row⟩
  · exact (Profile61Cuts.no4 Profile61.geometry A row).elim
  · exact ⟨2,row⟩
  · exact ⟨3,row⟩
  · exact (Profile61Cuts.no7 Profile61.geometry id A row).elim
  · exact ⟨4,row⟩
  · exact ⟨5,row⟩
  · exact (Profile61Cuts.no10 Profile61.geometry id A row).elim
  · exact ⟨6,row⟩
  · exact ⟨7,row⟩
  · exact ⟨8,row⟩
  · exact ⟨9,row⟩
  · exact ⟨10,row⟩
  · exact (Profile61Cuts.no16 Profile61.geometry id A row).elim
  · exact ⟨11,row⟩
  · exact ⟨12,row⟩
  · exact ⟨13,row⟩
  · exact ⟨14,row⟩
  · exact ⟨15,row⟩
  · exact ⟨16,row⟩
  · exact ⟨17,row⟩
  · exact ⟨18,row⟩
  · exact ⟨19,row⟩

/-- Every unrestricted shared additive packing at 61 channels and width 107
has a normalized assignment with one of twenty explicit degree profiles. -/
theorem reduction (h : PolyRMFE 61 107) :
    ∃ (c : Full 61 106) (A : DiagonalCharges.Assignment c) (i : Fin 20),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile 8)=endpoint i := by
  obtain ⟨c,A,_,id,_⟩ := Original61Reduction.reduction h
  obtain ⟨i,row⟩ := necessary id A
  exact ⟨c,A,i,id,row⟩

#print axioms Filtered61.reduction
end
end Filtered61

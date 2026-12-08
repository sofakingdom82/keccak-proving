import Profile61Necessary

namespace Original61Reduction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

open Packing37 BoundaryBlocks BoundaryReaders CountProfiles

/-- Any shared additive packing of 61 channels in 107 coefficients admits a
normalized code and a reader assignment whose nontrivial tight divisors have
one of the 26 stated degree profiles. -/
theorem reduction (h : PolyRMFE 61 107) :
    ∃ (c : Full 61 106) (A : DiagonalCharges.Assignment c) (i : Fin 26),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile61.Row)=Profile61.endpoint i := by
  have pack := ((bundled_iff 61 107).symm.trans (TrackWidth32.model 61 107)).mp h
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment Profile61.geometry id
  obtain ⟨i,eq⟩ := Profile61.necessary id A
  exact ⟨c,A,i,id,eq⟩

#print axioms Original61Reduction.reduction
end
end Original61Reduction

import Profile60Necessary

namespace Original60Reduction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

open Packing37 BoundaryBlocks BoundaryReaders CountProfiles

/-- Any shared additive packing of 60 channels in 105 coefficients admits a
normalized code and a reader assignment whose nontrivial tight divisors have
one of the five stated degree profiles. -/
theorem reduction (h : PolyRMFE 60 105) :
    ∃ (c : Full 60 104) (A : DiagonalCharges.Assignment c) (i : Fin 5),
      c.bits=LinearMap.id ∧ (counts A.pool : Profile60.Row)=Profile60.endpoint i := by
  have pack := ((bundled_iff 60 105).symm.trans (TrackWidth32.model 60 105)).mp h
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment Profile60.geometry id
  obtain ⟨i,eq⟩ := Profile60.necessary id A
  exact ⟨c,A,i,id,eq⟩

#print axioms Original60Reduction.reduction
end
end Original60Reduction

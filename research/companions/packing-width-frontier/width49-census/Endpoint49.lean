import ProfileReduction49

namespace Endpoint49
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders CountProfiles AssignedReaders49 NonicFactors

/-- In the original ETHPQ model, any 49-channel width-84 packing either
gives one of six small block profiles or a critical residue on one of
two specified five-place moduli. -/
theorem eight (packing : OriginalTrack.Packing32.PolyRMFE 49 84) :
    (∃ (c : Full 49 83) (a : Assignment c), c.bits=LinearMap.id ∧ ∃ i,counts a.pool=ProfileReduction49.smallRow i) ∨
    (∃ z : Divisor,Clear z ∧ wt z=27 ∧ FivePlaceShape.Shape z.p 2 ∧ NonicResidual.Residue 14 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ FivePlaceShape.Shape z.p 4 ∧ NonicResidual.Residue 15 z.p) := by
  have p := (((OriginalTrack.Packing32.bundled_iff 49 84).symm.trans (TrackWidth32.model 49 84)).mp packing)
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=49) (n:=83) p
  obtain ⟨a⟩ := exists_assignment Boundary49.boundary id
  rcases ProfileReduction49.remaining Boundary49.boundary id a with small|places
  · exact Or.inl ⟨c,a,id,small⟩
  · exact Or.inr places

#print axioms eight
end
end Endpoint49

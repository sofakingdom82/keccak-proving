import OriginalWidth47
import Boundary48
import TenQuinticResidue

namespace Degree27Reduction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders48 NonicFactors

/-- A polynomial product carrying 48 channels at width 82 would yield a
14-channel residue packing at a single clean degree-27 block without a quadratic divisor. -/
theorem required (pack : Pack 48 82) : ∃ z : Divisor,
    wt z=27 ∧ Clear z ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 14 z.p := by
  classical
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=48) (n:=81) pack
  let hyp := Boundary48.boundary
  obtain ⟨a⟩ := exists_assignment hyp id
  exact TenQuinticResidue.required hyp id a

theorem at64 (pack : OriginalTrack.Packing32.PolyRMFE 64 110) : ∃ z : Divisor,
    wt z=27 ∧ Clear z ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 14 z.p := by
  have p := OriginalWidth47.remaining pack
  exact required (((OriginalTrack.Packing32.bundled_iff 48 82).symm.trans (TrackWidth32.model 48 82)).mp p)

#print axioms required
#print axioms at64
end
end Degree27Reduction

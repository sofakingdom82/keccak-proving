import Frontier64

namespace Width113
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

/-- Sixty-four channels require at least 113 coefficients in the original
polynomial model. The known construction uses 115. -/
theorem bounds64 : (∀ d,PolyRMFE 64 d → 113≤d) ∧ PolyRMFE 64 115 := by
  constructor
  · intro d h
    have pack := ((bundled_iff 64 d).symm.trans (TrackWidth32.model 64 d)).mp h
    by_contra! small
    exact Grid64.absent (IndependentFrontier.widen pack (by omega))
  · exact ((bundled_iff 64 115).symm.trans (TrackWidth32.model 64 115)).mpr ExactPackingWidth.bounds64.2

theorem lower57 (d : ℕ) (h : PolyRMFE 57 d) : 100≤d :=
  Grid57.lower57 _ (((bundled_iff 57 d).symm.trans (TrackWidth32.model 57 d)).mp h)

theorem lower58 (d : ℕ) (h : PolyRMFE 58 d) : 102≤d :=
  Grid58.lower58 _ (((bundled_iff 58 d).symm.trans (TrackWidth32.model 58 d)).mp h)

#print axioms bounds64
#print axioms lower57
#print axioms lower58
end
end Width113

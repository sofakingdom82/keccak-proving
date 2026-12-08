import Frontier60

namespace Original60
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

/-- Every unrestricted 60-channel binary polynomial packing uses at least
106 input coefficients. -/
theorem lower60 (d : ℕ) (h : PolyRMFE 60 d) : 106≤d :=
  Grid60.lower60 _ (((bundled_iff 60 d).symm.trans (TrackWidth32.model 60 d)).mp h)

#print axioms lower60
end
end Original60

import Frontier59

namespace Original59
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

/-- Every unrestricted 59-channel binary polynomial packing uses at least
104 input coefficients. -/
theorem lower59 (d : ℕ) (h : PolyRMFE 59 d) : 104≤d :=
  Grid59.lower59 _ (((bundled_iff 59 d).symm.trans (TrackWidth32.model 59 d)).mp h)

#print axioms lower59
end
end Original59

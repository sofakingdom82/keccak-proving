import ConditionalWidth47

namespace OriginalWidth47
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

theorem exact47 (d : ℕ) : PolyRMFE 47 d ↔ 81 ≤ d :=
  ((bundled_iff 47 d).symm.trans (TrackWidth32.model 47 d)).trans (ConditionalWidth47.optimal d)

theorem remaining (h : PolyRMFE 64 110) : PolyRMFE 48 82 := by
  have p := ((bundled_iff 64 110).symm.trans (TrackWidth32.model 64 110)).mp h
  have child := (Width110Reduction.remaining p).resolve_left ConditionalWidth47.absent
  exact ((bundled_iff 48 82).symm.trans (TrackWidth32.model 48 82)).mpr child

#print axioms exact47
#print axioms remaining
end OriginalWidth47

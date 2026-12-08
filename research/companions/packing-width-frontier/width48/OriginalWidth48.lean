import CleanDegree27
import Degree27Reduction

namespace OriginalWidth48
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

theorem absent : ¬Pack 48 82 := by
  intro pack
  obtain ⟨z,w,clear,no2,residue⟩ := Degree27Reduction.required pack
  exact CleanDegree27.exclude clear w no2 residue

theorem lower64 (d : ℕ) (pack : PolyRMFE 64 d) : 111≤d := by
  have prior := OriginalWidth46.rate 64 d (by decide) pack
  by_contra! low
  have eq : d=110 := by omega
  subst d
  obtain ⟨z,w,clear,no2,residue⟩ := Degree27Reduction.at64 pack
  exact CleanDegree27.exclude clear w no2 residue

theorem exact48 (d : ℕ) : PolyRMFE 48 d ↔ 83≤d := by
  rw [(bundled_iff 48 d).symm.trans (TrackWidth32.model 48 d)]
  constructor
  · intro pack
    by_contra! low
    exact absent (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 48 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 48 83 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room

#print axioms exact48
#print axioms lower64
end
end OriginalWidth48

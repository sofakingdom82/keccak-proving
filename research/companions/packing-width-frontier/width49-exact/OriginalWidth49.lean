import FivePlaceResidue
import PlaneCensus49
import Width111Reduction

namespace OriginalWidth49
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

theorem absent : ¬PolyRMFE 49 84 := by
  intro h
  rcases PlaneCensus49.five_places h with ⟨z,_,_,shape,p⟩|⟨z,_,_,shape,p⟩
  · exact FivePlaceResidue.exclude (a:=1) (Or.inl rfl) shape rfl p
  · exact FivePlaceResidue.exclude (a:=2) (Or.inr rfl) shape rfl p

theorem absent_pack : ¬Pack 49 84 :=
  fun h => absent (((bundled_iff 49 84).symm.trans (TrackWidth32.model 49 84)).mpr h)

theorem exact49 (d : ℕ) : PolyRMFE 49 d ↔ 85≤d := by
  rw [(bundled_iff 49 d).symm.trans (TrackWidth32.model 49 d)]
  constructor
  · intro pack
    by_contra! small
    exact absent_pack (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 49 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 49 85 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room

theorem uniform (k d : ℕ) (lo : 49≤k) (packing : Pack k d) : 7*k≤4*d+6 := by
  have step := FrontierStep.advance 49 (by decide) (fun j w hj hp => by have := FrontierStep.uniform48 j w (by omega) hp; omega)
    Boundary49.boundary.earlier absent_pack d k lo packing
  omega

theorem remaining (packing : PolyRMFE 64 111) : PolyRMFE 50 86 ∨ PolyRMFE 51 88 ∨ PolyRMFE 52 90 :=
  (Width111Reduction.remaining packing).resolve_left absent

#print axioms exact49
#print axioms uniform
#print axioms remaining
end
end OriginalWidth49

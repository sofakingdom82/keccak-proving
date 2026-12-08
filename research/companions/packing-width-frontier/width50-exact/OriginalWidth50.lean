import FiveResidues50

namespace OriginalWidth50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

theorem absent : ¬PolyRMFE 50 86 := by
  intro h
  rcases RemainingFields50.remaining h with ⟨z,shape,p⟩|⟨z,shape,p⟩
  · exact FiveResidues50.exclude (Or.inl rfl) shape rfl p
  · exact FiveResidues50.exclude (Or.inr rfl) shape rfl p

theorem absent_pack : ¬Pack 50 86 :=
  fun h => absent (((bundled_iff 50 86).symm.trans (TrackWidth32.model 50 86)).mpr h)

theorem exact50 (d : ℕ) : PolyRMFE 50 d ↔ 87≤d := by
  rw [(bundled_iff 50 d).symm.trans (TrackWidth32.model 50 d)]
  constructor
  · intro pack
    by_contra! small
    exact absent_pack (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 50 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 50 87 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room

theorem uniform (k d : ℕ) (lo : 50≤k) (packing : Pack k d) : 7*k≤4*d+5 := by
  have step := FrontierStep.advance 50 (by decide) (fun j w hj hp => by have := OriginalWidth49.uniform j w (by omega) hp; omega)
    Boundary50.boundary.earlier absent_pack d k lo packing
  omega

theorem remaining (packing : PolyRMFE 64 111) : PolyRMFE 51 88 ∨ PolyRMFE 52 90 :=
  (OriginalWidth49.remaining packing).resolve_left absent

#print axioms exact50
#print axioms uniform
#print axioms remaining
end
end OriginalWidth50

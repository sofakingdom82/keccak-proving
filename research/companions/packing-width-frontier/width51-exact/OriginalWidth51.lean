import TwoResidues51
import StrongModel51
import SexticEnd51

namespace OriginalWidth51
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32 Packing37

theorem absent : ¬PolyRMFE 51 88 := by
  intro h
  obtain ⟨u,t,a,b,c,pack,iu,it,ia,ib,ic,ut,ab,ac,bc,da,db,dc,degrees⟩ := TwoResidues51.necessary h
  let : Fact (Irreducible u) := ⟨iu⟩
  let : Fact (Irreducible t) := ⟨it⟩
  let : FiniteDimensional Apolar.F (AdjoinRoot u) := (monic₂ iu.ne_zero).finite_adjoinRoot
  let : FiniteDimensional Apolar.F (AdjoinRoot t) := (monic₂ it.ne_zero).finite_adjoinRoot
  have du : finrank Apolar.F (AdjoinRoot u)=u.natDegree := finrank_quotient_span_eq_natDegree
  have dt : finrank Apolar.F (AdjoinRoot t)=t.natDegree := finrank_quotient_span_eq_natDegree
  rcases degrees with ⟨hu,ht⟩|⟨hu,ht⟩
  · obtain ⟨m⟩ := StrongModel51.necessary (a:=2) (b:=4) iu it ia ib ic ut ab ac bc hu ht
      (by decide) (by decide) ⟨Or.inl da,Or.inl db,Or.inl dc⟩ (by omega) pack
    exact RegularGroups51.quartic m (du.trans hu) (dt.trans ht)
  · obtain ⟨m⟩ := StrongModel51.necessary (a:=3) (b:=3) iu it ia ib ic ut ab ac bc hu ht
      (by decide) (by decide) ⟨Or.inl da,Or.inl db,Or.inl dc⟩ (by omega) pack
    exact SexticEnd51.exclude m (du.trans hu) (dt.trans ht)

theorem absent_pack : ¬Pack 51 88 :=
  fun h => absent (((bundled_iff 51 88).symm.trans (TrackWidth32.model 51 88)).mpr h)

theorem exact51 (d : ℕ) : PolyRMFE 51 d ↔ 89≤d := by
  rw [(bundled_iff 51 d).symm.trans (TrackWidth32.model 51 d)]
  constructor
  · intro pack
    by_contra! small
    exact absent_pack (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 51 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 51 89 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room

theorem uniform (k d : ℕ) (lo : 51≤k) (packing : Pack k d) : 7*k≤4*d+4 := by
  have step := FrontierStep.advance 51 (by decide) (fun j w hj hp => by have := OriginalWidth50.uniform j w (by omega) hp; omega)
    Boundary51.boundary.earlier absent_pack d k lo packing
  omega

theorem remaining (packing : PolyRMFE 64 111) : PolyRMFE 52 90 :=
  (OriginalWidth50.remaining packing).resolve_left absent

#print axioms exact51
#print axioms uniform
#print axioms remaining
end
end OriginalWidth51

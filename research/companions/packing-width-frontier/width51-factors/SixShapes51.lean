import LargeShapes51
import FiveFieldModel51
import SmallResidues51
import SexticCapacity50

namespace SixShapes51
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- The degree outside the three septic fields is supplied by one of six signatures. -/
def EvenPart (w : ℕ) (v : P) : Prop :=
  (w=33 ∧ Irreducible v ∧ v.natDegree=12) ∨
  (∃ u t : P,v=u*t ∧ Irreducible u ∧ Irreducible t ∧ u≠t ∧
    ((w=31 ∧ u.natDegree=2 ∧ t.natDegree=8) ∨
     (w=33 ∧ u.natDegree=4 ∧ t.natDegree=8) ∨
     (w=33 ∧ u.natDegree=6 ∧ t.natDegree=6))) ∨ LargeShapes51.Triple v w

theorem local_shape {z : Divisor} {k : ℕ} (cl : Clear z) (width : wt z=31 ∨ wt z=33)
    (with2 : wt z=31 → ∃ q : P,q∣z.p ∧ q.natDegree=2)
    (no2 : wt z=33 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧ a≠b ∧ a≠c ∧ b≠c ∧ EvenPart (wt z) v := by
  obtain ⟨v,a,b,c,eq,ia,ib,ic,ba,oa,bb,ob,bc,oc,ab,ac,bcn,shape⟩ :=
    LargeShapes51.classify cl width with2 no2 critical pack
  clear with2 no2
  have vn : v≠0 := left_ne_zero_of_mul (eq ▸ z.nz)
  have deg := (NonicFactors.clean cl).1
  have ds := congrArg natDegree eq
  rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
    natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
  refine ⟨v,a,b,c,eq,ia,ib,ic,?_⟩
  rcases shape with single|⟨u,t,ev,iu,it,ut,first,second,le⟩|triple
  · obtain ⟨w,iv,dv⟩ := single
    exact ⟨by omega,by omega,by omega,ab,ac,bcn,Or.inl ⟨w,iv,dv⟩⟩
  · have dv := congrArg natDegree ev
    rw [natDegree_mul iu.ne_zero it.ne_zero] at dv
    by_cases wide : t.natDegree=8 ∨ u.natDegree=6
    · exact ⟨by omega,by omega,by omega,ab,ac,bcn,Or.inr (Or.inl ⟨u,t,ev,iu,it,ut,by omega⟩)⟩
    exfalso
    let x := u.natDegree/2
    let y := t.natDegree/2
    have small : x=1 ∨ x=2 := by dsimp [x]; omega
    have opt : y=2 ∨ y=3 := by dsimp [y]; omega
    have ux : u.natDegree=2*x := by dsimp [x]; omega
    have ty : t.natDegree=2*y := by dsimp [y]; omega
    let : Fact (Irreducible u) := ⟨iu⟩
    let : Fact (Irreducible t) := ⟨it⟩
    let : FiniteDimensional F (AdjoinRoot u) := (monic₂ iu.ne_zero).finite_adjoinRoot
    let : FiniteDimensional F (AdjoinRoot t) := (monic₂ it.ne_zero).finite_adjoinRoot
    have du : finrank F (AdjoinRoot u)=u.natDegree := finrank_quotient_span_eq_natDegree
    have dt : finrank F (AdjoinRoot t)=t.natDegree := finrank_quotient_span_eq_natDegree
    obtain ⟨model⟩ := FiveFieldModel51.necessary iu it ia ib ic ut ab ac bcn ux ty
      (by omega) (by omega) (by omega) (by omega) (ev ▸ eq ▸ pack)
    rcases opt with h|h
    · rw [h] at model
      exact FiveEvidence50.quartic small (dt.trans (by omega)) model
    · rw [h] at model
      exact SexticCapacity50.exclude small (du.trans ux) (dt.trans (by omega)) model
  · obtain ⟨u,r,t,ev,iu,ir,it,ur,ut,rt,degree,dr,dt⟩ := triple
    have dv := congrArg natDegree ev
    rw [natDegree_mul iu.ne_zero (mul_ne_zero ir.ne_zero it.ne_zero),natDegree_mul ir.ne_zero it.ne_zero] at dv
    exact ⟨by omega,by omega,by omega,ab,ac,bcn,
      Or.inr (Or.inr ⟨u,r,t,ev,iu,ir,it,ur,ut,rt,degree,dr,dt⟩)⟩

/-- This conclusion uses the original polynomial model with a shared encoder. -/
theorem necessary (p : OriginalTrack.Packing32.PolyRMFE 51 88) :
    ∃ (z : Divisor) (k : ℕ) (v a b c : P), Clear z ∧ (wt z=31 ∨ wt z=33) ∧ wt z+1=2*k ∧
      NonicResidual.Residue k z.p ∧ z.p=v*(a*b*c) ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧
      a≠b ∧ a≠c ∧ b≠c ∧ EvenPart (wt z) v := by
  rcases SmallResidues51.large_residue p with ⟨z,cl,w,q,pk⟩|⟨z,cl,w,no,pk⟩
  · obtain ⟨v,a,b,c,h⟩ := local_shape cl (Or.inl w) (fun _ => q) (fun h => by omega) (by omega) pk
    exact ⟨z,16,v,a,b,c,cl,Or.inl w,by omega,pk,h⟩
  · obtain ⟨v,a,b,c,h⟩ := local_shape cl (Or.inr w) (fun h => by omega) (fun _ => no) (by omega) pk
    exact ⟨z,17,v,a,b,c,cl,Or.inr w,by omega,pk,h⟩

#print axioms necessary
end
end SixShapes51

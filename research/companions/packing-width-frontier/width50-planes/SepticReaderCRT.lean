import MarkedSeptic50
import QuadraticPlane50

namespace SepticReaderCRT
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial ExactBlocks
open NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BlockCapacity ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop

theorem quadratic_prime : Irreducible Q.p := by
  by_contra red
  have deg := LargeFactorShapes.quadratic_degree
  obtain ⟨a,b,eq,_,_,_,_,apos,order,total⟩ := LargeFactorShapes.ordered Q.nz (by omega) red
  obtain ⟨x,hx⟩ := represent (p:=a) (s:=1) (memD.mpr (by omega))
  obtain ⟨y,hy⟩ := represent (p:=b) (s:=1) (memD.mpr (by omega))
  have nonsplit : ∀ (x y : Fin 4),∃ t : Fin 3,
      digit quadratic t≠digit (prod (bits 2 x) (bits 2 y)) t := by decide +kernel
  obtain ⟨t,ne⟩ := nonsplit x y
  apply ne
  rw [←coeff_val,←coeff_val,val_prod,hx,hy,←eq]
  rfl

theorem crt_mk (q h : P) (cop : IsCoprime q h) (x : P) :
    QuadraticSeptic.crt q h cop (AdjoinRoot.mk (q*h) x)=(AdjoinRoot.mk q x,AdjoinRoot.mk h x) := by rfl

/-- The quadratic–quintic obstruction applies directly to polynomial encoders
when their projected checks are parametrized by a plane covering the quadratic residue. -/
theorem obstruct {T : Type} (q h : P) (iq : Irreducible q) (ih : Irreducible h) (dq : q.natDegree=2)
    (dh : h.natDegree=5) (cop : IsCoprime q h) (E : V 4→ₗ[F] P) (D : P→ₗ[F] V 4)
    (law : ∀ x y,D ((E x*E y)%ₘ(q*h))=x*y) (f : AdjoinRoot (q*h)→ₗ[F] F)
    (live : ∃ p : P,h∣p ∧ f (AdjoinRoot.mk (q*h) p)≠0) (params : T→P)
    (onto : Function.Surjective (fun t => AdjoinRoot.mk q (params t)))
    (kills : ∀ t x,f (AdjoinRoot.mk (q*h) (params t*E x))=0) : False := by
  letI : Fact (Irreducible q) := ⟨iq⟩
  letI : Fact (Irreducible h) := ⟨ih⟩
  letI : FiniteDimensional F (AdjoinRoot q) := (monic₂ iq.ne_zero).finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot h) := (monic₂ ih.ne_zero).finite_adjoinRoot
  let t := QuadraticSeptic.crt q h cop
  let forward := t.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let back := t.symm.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let enc := forward.comp ((AdjoinRoot.mkₐ (q*h)).toLinearMap.comp E)
  let dec := D.comp ((AdjoinRoot.modByMonicHom ((monic₂ iq.ne_zero).mul (monic₂ ih.ne_zero))).comp back)
  let check := f.comp back
  let ts (s : T) := t (AdjoinRoot.mk (q*h) (params s))
  apply MarkedSeptic50.obstruct (K:=AdjoinRoot q) (H:=AdjoinRoot h) (finrank_quotient_span_eq_natDegree.trans dq)
    (finrank_quotient_span_eq_natDegree.trans dh) enc dec _ check _ ts _ _
  · intro x y
    change D (AdjoinRoot.modByMonicHom ((monic₂ iq.ne_zero).mul (monic₂ ih.ne_zero)) (t.symm (t (AdjoinRoot.mk _ (E x))*t (AdjoinRoot.mk _ (E y)))))=_
    rw [←map_mul,t.symm_apply_apply,←map_mul,AdjoinRoot.modByMonicHom_mk,law]
  · obtain ⟨p,dv,ne⟩ := live
    refine ⟨AdjoinRoot.mk q p,?_⟩
    have same := crt_mk q h cop p
    rw [AdjoinRoot.mk_eq_zero.mpr dv] at same
    change f (t.symm (_,0))≠0
    rw [←same,t.symm_apply_apply]; exact ne
  · exact onto
  · intro s x
    change f (t.symm (t (AdjoinRoot.mk _ (params s))*t (AdjoinRoot.mk _ (E x))))=0
    rw [←map_mul,t.symm_apply_apply,←map_mul]; exact kills s x

#print axioms obstruct
end
end SepticReaderCRT

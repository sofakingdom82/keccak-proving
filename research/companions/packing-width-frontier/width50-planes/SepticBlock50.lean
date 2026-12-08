import SepticReaderCRT
import SaturatedSeptic50

namespace SepticBlock50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial ExactBlocks
open NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BlockCapacity ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop


theorem finite_readers {k n : Nat} (c : Full k n) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c)
    (degree : b.val.p.natDegree=wt b.val) (I : Finset (Fin k)) (use : ∀ i∈I,Uses c i b)
    (r : Nat) (many : r≤I.card) : ∃ (E : V r→ₗ[F] P) (D : P→ₗ[F] V r),
      (∀ x,∃ u,E x=(c.enc u).val) ∧ ∀ x y,D ((E x*E y)%ₘb.val.p)=x*y := by
  classical
  have enough : r≤Fintype.card ↥I := by rwa [Fintype.card_coe]
  let index : Fin r ↪ ↥I := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥I).symm.toEmbedding
  let f : Fin r ↪ Fin k := index.trans (Function.Embedding.subtype _)
  let E : V r →ₗ[F] P := ((D n).subtype.comp c.enc).comp (embed f)
  let Dm : P →ₗ[F] V r := LinearMap.pi fun j => c.read (f j)
  refine ⟨E,Dm,(fun x => ⟨embed f x,rfl⟩),?_⟩
  intro x y
  funext j
  let v := E x*E y
  have mon := monic₂ b.val.nz
  have dx : (E x).natDegree≤n := memD.mp (c.enc (embed f x)).property
  have dy : (E y).natDegree≤n := memD.mp (c.enc (embed f y)).property
  have low : v /ₘ b.val.p∈D (2*n-wt b.val) := by
    apply memD.mpr
    rw [natDegree_divByMonic v mon,degree]
    have le := natDegree_mul_le (p:=E x) (q:=E y)
    change (E x*E y).natDegree-wt b.val≤2*n-wt b.val
    omega
  have zero := kills (use (f j) (index j).property) _ low
  have h := (c.read (f j)).map_add (v %ₘ b.val.p) (b.val.p*(v /ₘ b.val.p))
  rw [modByMonic_add_div,zero,add_zero] at h
  have exactp := c.exact_prod (f j) (embed f x) (embed f y)
  rw [id] at exactp
  change c.read (f j) (v %ₘ b.val.p)=x j*y j
  exact h.symm.trans (by simpa only [v,E,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.id_apply,embed_hit] using exactp)


open FourQuinticCubic (Space)
open AssignedReaders50 BoundaryCuts CountProfiles

/-- A marked septic in the surviving small plane consumes four local readers
and would require a nonzero pure quadratic input. The local checks exclude it. -/
theorem exclude {c : Full 50 85} (id : c.bits=LinearMap.id) (a : Assignment c)
    (J : Finset (BoundaryBlocks.Block c)) (j : ↥J) (q : Fin 6)
    (w : wt j.val.val=7) (hq : factor (H q) j.val.val) (q2 : factor Q j.val.val)
    (four : 4≤(a.readers j.val).card) (v : Space→ₗ[F] D 5)
    (onto : Function.Surjective (fun t => AdjoinRoot.mk Q.p (v t).val))
    (G : Relations (fun i : ↥J => i.val.val) (85+5))
    (checks : ∀ t x,(G.val j).val (PolynomialRelations.multiply 85 (v t) (c.enc x))=0)
    (full : ¬multiples (85+5) (H q)≤ker (G.val j).val) : False := by
  let z := j.val.val
  let h := (H q).p
  have iq := SepticReaderCRT.quadratic_prime
  have ih := PrimeQuinticSites.prime q
  have dq := LargeFactorShapes.quadratic_degree
  have dh := PrimeQuinticSites.degree q
  have cop : IsCoprime Q.p h := FourFactorResidue.cop iq ih (fun eq => by have e : Q.p.natDegree=(H q).p.natDegree := congrArg natDegree eq; omega)
  have sep : Apart Q (H q) := ⟨cop,Or.inl (by have quad := wQ; unfold wt at quad; omega)⟩
  have equal : mulD Q (H q)=z := factor_eq (combine sep q2 hq) (by rw [wt_mul,wQ,wH,w])
  have shape : z.p=Q.p*h := (congrArg Divisor.p equal).symm
  have finite : z.p.natDegree=wt z := by rw [shape,natDegree_mul Q.nz (H q).nz,dq,show h.natDegree=5 from dh,w]
  obtain ⟨E,D,image,law⟩ := finite_readers c id j.val finite (a.readers j.val) (a.uses j.val) 4 four
  obtain ⟨functional,agrees⟩ := MarkedSeptic50.lift_check finite (by change wt j.val.val≤90; omega) (G.val j)
  have transfer {g r : P} (eq : g=r) (u : AdjoinRoot g→ₗ[F] F) :
      ∃ f : AdjoinRoot r→ₗ[F] F,∀ p : P,f (AdjoinRoot.mk r p)=u (AdjoinRoot.mk g p) := by
    subst r; exact ⟨u,fun _ => rfl⟩
  obtain ⟨f,mk⟩ := transfer shape functional
  apply SepticReaderCRT.obstruct Q.p h iq ih dq dh cop E D _ f _ (fun t => (v t).val) onto _
  · intro x y; rw [←shape]; exact law x y
  · obtain ⟨p,mem,ne⟩ := SetLike.not_le_iff_exists.mp full
    obtain ⟨r,er⟩ := mem
    have div : h∣p.val := ⟨r.val,er.symm⟩
    refine ⟨p.val,div,?_⟩
    rw [mk,agrees]; exact ne
  · intro t x
    obtain ⟨u,eu⟩ := image x
    rw [mk,eu]
    exact (agrees (PolynomialRelations.multiply 85 (v t) (c.enc u))).trans (checks t u)

#print axioms exclude
end
end SepticBlock50

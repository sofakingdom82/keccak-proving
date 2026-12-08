import SepticCapacity51
import MarkedCubic51

namespace SmallResidues51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors
open NineQuintics RelativeCuts DivisorAmbient ProjectiveRelationDrop ProjectiveRelations
open PlaneEndpoint51 (Model)
open SepticWords51 (modulus R read)
open SepticFrobenius51 (top piece cofactor)
open CubicChecks51 (plane)

theorem absent {x y z : Nat} (p : Model 1 5 x y z) (pl : PlaneWords50.fivePlane x y z=true) : False := by
  classical
  obtain ⟨j,i,w,shape,four⟩ := MarkedCubic51.catalogued p pl
  obtain ⟨k,parameters⟩ := MarkedCubic51.basis_words p pl
  let b := j.val
  have finite : b.val.p.natDegree=wt b.val := by change j.val.val.p.natDegree=wt j.val.val; rw [←shape,w,SepticWords51.degree]
  obtain ⟨E,D,image,law⟩ := SepticBlock50.finite_readers p.c p.id b finite (p.a.readers b) (p.a.uses b) 4 four
  obtain ⟨funcl,agrees⟩ := MarkedSeptic50.lift_check finite (by change wt j.val.val≤92; omega) (p.G.val j)
  have transfer {g r : P} (eq : g=r) (u : AdjoinRoot g→ₗ[F] F) :
      ∃ f : AdjoinRoot r→ₗ[F] F,∀ v : P,f (AdjoinRoot.mk r v)=u (AdjoinRoot.mk g v) := by
    subst r; exact ⟨u,fun _ => rfl⟩
  obtain ⟨f,mk⟩ := transfer shape.symm funcl
  have sep : Pairwise fun l r : ↥p.J => Apart l.val.val r.val.val := fun l r ne =>
    separate p.c Boundary51.boundary (by rw [finrank_fin_fun]) (by decide) l.val.property r.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  have size := (Finset.sum_coe_sort p.J (fun l : BoundaryBlocks.Block p.c => wt l.val)).trans p.weightEq
  have full (q : Fin 2) : ∃ u : R i,f (read i (cofactor i q)*u)≠0 := by
    have deg := SepticFrobenius51.piece_weight i q
    have h := PrimitiveRelation.uses_full_block (fun l : ↥p.J => l.val.val) sep
      (fun l => l.val.property.1.1) (fun l => (l.val.property.1.2.1).trans (by decide : 87≤92))
      size p.G p.live j (piece i q) (SepticFrobenius51.piece_factor i q shape) deg.1 (w.symm ▸ deg.2)
    obtain ⟨g,mem,ne⟩ := IsConcreteLE.not_le_iff_exists.mp h
    obtain ⟨r,eq⟩ := mem
    refine ⟨AdjoinRoot.mk (modulus i) r.val,?_⟩
    change f (AdjoinRoot.mk (modulus i) (piece i q).p*AdjoinRoot.mk (modulus i) r.val)≠0
    change (piece i q).p*r.val=g.val at eq
    rw [←map_mul,eq,mk,agrees]
    exact ne
  obtain ⟨s,t,st,rep⟩ := SepticFrobenius51.normalize i f full
  let en := (AdjoinRoot.mkₐ (modulus i)).toLinearMap.comp E
  let dec := D.comp (AdjoinRoot.modByMonicHom (SepticWords51.mon i))
  have recovery (u v : V 4) : dec (en u*en v)=u*v := by
    change D (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (modulus i) (E u)*AdjoinRoot.mk _ (E v)))=_
    rw [←map_mul,AdjoinRoot.modByMonicHom_mk,shape]
    exact law u v
  let en' := (Algebra.lmul F (R i) s).comp en
  let dec' := dec.comp (Algebra.lmul F (R i) (t*t))
  apply SepticCapacity51.exclude i k en' dec'
  · intro u v
    change dec ((t*t)*((s*en u)*(s*en v)))=_
    rw [show (t*t)*((s*en u)*(s*en v))=(s*t)*(s*t)*(en u*en v) by ring,st,one_mul,one_mul]
    exact recovery u v
  · intro d u
    obtain ⟨q,hq⟩ := parameters d
    obtain ⟨v,hv⟩ := image u
    have h := agrees (PolynomialRelations.multiply 87 (p.v q) (p.c.enc v))
    have n := h.trans (p.checks j q v)
    change funcl (AdjoinRoot.mk b.val.p ((p.v q).val*(p.c.enc v).val))=0 at n
    rw [←mk,rep,map_mul (AdjoinRoot.mk (modulus i))] at n
    change top i (read i (plane k d)*(s*AdjoinRoot.mk (modulus i) (E u)))=0
    rw [hv,show read i (plane k d)=AdjoinRoot.mk (modulus i) (p.v q).val by exact congrArg _ hq.symm]
    rw [mul_left_comm]
    exact n

/-- At width 88 the original 51-channel model necessarily produces a critical
clean residue of degree 31 containing the quadratic or degree 33 avoiding it. -/
theorem large_residue (p : OriginalTrack.Packing32.PolyRMFE 51 88) : PlaneEndpoint51.Large := by
  rcases ThreePlanes51.remaining p with ⟨_,_,_,h,⟨model⟩⟩|large
  · exact (absent model h).elim
  · exact large

#print axioms large_residue
end
end SmallResidues51

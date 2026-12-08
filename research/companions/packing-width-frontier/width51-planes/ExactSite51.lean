import OccupiedSites51
import QuadraticPlane50

namespace ExactSite51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open HomogeneousWords (carry form)
open PlaneWords49 (points)
open PlaceMaskModel (Site slots sole)

def hasFactor (m d p x : Nat) : Bool :=
  (List.range (2^(m-d+1))).any fun q => carry (d+1) p q==x

def available (m d a b c : Nat) (flag : Bool) (j : Site) : Bool :=
  (List.range (2^(d+1))).any fun p =>
    sole d p j && (hasFactor d 2 7 p == flag) &&
      (if d=3 then 3 else 1)≤(points a b c).countP (hasFactor m d p)

private theorem quadratic {d p : Nat} {z : Divisor} (w : wt z=d) (ds : 2≤d)
    (size : p<2^(d+1)) (eq : form (d+1) p=z.p) : hasFactor d 2 7 p=true ↔ factor Q z := by
  simp only [hasFactor,List.any_eq_true,List.mem_range,beq_iff_eq]
  have deg := LargeFactorShapes.quadratic_degree
  constructor
  · rintro ⟨q,qs,hit⟩
    have h := HomogeneousWords.mul_form 2 (d-2) 7 q (by decide) qs
    rw [hit,show 2+(d-2)+1=d+1 by omega,eq,show form 3 7=Q.p from rfl] at h
    apply of_product h.symm
    have sz := memD.mp (bits_mem (d-2) q)
    rw [wQ,w]; change (form (d-2+1) q).natDegree≤d-2 at sz; omega
  · intro dv
    obtain ⟨r,eqr,_⟩ := LowSepticPlaces44.complement dv
    have sizes := congrArg wt eqr
    rw [w,wt_mul,wQ] at sizes
    have er : r.p∈D (d-2) := memD.mpr (by have : r.p.natDegree+r.e=wt r := rfl; omega)
    obtain ⟨q,qs⟩ := represent er
    have h := HomogeneousWords.mul_form 2 (d-2) 7 q (by decide) q.isLt
    rw [show 2+(d-2)+1=d+1 by omega,show form 3 7=Q.p from rfl] at h
    change form (d-2+1) q=r.p at qs
    rw [qs] at h
    have bound := HomogeneousWords.mul_bound 2 (d-2) 7 q (by decide) q.isLt
    rw [show 2+(d-2)+1=d+1 by omega] at bound
    have ep : z.p=Q.p*r.p := congrArg Divisor.p eqr
    exact ⟨q,q.isLt,HomogeneousWords.inj bound size (h.trans (ep.symm.trans eq.symm))⟩

theorem witness {m d a b c : Nat} (le : d≤m) (ddeg : d=3 ∨ d=5) {z : Divisor} (w : wt z=d)
    (j : Site) (marked : factor (place (slots j)) z)
    (unique : ∀ s t : Slot,factor (place s) z → factor (place t) z → s=t)
    (v : Space→ₗ[F] D m) (inj : Function.Injective v) (listed : ∀ t : Space,t≠0 ↔ word (v t)∈points a b c)
    (dim : 3-(d-1)/2≤finrank F ((multiples m z).comap v))
    (flag : Bool) (tag : flag=true ↔ factor Q z) : available m d a b c flag j=true := by
  classical
  obtain ⟨p,hp⟩ := represent (show z.p∈D d from memD.mpr (by have sz : z.p.natDegree+z.e=wt z := rfl; omega))
  have mark := PlaceMaskModel.sole_of w p.isLt hp j marked unique
  have qeq : hasFactor d 2 7 p=flag := Bool.eq_iff_iff.mpr ((quadratic w (by omega) p.isLt hp).trans tag.symm)
  simp only [available,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨p,p.isLt,⟨mark,qeq⟩,?_⟩
  let T := (multiples m z).comap v
  let S := (Finset.univ : Finset T).erase 0
  let f (t : T) := word (v t.val)
  have fi : Function.Injective f := BinaryPlaneBasis.injective.comp (inj.comp Subtype.val_injective)
  let choices := (points a b c).filter (hasFactor m d p)
  have inc : S.image f⊆choices.toFinset := by
    rintro _ h; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    have ne : t.val≠0 := fun e => (Finset.mem_erase.mp ht).1 (Subtype.ext e)
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨(listed t.val).mp ne,?_⟩
    obtain ⟨r,eq⟩ := t.property
    have width : r.val∈D (m-d) := by rw [←w]; exact r.property
    obtain ⟨q,hq⟩ := represent width
    have decoded := HomogeneousWords.mul_form d (m-d) p q p.isLt q.isLt
    have bound := HomogeneousWords.mul_bound d (m-d) p q p.isLt q.isLt
    rw [show d+(m-d)+1=m+1 by omega] at decoded bound
    change form (d+1) p=z.p at hp
    change form (m-d+1) q=r.val at hq
    change z.p*r.val=(v t.val).val at eq
    rw [hp,hq,eq] at decoded
    have same := HomogeneousWords.inj bound (BinaryPlaneBasis.bound _) (decoded.trans (BinaryPlaneBasis.decode _).symm)
    exact List.any_eq_true.mpr ⟨q,List.mem_range.mpr q.isLt,beq_iff_eq.mpr same⟩
  have card := (Finset.card_le_card inc).trans (List.toFinset_card_le choices)
  rw [Finset.card_image_of_injective _ fi,show S.card=Fintype.card T-1 by simp [S]] at card
  have size : Fintype.card T=2^finrank F T := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F T).equivFun.toEquiv
  rw [size] at card
  change 2^finrank F T-1≤((points a b c).filter (hasFactor m d p)).length at card
  rw [←List.countP_eq_length_filter] at card
  change 3-(d-1)/2≤finrank F T at dim
  have pow := Nat.pow_le_pow_right (by decide : 0<2) dim
  rcases ddeg with rfl|rfl <;> simp only [ite_true,show ¬(5:Nat)=3 by decide,ite_false] <;> omega

#print axioms witness
end
end ExactSite51

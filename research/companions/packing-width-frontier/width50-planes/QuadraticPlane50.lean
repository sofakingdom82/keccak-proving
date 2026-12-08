import SmallPlane50
import MarkedSeptic50

namespace QuadraticPlane50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open HomogeneousWords (form carry)
open PlaneWords49 (points)
open PlaneWords50 (fivePlane)

private def Covers (a b c : Nat) := ∀ p : Fin 4,p.val=0 ∨
    ∃ w∈points a b c,∃ q : Fin 16,w=p.val^^^carry 3 7 q
private instance (a b c : Nat) : Decidable (Covers a b c) := by
  unfold Covers
  infer_instance

private theorem table {a b c : Nat} (five : fivePlane a b c=true) : Covers a b c := by
  simp only [fivePlane,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at five
  rcases five with ⟨⟨rfl,rfl⟩,rfl⟩|⟨⟨ha,rfl⟩,rfl⟩
  · decide +kernel
  · rcases ha with rfl|rfl <;> decide +kernel

theorem covers {a b c : Nat} (five : fivePlane a b c=true)
    (v : Space→ₗ[F] D 5) (inj : Function.Injective v)
    (listed : ∀ t : Space,t≠0 ↔ word (v t)∈points a b c) :
    Function.Surjective (fun t => AdjoinRoot.mk Q.p (v t).val) := by
  classical
  let S := (Finset.univ : Finset Space).erase 0
  let f (t : Space) := word (v t)
  have fi : Function.Injective f := BinaryPlaneBasis.injective.comp inj
  have inc : S.image f⊆(points a b c).toFinset := by
    rintro _ h; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr ((listed t).mp (Finset.mem_erase.mp ht).1)
  have cardS : S.card=7 := by simp [S,FourQuinticCubic.Space,F,ZMod.card]
  have eq : S.image f=(points a b c).toFinset := by
    apply Finset.eq_of_subset_of_card_le inc
    rw [Finset.card_image_of_injective _ fi,cardS]
    exact List.toFinset_card_le (points a b c)
  intro u
  obtain ⟨t,rfl⟩ := AdjoinRoot.mk_surjective u
  have deg := LargeFactorShapes.quadratic_degree
  have rem := natDegree_modByMonic_lt t (monic₂ Q.nz) (by intro h; rw [h,natDegree_one] at deg; omega)
  obtain ⟨p,hp⟩ := represent (p:=t%ₘQ.p) (s:=1) (memD.mpr (by omega))
  have target : AdjoinRoot.mk Q.p (form 2 p)=AdjoinRoot.mk Q.p t := by
    change form 2 p=t%ₘQ.p at hp
    rw [hp]; exact QuadraticSeptic.mk_remainder _ _ (monic₂ Q.nz)
  rcases table five p with z|⟨w,hw,q,code⟩
  · refine ⟨0,?_⟩
    change AdjoinRoot.mk Q.p (v 0).val = _
    rw [←target,z,map_zero]
    change AdjoinRoot.mk Q.p 0=AdjoinRoot.mk Q.p (val (bits 2 0))
    rw [val_zero_bits]
  · have chosen := Finset.mem_image.mp (eq.symm ▸ List.mem_toFinset.mpr hw)
    obtain ⟨x,_,hx⟩ := chosen
    refine ⟨x,?_⟩
    have valx : form 6 w=(v x).val := by rw [←hx]; exact BinaryPlaneBasis.decode _
    change AdjoinRoot.mk Q.p (v x).val = _
    rw [←target,←valx,code,HomogeneousWords.sum,HomogeneousWords.mul_form 2 3 7 q (by decide) q.isLt]
    have pad := HomogeneousWords.pad (n:=2) (m:=6) (x:=p.val) (by decide) p.isLt
    rw [pad,show form 3 7=Q.p from rfl,map_add,map_mul,show AdjoinRoot.mk Q.p Q.p=0 from AdjoinRoot.mk_eq_zero.mpr (dvd_refl _),zero_mul,add_zero]

#print axioms covers
end
end QuadraticPlane50

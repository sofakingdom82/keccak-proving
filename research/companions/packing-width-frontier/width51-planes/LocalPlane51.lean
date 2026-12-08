import SaturatedSeptic51
import SepticBlock51
import EighthDegreeIncidence
import SeventhDegree51
import PlaneOccupancy51
import Endpoint51
import QuadraticPlane50

namespace LocalPlane51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors
open NineQuintics RelativeCuts DivisorAmbient ProjectiveRelationDrop ProjectiveRelations
open FourQuinticCubic (Space)

def Across {m : Nat} (v : Space→ₗ[F] D m) := Function.Surjective (fun t => AdjoinRoot.mk Q.p (v t).val)

theorem across_two (v : Space→ₗ[F] D 2) (inj : Function.Injective v) : Across v := by
  have dims : finrank F Space=finrank F (D 2) := by rw [dimD]; exact finrank_fin_fun F
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  intro u
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective u
  have deg := LargeFactorShapes.quadratic_degree
  have rem := natDegree_modByMonic_lt p (monic₂ Q.nz) (by intro h; rw [h,natDegree_one] at deg; omega)
  let r : D 2 := ⟨p%ₘQ.p,memD.mpr (by omega)⟩
  obtain ⟨t,eq⟩ := onto r
  exact ⟨t,by change AdjoinRoot.mk Q.p (v t).val=_; rw [eq]; exact QuadraticSeptic.mk_remainder _ _ (monic₂ Q.nz)⟩

/-- Surjectivity of the plane modulo the quadratic forbids any marked septic
from supplying one of the six irreducible quintics. -/
theorem no_septic {m : Nat} {c : Full 51 87} (id : c.bits=LinearMap.id) (a : Assignment c)
    (J : Finset (BoundaryBlocks.Block c)) (sub : J⊆a.pool) (all : Realizes J (counts a.pool : Profile 16))
    (weight : (∑ b∈J,wt b.val)=87+m+2) (low : ∀ b∈a.pool,wt b.val≤21)
    (tight : total (counts a.pool) (fun j : Fin 16 => j.val+1)=40)
    (unique : ∀ b∈a.pool,∀ i j : Slot,factor (place i) b.val → factor (place j) b.val → i=j)
    (v : Space→ₗ[F] D m) (G : Relations (fun j : ↥J => j.val.val) (87+m)) (live : G≠0)
    (checks : ∀ j t x,(G.val j).val (PolynomialRelations.multiply 87 (v t) (c.enc x))=0)
    (onto : Across v) (b : BoundaryBlocks.Block c) (hb : b∈a.pool) (w : wt b.val=7) (q : Fin 6)
    (hq : factor (H q) b.val) : False := by
  let hyp := Boundary51.boundary
  have common : classSet c J 7=classSet c a.pool 7 := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset_filter _ sub) (all.numbers (2 : Fin 16)).ge
  have used : b∈classSet c a.pool 7 := Finset.mem_filter.mpr ⟨hb,w⟩
  rw [←common] at used
  let l : ↥J := ⟨b,(Finset.mem_filter.mp used).1⟩
  have four := SaturatedSeptic51.four hyp id a low tight b hb w ⟨.inr (.inr q),hq⟩
  have q2 := QuinticSlots50.septic w q hq (unique b hb)
  have sep : Pairwise fun j r : ↥J => Apart j.val.val r.val.val := fun j r ne =>
    separate c hyp (by rw [finrank_fin_fun]) (by decide) j.val.property r.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  have size := (Finset.sum_coe_sort J (fun j : BoundaryBlocks.Block c => wt j.val)).trans weight
  have primitive := PrimitiveRelation.uses_full_block (fun i : ↥J => i.val.val) sep
    (fun i => i.val.property.1.1) (fun i => (i.val.property.1.2.1).trans (by omega : 87≤87+m))
    size G live l (H q) hq (by rw [wH]; decide) (by change wt (H q)<wt b.val; rw [wH,w]; decide)
  exact SepticBlock51.exclude id a J l q w hq q2 four.ge v onto G (checks l) primitive

theorem quintic_slots {c : Full 51 87} (a : Assignment c)
    (pick : Slot→BoundaryBlocks.Block c) (pi : Function.Injective pick)
    (hp : ∀ s,pick s∈a.pool ∧ factor (place s) (pick s).val)
    (none : ∀ j : Fin 6,wt (pick (.inr (.inr j))).val≠7) :
    let B := fun j : Fin 6 => pick (.inr (.inr j))
    6≤((Finset.univ : Finset (Fin 6)).filter (fun j => wt (B j).val=5)).card+
        total (counts a.pool) PlaneOccupancy51.large := by
  classical
  let B (j : Fin 6) := pick (.inr (.inr j))
  have bi : Function.Injective B := fun _ _ h => Sum.inr.inj (Sum.inr.inj (pi h))
  let T := Finset.univ.filter (fun j : Fin 6 => 9≤wt (B j).val)
  have big : T.card≤(a.pool.filter fun b => 9≤wt b.val).card := by
    have inc : T.image B⊆a.pool.filter fun b => 9≤wt b.val := by
      rintro _ h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(hp _).1,(Finset.mem_filter.mp hj).2⟩
    simpa only [Finset.card_image_of_injective _ bi] using Finset.card_le_card inc
  rw [PlaneOccupancy51.large_count Boundary51.boundary] at big
  let S := Finset.univ.filter (fun j : Fin 6 => wt (B j).val=5)
  have inc : Finset.univ⊆S∪T := by
    intro j _
    have f := (B j).property.1.2.2
    have lower := factor_wt (hp (.inr (.inr j))).2
    change wt (H j)≤wt (B j).val at lower
    rw [wH] at lower
    have ne : wt (B j).val≠7 := none j
    simp only [S,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have high := (Finset.card_le_card inc).trans (Finset.card_union_le S T)
  rw [Finset.card_univ,Fintype.card_fin] at high
  change 6≤S.card+_; omega

#print axioms across_two
#print axioms no_septic
#print axioms quintic_slots
end
end LocalPlane51

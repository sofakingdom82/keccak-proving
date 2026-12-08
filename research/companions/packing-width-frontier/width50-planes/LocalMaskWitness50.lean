import PlaceMaskModel
import PlaneWords50

namespace LocalMaskWitness50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 ExactBlocks NineQuintics RelativeCuts DivisorAmbient
open PlaceMaskModel (Site slots sole)
open HomogeneousWords (form carry)
open PlaneWords50 (mask)

def Test (m d : ℕ) := ∀ (p : Fin (2^(d+1))) (i : Site),sole d p i=true →
  ∀ q : Fin (2^(m-d+1)),carry (d+1) p q ≠ 0 → (mask m d (carry (d+1) p q)).testBit i=true
instance (m d : ℕ) : Decidable (Test m d) := by unfold Test; infer_instance

set_option maxRecDepth 32768 in
private theorem five_three : Test 5 3 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem five_five : Test 5 5 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem six_three : Test 6 3 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem six_five : Test 6 5 := by decide +kernel

set_option maxRecDepth 32768 in
private theorem seven_three : Test 7 3 := by decide +kernel
set_option maxRecDepth 32768 in
private theorem seven_five : Test 7 5 := by decide +kernel

/-- A nonzero plane vector divisible by a cubic or quintic with a unique
small place sets the corresponding bit in the prechecked table. -/
theorem hit {m d : ℕ} (mdeg : m=5 ∨ m=6 ∨ m=7) (ddeg : d=3 ∨ d=5) {b : Divisor} (w : wt b=d)
    (i : Site) (marked : factor (place (slots i)) b)
    (unique : ∀ s t : Slot,factor (place s) b → factor (place t) b → s=t)
    (x : D m) (nz : x≠0) (member : x∈multiples m b) :
    (mask m d (BinaryPlaneBasis.word x)).testBit i=true := by
  have low : d≤m := by omega
  obtain ⟨p,hp⟩ := represent (show b.p∈D d from memD.mpr (by have sz : b.p.natDegree+b.e=wt b := rfl; omega))
  have mark := PlaceMaskModel.sole_of w p.isLt hp i marked unique
  obtain ⟨r,eq⟩ := member
  have product : b.p*r.val=x.val := eq
  have width : r.val∈D (m-d) := by rw [←w]; exact r.property
  obtain ⟨q,hq⟩ := represent width
  have decoded := HomogeneousWords.mul_form d (m-d) p q p.isLt q.isLt
  have bound := HomogeneousWords.mul_bound d (m-d) p q p.isLt q.isLt
  rw [show d+(m-d)+1=m+1 by omega] at decoded bound
  change form (d+1) p=b.p at hp
  change form (m-d+1) q=r.val at hq
  rw [hp,hq,product] at decoded
  have same := HomogeneousWords.inj bound (BinaryPlaneBasis.bound x) (decoded.trans (BinaryPlaneBasis.decode x).symm)
  have live : carry (d+1) p q≠0 := by
    intro null
    apply nz
    exact BinaryPlaneBasis.injective (same.symm.trans (null.trans BinaryPlaneBasis.zero.symm))
  have tests : Test m d := by rcases mdeg with rfl|rfl|rfl <;> rcases ddeg with rfl|rfl <;> first | exact five_three | exact five_five | exact six_three | exact six_five | exact seven_three | exact seven_five
  rw [←same]
  exact tests p i mark q live

#print axioms hit
end
end LocalMaskWitness50

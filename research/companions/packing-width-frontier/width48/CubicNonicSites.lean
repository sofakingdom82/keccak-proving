import CubicNonicCounts
import PrimeQuinticSites
import SaturatedQuintics

namespace CubicNonicSites
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots NineQuintics RelativeCuts
variable {c : Full 48 81} {I M J : Finset (BoundaryBlocks.Block c)}

private theorem away {z r : Divisor} (one : wt r=1) (no : ¬factor r z) : Apart z r := by
  apply apart_of_zero
  have h := meet_right z r
  have cap := factor_wt h
  by_contra nz
  have eq := factor_eq h (by omega)
  have d := meet_left z r
  rw [eq] at d
  exact no d

private theorem two : ∀ k : Slot,∃ r s : Fin 3,r≠s ∧ (Sum.inl r : Slot)≠k ∧ (Sum.inl s : Slot)≠k := by
  decide

private theorem quintics (sub : M⊆I) (hyp : Hyp 48 81) (big : ∀ b∈I,wt b.val=3 ∨ wt b.val=5 → b∈J)
    (e : Slot ≃ ↥M) (assign : ∀ (j : Slot) (b : ↥M),factor (place j) b.val.val ↔ e j=b)
    (shape : ∀ b∈I,wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9)
    (nine : (classSet c I 9).card=1) :
    ∃ q : Fin 4 ↪ ↥J, (∀ i, wt (q i).val.val=5) ∧ (∀ i,(q i).val.val.e=0) ∧
      (∀ i, Irreducible (q i).val.val.p) ∧ (∀ i t, ¬factor (R t) (q i).val.val) := by
  classical
  let h (i : Fin 6) : ↥M := e (.inr (.inr i))
  have hinj : Function.Injective h := fun _ _ eq =>
    Sum.inr.inj (Sum.inr.inj (e.injective eq))
  have hit (i : Fin 6) : factor (H i) (h i).val.val := (assign (.inr (.inr i)) (h i)).2 rfl
  have noRat (i : Fin 6) (t : Fin 3) : ¬factor (R t) (h i).val.val := by
    intro f
    have eq : Sum.inl t = (.inr (.inr i) : Slot) := e.injective ((assign (.inl t) (h i)).1 f)
    cases eq
  have apart {x y : BoundaryBlocks.Block c} (ne : x≠y) : Apart x.val y.val :=
    separate c hyp (by rw [finrank_fin_fun]) (by decide) x.property y.property (fun eq => ne (Subtype.ext eq))
  have sizes (i : Fin 6) := shape _ (sub (h i).property)
  have high (i : Fin 6) : 5≤wt (h i).val.val := (wH i).symm.le.trans (factor_wt (hit i))
  have unique9 : ∀ x ∈ classSet c I 9, ∀ y ∈ classSet c I 9, x=y := Finset.card_le_one.mp nine.le
  obtain ⟨a,ha⟩ := SaturatedQuintics.four (fun x : M => x.val.val)
    (fun x y ne => apart (fun eq => ne (Subtype.ext eq))) h hinj hit noRat
    (fun i => by have := sizes i; have := high i; omega)
    (fun i j wi wj => hinj (Subtype.ext (unique9 _ (Finset.mem_filter.mpr ⟨sub (h i).property,wi⟩)
      _ (Finset.mem_filter.mpr ⟨sub (h j).property,wj⟩))))
  have wq (i : Fin 4) : wt (h (a i)).val.val=5 := (congrArg wt (ha i)).trans (wH _)
  let q : Fin 4 ↪ ↥J := ⟨fun i => ⟨(h (a i)).val,big _ (sub (h (a i)).property) (Or.inr (wq i))⟩,
    fun x y eq => a.injective (hinj (Subtype.ext (congrArg (fun t : ↥J => t.val) eq)))⟩
  refine ⟨q,wq,?_,?_,fun i t => noRat (a i) t⟩
  · intro i
    change (h (a i)).val.val.e=0
    rw [ha]
    exact PrimeQuinticSites.finite _
  · intro i
    change Irreducible (h (a i)).val.val.p
    rw [ha]
    exact PrimeQuinticSites.prime _

private theorem cubic (hyp : Hyp 48 81) (big : ∀ b∈I,wt b.val=3 ∨ wt b.val=5 → b∈J)
    (e : Slot ≃ ↥M) (assign : ∀ (j : Slot) (b : ↥M),factor (place j) b.val.val ↔ e j=b)
    (three : (classSet c I 3).card=1) :
    ∃ (j : ↥J) (r s : Fin 3), wt j.val.val=3 ∧ Apart j.val.val (R r) ∧
      Apart j.val.val (R s) ∧ Apart (R r) (R s) := by
  classical
  have apart {x y : BoundaryBlocks.Block c} (ne : x≠y) : Apart x.val y.val :=
    separate c hyp (by rw [finrank_fin_fun]) (by decide) x.property y.property (fun eq => ne (Subtype.ext eq))
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (three.trans_gt (by decide : 0<1))
  obtain ⟨zI,wz⟩ := Finset.mem_filter.mp hz
  let j : J := ⟨z,big z zI (Or.inl wz)⟩
  obtain ⟨k,hk⟩ := lowSlot z.val (Or.inr (Or.inl wz))
  have same : (e k).val=z := by
    by_contra ne
    exact (Nat.ne_of_gt (place_positive k)) (both_zero (apart ne) ((assign k (e k)).2 rfl) hk)
  obtain ⟨r,s,diff,ar,as'⟩ := two k
  have avoid (t : Fin 3) (ht : (Sum.inl t : Slot)≠k) : Apart z.val (R t) := by
    apply away (wR t)
    intro f
    rw [←same] at f
    exact ht (e.injective ((assign (.inl t) (e k)).1 f))
  have rs : Apart (R r) (R s) := by
    apply away (wR s)
    intro f
    have hr : factor (R r) (e (.inl r)).val.val := (assign (.inl r) (e (.inl r))).2 rfl
    exact diff (Sum.inl.inj (e.injective ((assign (.inl s) (e (.inl r))).1 (factor_trans f hr))).symm)
  exact ⟨j,r,s,wz,avoid r ar,avoid s as',rs⟩

theorem sites (hyp : Hyp 48 81) (sub : M⊆I) (big : ∀ b∈I,wt b.val=3 ∨ wt b.val=5 → b∈J)
    (e : Slot ≃ ↥M) (assign : ∀ (j : Slot) (b : ↥M),factor (place j) b.val.val ↔ e j=b)
    (shape : ∀ b∈I,wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9)
    (three : (classSet c I 3).card=1) (nine : (classSet c I 9).card=1) :
    ∃ (q : Fin 4 ↪ ↥J) (j : ↥J) (r s : Divisor),
      (∀ i,wt (q i).val.val=5) ∧ (∀ i,(q i).val.val.e=0) ∧ (∀ i, Irreducible (q i).val.val.p) ∧
      wt j.val.val=3 ∧ wt r=1 ∧ wt s=1 ∧ Apart j.val.val r ∧ Apart j.val.val s ∧ Apart r s ∧
      (∀ i,Apart (q i).val.val r) ∧ (∀ i,Apart (q i).val.val s) := by
  obtain ⟨q,wq,fq,pq,noRat⟩ := quintics sub hyp big e assign shape nine
  obtain ⟨j,r,s,wj,cr,cs,rs⟩ := cubic hyp big e assign three
  exact ⟨q,j,R r,R s,wq,fq,pq,wj,wR r,wR s,cr,cs,rs,
    fun i => away (wR r) (noRat i r),fun i => away (wR s) (noRat i s)⟩

#print axioms sites
end
end CubicNonicSites

import ManyBlockPlane

namespace SeventhDegreeIncidence
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles NineQuintics RelativeCuts DivisorAmbient
open FourQuinticCubic (Space)

private theorem flip {α β : Type} (I : Finset α) (J : Finset β) (hits : α→β→Prop)
    [DecidableRel hits] :
    (∑ i∈I,(J.filter (hits i)).card)=∑ j∈J,(I.filter (fun i => hits i j)).card := by
  calc
    _ = ∑ i∈I,∑ j∈J,if hits i j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _; rw [←Finset.sum_filter]; simp
    _ = ∑ j∈J,∑ i∈I,if hits i j then 1 else 0 := Finset.sum_comm
    _ = _ := by apply Finset.sum_congr rfl; intro j _; rw [←Finset.sum_filter]; simp

open Classical in
private theorem locals {m : Nat} (z : Divisor) (v : Space→ₗ[F] D m) :
    let N := (Finset.univ : Finset Space).erase 0
    2^finrank F ((multiples m z).comap v)-1≤(N.filter fun t => v t∈multiples m z).card := by
  classical
  let T := (multiples m z).comap v
  let S := (Finset.univ : Finset T).erase 0
  let N := (Finset.univ : Finset Space).erase 0
  have inc : S.image Subtype.val⊆N.filter fun t => v t∈multiples m z := by
    rintro _ h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp ht).1 (Subtype.ext e),Finset.mem_univ _⟩,t.property⟩
  have card := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ Subtype.val_injective,show S.card=Fintype.card T-1 by simp [S]] at card
  have size : Fintype.card T=2^finrank F T := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F T).equivFun.toEquiv
  rwa [size] at card

/-- Across the seven nonzero vectors of a binary relation plane, charge a
cubic incidence one unit and a quintic incidence two. A degree-seven form
can pay at most two units. -/
theorem bound {c : Full 50 85} (hyp : Hyp 50 85) (J : Finset (BoundaryBlocks.Block c))
    (v : Space→ₗ[F] D 7) (inj : Function.Injective v)
    (dim : ∀ i : ↥J,wt i.val.val≤7 →
      3-(wt i.val.val-fee c i.val.val)≤finrank F ((multiples 7 i.val.val).comap v)) :
    3*(classSet c J 3).card+2*(classSet c J 5).card≤14 := by
  classical
  let C := classSet c J 3
  let Qs := classSet c J 5
  let N := (Finset.univ : Finset Space).erase 0
  let hit (b : BoundaryBlocks.Block c) (t : Space) := v t∈multiples 7 b.val
  have localCount (b : BoundaryBlocks.Block c) (hb : b∈J) (w : wt b.val=3 ∨ wt b.val=5) :
      (if wt b.val=3 then 3 else 1)≤(N.filter (hit b)).card := by
    have d := dim ⟨b,hb⟩ (by change wt b.val≤7; omega)
    change 3-(wt b.val-fee c b.val)≤finrank F ((multiples 7 b.val).comap v) at d
    have feeEq := b.property.1.2.2
    have n := locals b.val v
    have h := Nat.pow_le_pow_right (by decide : 0<2) d
    change 2^finrank F ((multiples 7 b.val).comap v)-1≤(N.filter (hit b)).card at n
    rcases w with w|w
    · have fe : fee c b.val=2 := by omega
      rw [w,fe] at h; rw [w]; simp only [ite_true]; omega
    · have fe : fee c b.val=3 := by omega
      rw [w,fe] at h; rw [w]; simp only [show ¬(5:Nat)=3 by decide,ite_false]; omega
  have all (t : Space) (ht : t∈N) :
      (C.filter fun b => hit b t).card+2*(Qs.filter fun b => hit b t).card≤2 := by
    let U := C.filter fun b => hit b t
    let W := Qs.filter fun b => hit b t
    have cubic {b} (hb : b∈U) : wt b.val=3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have quintic {b} (hb : b∈W) : wt b.val=5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have dis : Disjoint U W := Finset.disjoint_left.mpr (fun _ h l => by have := cubic h; have := quintic l; omega)
    have apart : Pairwise fun a b : BoundaryBlocks.Block c => Apart a.val b.val := fun a b ne =>
      separate c hyp (by rw [finrank_fin_fun]) (by decide) a.property b.property (fun eq => ne (Subtype.ext eq))
    have nz : (v t).val≠0 := fun eq => (Finset.mem_erase.mp ht).1 (inj ((Subtype.ext eq).trans v.map_zero.symm))
    let z := lift (v t).val 7 nz
    have size : wt z=7 := wt_lift nz (v t).property
    let I := U∪W
    have divides (b : BoundaryBlocks.Block c) (hb : b∈I) : factor b.val z := by
      rcases Finset.mem_union.mp hb with h|h
      · exact (DivisorAmbient.membership b.val (by rw [cubic h]; decide) (v t) nz).mp (Finset.mem_filter.mp h).2
      · exact (DivisorAmbient.membership b.val (by rw [quintic h]; decide) (v t) nz).mp (Finset.mem_filter.mp h).2
    have cap := ProjectiveRelations.total_factor (fun b : ↥I => b.val.val)
      (fun a b ne => apart (fun e => ne (Subtype.ext e))) Finset.univ z (fun b _ => divides b.val b.property)
    change (∑ b : ↥I,wt b.val.val)≤wt z at cap
    rw [Finset.sum_coe_sort I (fun b : BoundaryBlocks.Block c => wt b.val)] at cap
    change (∑ b∈U∪W,wt b.val)≤wt z at cap
    rw [Finset.sum_union dis,Finset.sum_congr rfl (fun b h => cubic h),Finset.sum_congr rfl (fun b h => quintic h),size] at cap
    simp only [Finset.sum_const,smul_eq_mul] at cap
    change U.card+2*W.card≤2
    omega
  have lowC := Finset.sum_le_sum (s:=C) (fun b hb => show 3≤(N.filter (hit b)).card from by
    obtain ⟨mem,w⟩ := Finset.mem_filter.mp hb
    simpa only [w,ite_true] using localCount b mem (Or.inl w))
  have lowQ := Finset.sum_le_sum (s:=Qs) (fun b hb => show 1≤(N.filter (hit b)).card from by
    obtain ⟨mem,w⟩ := Finset.mem_filter.mp hb
    simpa only [w,show ¬(5:Nat)=3 by decide,ite_false] using localCount b mem (Or.inr w))
  have high := Finset.sum_le_sum all
  rw [flip C N hit] at lowC
  rw [flip Qs N hit] at lowQ
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at high
  have cardN : N.card=7 := by simp [N,FourQuinticCubic.Space,F,ZMod.card]
  simp only [Finset.sum_const,smul_eq_mul,cardN,mul_one] at lowC lowQ high
  change 3*C.card+2*Qs.card≤14
  omega

#print axioms bound
end
end SeventhDegreeIncidence

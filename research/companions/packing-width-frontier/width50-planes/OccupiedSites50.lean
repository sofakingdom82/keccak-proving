import LocalMaskWitness50
import PlaneMaskCounts

namespace OccupiedSites50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open PlaceMaskModel (Site slots)
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open PlaneWords50 (eligible mask)
open PlaneWords49 (points admits)
-- A subspace of dimension at least two has at least three distinct nonzero
-- vectors. Each contributes its polynomial word to the same site's counter.
theorem witnesses {m d a b c : ℕ} (mdeg : m=5 ∨ m=6 ∨ m=7) (ddeg : d=3 ∨ d=5)
    {z : Divisor} (w : wt z=d) (i : Site) (marked : factor (place (slots i)) z)
    (unique : ∀ s t : Slot,factor (place s) z → factor (place t) z → s=t)
    (v : Space→ₗ[F] D m) (inj : Function.Injective v)
    (listed : ∀ x : Space,x≠0 ↔ word (v x)∈points a b c)
    (kdim : 3-(d-1)/2≤finrank F ((multiples m z).comap v)) :
    (if d=3 then (eligible m a b c).1 else (eligible m a b c).2).testBit i=true := by
  classical
  let T := (multiples m z).comap v
  let S := (Finset.univ : Finset T).erase 0
  let f (x : T) := word (v x.val)
  have finj : Function.Injective f := BinaryPlaneBasis.injective.comp (inj.comp Subtype.val_injective)
  let good (x : Nat) := (mask m d x).testBit i.val
  let choices := (points a b c).filter good
  have inc : S.image f⊆choices.toFinset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    have nt : t≠0 := (Finset.mem_erase.mp ht).1
    have nt' : t.val≠0 := fun e => nt (Subtype.ext e)
    have nv : v t.val≠0 := fun e => nt' (inj (e.trans v.map_zero.symm))
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨(listed t.val).mp nt',LocalMaskWitness50.hit mdeg ddeg w i marked unique (v t.val) nv t.property⟩
  have le := (Finset.card_le_card inc).trans (List.toFinset_card_le choices)
  rw [Finset.card_image_of_injective _ finj,show S.card=Fintype.card T-1 by simp [S]] at le
  have cardT : Fintype.card T=2^finrank F T := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F T).equivFun.toEquiv
  rw [cardT] at le
  change 2^finrank F T-1≤((points a b c).filter good).length at le
  rw [←List.countP_eq_length_filter] at le
  change 3-(d-1)/2≤finrank F T at kdim
  rcases ddeg with rfl|rfl
  · have dim : 2≤finrank F T := kdim
    have high := Nat.pow_le_pow_right (by decide : 0<2) dim
    apply (PlaneMaskCounts.count (mask m 3) i.val (points a b c)).2.mpr
    change 3≤(points a b c).countP good; omega
  · have dim : 1≤finrank F T := kdim
    have high := Nat.pow_le_pow_right (by decide : 0<2) dim
    apply (PlaneMaskCounts.count (mask m 5) i.val (points a b c)).1.mpr
    change 1≤(points a b c).countP good; omega

theorem admits_blocks {m a b c : ℕ} {code : Full 50 85} (hyp : Hyp 50 85) (mdeg : m=5 ∨ m=6 ∨ m=7)
    (J : Finset (BoundaryBlocks.Block code)) (v : Space→ₗ[F] D m) (inj : Function.Injective v)
    (ls : ∀ x : Space,x≠0 ↔ word (v x)∈points a b c)
    (unique : ∀ z∈J,∀ s t : Slot,factor (place s) z.val → factor (place t) z.val → s=t)
    (bound : ∀ i : ↥J,wt i.val.val≤m →
      3-(wt i.val.val-fee code i.val.val)≤finrank F ((multiples m i.val.val).comap v)) :
    admits (eligible m a b c) (classSet code J 3).card (classSet code J 5).card=true := by
  classical
  let A := classSet code J 3
  let B := classSet code J 5
  let U := A∪B
  have parts (z : ↥U) : z.val∈J ∧ (wt z.val.val=3 ∨ wt z.val.val=5) := by
    rcases Finset.mem_union.mp z.property with h|h
    · exact ⟨(Finset.mem_filter.mp h).1,Or.inl (Finset.mem_filter.mp h).2⟩
    · exact ⟨(Finset.mem_filter.mp h).1,Or.inr (Finset.mem_filter.mp h).2⟩
  have hit (z : ↥U) : ∃ j : Site,factor (place (slots j)) z.val.val := by
    obtain ⟨s,hs⟩ := lowSlot z.val.val (Or.inr (parts z).2)
    obtain ⟨j,rfl⟩ := PlaceMaskModel.onto s
    exact ⟨j,hs⟩
  choose tag uses using hit
  have distinct : Function.Injective tag := by
    intro i j eq
    by_contra ne
    have apart := separate code hyp (by rw [finrank_fin_fun]) (by decide) i.val.property j.val.property
      (fun h => ne (Subtype.ext (Subtype.ext h)))
    exact (Nat.ne_of_gt (place_positive (slots (tag i)))) (both_zero apart (uses i) (eq.symm ▸ uses j))
  let C := Finset.univ.filter (fun j : Site => (eligible m a b c).1.testBit j.val=true)
  let Q := Finset.univ.filter (fun j : Site => (eligible m a b c).2.testBit j.val=true)
  have loc (z : ↥U) := witnesses mdeg (parts z).2 (rfl : wt z.val.val=wt z.val.val)
    (tag z) (uses z) (unique z.val (parts z).1) v inj ls (by
      have w := (parts z).2
      have h := bound ⟨z.val,(parts z).1⟩ (by change wt z.val.val≤m; omega)
      change 3-(wt z.val.val-fee code z.val.val)≤finrank F ((multiples m z.val.val).comap v) at h
      have feeEq := z.val.property.1.2.2
      change 2*fee code z.val.val=wt z.val.val+1 at feeEq
      omega)
  have typeA (z : ↥A) : tag ⟨z.val,Finset.mem_union_left _ z.property⟩∈C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have q := loc ⟨z.val,Finset.mem_union_left _ z.property⟩
    simpa only [show wt z.val.val=3 from (Finset.mem_filter.mp z.property).2,if_true] using q
  have typeB (z : ↥B) : tag ⟨z.val,Finset.mem_union_right _ z.property⟩∈Q := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have q := loc ⟨z.val,Finset.mem_union_right _ z.property⟩
    simpa only [show wt z.val.val=5 from (Finset.mem_filter.mp z.property).2,show ¬(5:ℕ)=3 by decide,if_false] using q
  let fA (z : ↥A) : ↥C := ⟨_,typeA z⟩
  let fB (z : ↥B) : ↥Q := ⟨_,typeB z⟩
  have uniqA : Function.Injective fA := fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) (distinct (congrArg Subtype.val h)))
  have uniqB : Function.Injective fB := fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) (distinct (congrArg Subtype.val h)))
  have ca := Fintype.card_le_of_injective _ uniqA
  have cb := Fintype.card_le_of_injective _ uniqB
  have joined (z : ↥U) : tag z∈C∪Q := by
    rcases Finset.mem_union.mp z.property with ha|hb
    · exact Finset.mem_union_left _ (typeA ⟨z.val,ha⟩)
    · exact Finset.mem_union_right _ (typeB ⟨z.val,hb⟩)
  let both (z : ↥U) : ↥(C∪Q) := ⟨_,joined z⟩
  have all := Fintype.card_le_of_injective both (fun _ _ h => distinct (congrArg Subtype.val h))
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ hA hB => by
    have t := (Finset.mem_filter.mp hA).2
    have u := (Finset.mem_filter.mp hB).2
    omega)
  simp only [Fintype.card_coe,U,Finset.card_union_of_disjoint dis] at ca cb all
  have union : C∪Q=Finset.univ.filter (fun j : Site => ((eligible m a b c).1 ||| (eligible m a b c).2).testBit j.val=true) := by
    ext j; simp [C,Q,Nat.testBit_or]
  rw [union] at all
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,PlaneMaskCounts.card]
  exact ⟨⟨ca,cb⟩,all⟩

#print axioms admits_blocks
end
end OccupiedSites50

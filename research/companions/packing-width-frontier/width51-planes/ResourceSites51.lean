import AvailableSites51

namespace ResourceSites51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51
open PlaceMaskModel (Site slots)
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open PlaneWords49 (points)
open AvailableSites51 (sites permits Price)
open PlaneOccupancy51 (large quinticSite)
open LocalPlane51 (Across)

private theorem site_name (j : Fin 6) : slots (quinticSite j)=.inr (.inr j) := by fin_cases j <;> rfl

theorem necessary {m a b c : Nat} (deg : m=5 ∨ m=6) {code : Full 51 87}
    (assign : Assignment code) (J : Finset (BoundaryBlocks.Block code)) (sub : J⊆assign.pool)
    (all : Realizes J (counts assign.pool : Profile 16)) (v : Space→ₗ[F] D m) (inj : Function.Injective v)
    (listed : ∀ t : Space,t≠0 ↔ word (v t)∈points a b c)
    (unique : ∀ b∈assign.pool,∀ s t : Slot,factor (place s) b.val → factor (place t) b.val → s=t)
    (pick : Slot→BoundaryBlocks.Block code) (pi : Function.Injective pick)
    (hp : ∀ j,pick j∈assign.pool ∧ factor (place j) (pick j).val)
    (dim : ∀ i : ↥J,wt i.val.val≤m →
      3-(wt i.val.val-fee code i.val.val)≤finrank F ((multiples m i.val.val).comap v))
    (no7 : Across v → ∀ j : Fin 6,wt (pick (.inr (.inr j))).val≠7) :
    AvailableSites51.Fits m a b c (counts assign.pool (0:Fin 16)) (counts assign.pool (1:Fin 16))
      (total (counts assign.pool) large) := by
  classical
  let hyp := Boundary51.boundary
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
  choose tag used using hit
  have apart (x y : BoundaryBlocks.Block code) (ne : x≠y) : Apart x.val y.val :=
    separate code hyp (by rw [finrank_fin_fun]) (by decide) x.property y.property (fun eq => ne (Subtype.ext eq))
  have distinct : Function.Injective tag := by
    intro i j eq
    by_contra ne
    have al := apart i.val j.val (fun e => ne (Subtype.ext e))
    exact (Nat.ne_of_gt (place_positive (slots (tag i)))) (both_zero al (used i) (eq.symm ▸ used j))
  let five (z : ↥U) : Bool := decide (wt z.val.val=5)
  have size (z : ↥U) : wt z.val.val=(if five z then 5 else 3) := by
    rcases (parts z).2 with h|h <;> simp [five,h]
  have witness (z : ↥U) (flag : Bool) (q : flag=true ↔ factor Q z.val.val) :
      ExactSite51.available m (if five z then 5 else 3) a b c flag (tag z)=true := by
    rw [←size]
    have sz := (parts z).2
    apply ExactSite51.witness (by omega) sz rfl _ (used z) (unique _ (sub (parts z).1)) v inj listed _ flag q
    have h := dim ⟨z.val,(parts z).1⟩ (by change wt z.val.val≤m; omega)
    have feeEq := z.val.property.1.2.2
    change 3-(wt z.val.val-fee code z.val.val)≤finrank F ((multiples m z.val.val).comap v) at h
    omega
  let Y (j : Fin 6) := pick (.inr (.inr j))
  have qmark (j : Fin 6) : factor (H j) (Y j).val := (hp _).2
  have qset : ∃ e : AvailableSites51.Exception,
      (∀ z : ↥U,permits m a b c e (five z) (tag z)=true) ∧
      (e.isNone=false → ∀ j : Fin 6,wt (Y j).val≠7) := by
    by_cases any : ∃ z : ↥U,factor Q z.val.val
    · obtain ⟨z,qz⟩ := any
      refine ⟨some (five z,tag z),?_,?_⟩
      · intro y
        by_cases eq : y=z
        · subst y; simpa [permits] using witness z true (by simp [qz])
        · have notQ : ¬factor Q y.val.val := fun h =>
            (by have := both_zero (apart y.val z.val (fun e => eq (Subtype.ext e))) h qz; simpa using this)
          have nt : tag y≠tag z := fun h => eq (distinct h)
          simpa [permits,nt] using witness y false (by simp [notQ])
      · intro _ j w
        have ne : Y j≠z.val := by intro eq; rw [eq] at w; have := (parts z).2; omega
        have q7 := QuinticSlots50.septic w j (qmark j) (unique _ (hp _).1)
        simpa using both_zero (apart (Y j) z.val ne) q7 qz
    · refine ⟨none,?_,by simp⟩
      intro z
      have no : ¬factor Q z.val.val := fun h => any ⟨z,h⟩
      simpa [permits] using witness z false (by simp [no])
  obtain ⟨e,ok,occupied⟩ := qset
  refine ⟨e,?_⟩
  let C := sites m a b c e false
  let Qs := sites m a b c e true
  have typeA (z : ↥A) : tag ⟨z.val,Finset.mem_union_left _ z.property⟩∈C := by
    let u : ↥U := ⟨z.val,Finset.mem_union_left _ z.property⟩
    have w : wt u.val.val=3 := (Finset.mem_filter.mp z.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [u,five,w] using ok u⟩
  have typeB (z : ↥B) : tag ⟨z.val,Finset.mem_union_right _ z.property⟩∈Qs := by
    let u : ↥U := ⟨z.val,Finset.mem_union_right _ z.property⟩
    have w : wt u.val.val=5 := (Finset.mem_filter.mp z.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [u,five,w] using ok u⟩
  let fA (z : ↥A) : ↥C := ⟨_,typeA z⟩
  let fB (z : ↥B) : ↥Qs := ⟨_,typeB z⟩
  have uniqA : Function.Injective fA := fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) (distinct (congrArg Subtype.val h)))
  have uniqB : Function.Injective fB := fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) (distinct (congrArg Subtype.val h)))
  have ca := Fintype.card_le_of_injective _ uniqA
  have cb := Fintype.card_le_of_injective _ uniqB
  have joined (z : ↥U) : tag z∈C∪Qs := by
    rcases Finset.mem_union.mp z.property with ha|hb
    · exact Finset.mem_union_left _ (typeA ⟨z.val,ha⟩)
    · exact Finset.mem_union_right _ (typeB ⟨z.val,hb⟩)
  let both (z : ↥U) : ↥(C∪Qs) := ⟨_,joined z⟩
  have union := Fintype.card_le_of_injective both (fun _ _ h => distinct (congrArg Subtype.val h))
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ hA hB => by
    have t := (Finset.mem_filter.mp hA).2; have u := (Finset.mem_filter.mp hB).2; omega)
  simp only [Fintype.card_coe,U,Finset.card_union_of_disjoint dis] at ca cb union
  let S := Finset.univ.filter fun j : Fin 6 => wt (Y j).val=5
  have inB (j : Fin 6) (h : j∈S) : Y j∈B := by
    have w : wt (Y j).val=5 := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨PlaneOccupancy51.quintic_members sub all (hp _).1 w,w⟩
  have yi : Function.Injective Y := fun _ _ eq => Sum.inr.inj (Sum.inr.inj (pi eq))
  have inQs (j : Fin 6) (h : j∈S) : quinticSite j∈Qs := by
    let z : ↥B := ⟨Y j,inB j h⟩
    let u : ↥U := ⟨z.val,Finset.mem_union_right _ z.property⟩
    have real := used u
    have name : slots (quinticSite j)=.inr (.inr j) := site_name j
    have eq := unique (Y j) (hp _).1 (slots (tag u)) (.inr (.inr j)) real (qmark j)
    have ident : tag u=quinticSite j := PlaceMaskModel.inj (eq.trans name.symm)
    rw [←ident]; exact typeB z
  have sizeB := Finset.card_le_card (show S.image Y⊆B by
    rintro _ h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h; exact inB j hj)
  rw [Finset.card_image_of_injective _ yi] at sizeB
  have sizeQ := Finset.card_le_card (show S.image quinticSite⊆Qs.filter (fun j => 5≤j.val) by
    rintro _ h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨inQs j hj,by simp [quinticSite]⟩)
  have qi : Function.Injective quinticSite := by
    intro i j eq; apply Fin.ext; have := congrArg Fin.val eq; simp [quinticSite] at this; exact this
  rw [Finset.card_image_of_injective _ qi] at sizeQ
  let big := total (counts assign.pool) large
  let extra := if e.isNone && !decide (PlaneResidues51.Covers m a b c) then 1 else 0
  have cost : 6≤S.card+big+extra := by
    by_cases whole : PlaneResidues51.Covers m a b c
    · have on := PlaneResidues51.covers (by omega) whole v inj listed
      have slots := LocalPlane51.quintic_slots assign pick pi hp (no7 on)
      simpa only [extra,whole,decide_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false,Nat.add_zero] using slots
    · cases flag : e.isNone with
      | false =>
        have slots := LocalPlane51.quintic_slots assign pick pi hp (occupied flag)
        simpa only [extra,flag,Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero] using slots
      | true =>
        have slots := QuinticSlots51.occupied hyp assign unique pick pi hp
        rw [PlaneOccupancy51.large_count hyp] at slots
        change 6≤S.card+1+big at slots
        simp only [extra,flag,whole,decide_false,Bool.not_false,Bool.true_and,ite_true]
        omega
  have na : A.card=counts assign.pool (0 : Fin 16) := all.numbers (0 : Fin 16)
  have nb : B.card=counts assign.pool (1 : Fin 16) := all.numbers (1 : Fin 16)
  change counts assign.pool (0:Fin 16)≤C.card ∧ counts assign.pool (1:Fin 16)≤Qs.card ∧
    counts assign.pool (0:Fin 16)+counts assign.pool (1:Fin 16)≤(C∪Qs).card ∧
    6≤min (counts assign.pool (1:Fin 16)) (Qs.filter fun j => 5≤j.val).card+big+extra
  rw [←na,←nb]
  exact ⟨ca,cb,union,by omega⟩

#print axioms necessary
end
end ResourceSites51

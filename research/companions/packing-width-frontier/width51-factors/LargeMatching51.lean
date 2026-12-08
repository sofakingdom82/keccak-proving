import LargeAssignment51

namespace LargeMatching51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors

open LargeAssignment51

/-- After charging one extra reader to the exceptional clean block, every
rational, cubic and quintic place must occur in its own assigned block. -/
theorem matching (p : Model) :
    (∀ b∈p.a.pool,∀ i j : Slot,factor (place i) b.val → factor (place j) b.val → i=j) ∧
    (∃ pick : Slot→BoundaryBlocks.Block p.c,Function.Injective pick ∧ ∀ i,pick i∈p.a.pool ∧ factor (place i) (pick i).val) := by
  classical
  let hyp := Boundary51.boundary
  let a := p.a
  let price : Profile 16 := fun i => i.val+1
  let marked (b : BoundaryBlocks.Block p.c) := ∃ j,factor (place j) b.val
  let M := a.pool.filter marked
  have tight : total (counts a.pool) price=39 := by
    rcases p.key with ⟨_,row,_⟩|⟨_,row,_⟩ <;> change total (counts p.a.pool) price=39 <;> rw [row] <;> decide
  have per (b : BoundaryBlocks.Block p.c) (hb : b∈a.pool) : (a.readers b).card≤
      (allowance price (wt b.val)+mark (marked b))+(if b=p.b then 1 else 0) := by
    have cap := BoundaryReaders.price p.c p.id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    rcases weights hyp b with w|⟨i,w⟩
    · have hit : marked b := lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (marked b)=1 by simp [mark,hit]]; omega
    · rw [w,at_weight]
      have deg : wt b.val=2*i.val+3 := w
      by_cases eq : b=p.b
      · rw [if_pos eq]; dsimp [price]; omega
      rw [if_neg eq,add_zero]
      by_cases hit : marked b
      · rw [show mark (marked b)=1 by simp [mark,hit]]; dsimp [price]; omega
      have clear : Clear b.val := fun j h => hit ⟨j,h⟩
      have low := LargeAssignment51.others p b hb eq
      have localBound : (a.readers b).card ≤ i.val+1 := by
        by_contra! many
        exact CleanLocalCapacity.exclude b.val (i.val+2) clear (by omega) (by omega)
          (BoundaryReaders.residue p.c p.id b clear _ (a.uses b) _ (by omega))
      dsimp [price]; omega
  have sum := Finset.sum_le_sum per
  rw [←a.covers,Finset.sum_add_distrib,Finset.sum_add_distrib,sum_allowance,mark_sum] at sum
  have extra : (∑ b∈a.pool,if b=p.b then 1 else 0)=1 := by simp [a,p.hb]
  change 51≤total (counts a.pool) price+M.card+_ at sum
  rw [extra,tight] at sum
  have hit (b : ↥M) : ∃ j,factor (place j) b.val.val := (Finset.mem_filter.mp b.property).2
  have bound := BoundarySlots.slots hyp (by decide) M place place_positive (fun b hb => hit ⟨b,hb⟩)
  have same : Fintype.card ↥M=Fintype.card Slot := by
    simp only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at bound ⊢
    omega
  have apart : Pairwise fun x y : ↥M => Apart x.val.val y.val.val := fun x y ne =>
    separate p.c hyp (by rw [finrank_fin_fun]) (by decide) x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  obtain ⟨e,agrees⟩ := SaturatedPlaces.matching (fun x : ↥M => x.val.val) apart place place_positive hit same
  constructor
  · intro b hb i j hi hj
    let x : ↥M := ⟨b,Finset.mem_filter.mpr ⟨hb,⟨i,hi⟩⟩⟩
    exact e.injective (((agrees i x).mp hi).trans ((agrees j x).mp hj).symm)
  · exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
      fun i => ⟨(Finset.mem_filter.mp (e i).property).1,(agrees i (e i)).mpr rfl⟩⟩

#print axioms matching
end
end LargeMatching51

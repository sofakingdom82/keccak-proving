import QuinticSlots50
import Rows50
import Boundary50

namespace SaturatedSeptic50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders50 NonicFactors


/-- Every marked septic uses its full four-reader allowance when all eleven
small places are needed to reach fifty readers. -/
theorem four {c : Full 50 85} (hyp : Hyp 50 85) (id : c.bits=LinearMap.id) (a : Assignment c)
    (low : ∀ b∈a.pool,wt b.val≤21) (tight : total (counts a.pool) (fun i : Fin 15 => i.val+1)=39)
    (b : BoundaryBlocks.Block c) (hb : b∈a.pool) (w : wt b.val=7) (hit : ∃ i,factor (place i) b.val) :
    (a.readers b).card=4 := by
  classical
  let p : Profile 15 := fun i => i.val+1
  let marked (b : BoundaryBlocks.Block c) := ∃ j,factor (place j) b.val
  let M := a.pool.filter marked
  have per (b : BoundaryBlocks.Block c) (hb : b∈a.pool) :
      (a.readers b).card≤allowance p (wt b.val)+mark (marked b) := by
    have limit := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    obtain w|⟨i,w⟩ := weights hyp b
    · have h : marked b := lowSlot b.val (Or.inl w)
      simp only [w,at_one,mark,if_pos h]; omega
    · rw [w,at_weight]
      have deg : wt b.val=2*i.val+3 := w
      by_cases hit : marked b
      · simp only [mark,if_pos hit,p]; omega
      · have clear : Clear b.val := fun j h => hit ⟨j,h⟩
        have cost : (a.readers b).card ≤ i.val+1 := by
          by_contra! many
          exact CleanLocalCapacity.exclude b.val (i.val+2) clear (low b hb) (by omega)
            (BoundaryReaders.residue c id b clear _ (a.uses b) _ (by omega))
        dsimp [p]; omega
  let cost (t : BoundaryBlocks.Block c) := allowance p (wt t.val)+mark (marked t)
  have part (t) (ht : t∈a.pool) : (a.readers t).card≤cost t := per t ht
  have cardCap := BoundarySlots.slots hyp (by decide) M place place_positive (fun t ht => (Finset.mem_filter.mp ht).2)
  have count : M.card≤11 := by simpa only [Slot,Fintype.card_sum,Fintype.card_fin] using cardCap
  have budget : (∑ t∈a.pool,cost t)≤50 := by
    change (∑ t∈a.pool,(allowance p (wt t.val)+mark (marked t)))≤50
    rw [Finset.sum_add_distrib,sum_allowance,mark_sum]
    change total (counts a.pool) (fun i : Fin 15 => i.val+1)+M.card≤50
    omega
  have same : (a.readers b).card=cost b := by
    by_contra ne
    have strict := lt_of_le_of_ne (part _ hb) ne
    have lt := Finset.sum_lt_sum part ⟨b,hb,strict⟩
    have covers := a.covers
    omega
  have cost7 : cost b=4 := by
    change allowance p (wt b.val)+mark (marked b)=4
    rw [show wt b.val=CountProfiles.weight (2 : Fin 15) from w,at_weight,show mark (marked b)=1 by exact if_pos (show marked b from hit)]
    rfl
  exact same.trans cost7

theorem exists_mark {c : Full 50 85} (a : Assignment c) (row : counts a.pool=ProfileReduction50.retained 0)
    (pick : Slot→BoundaryBlocks.Block c) (inj : Function.Injective pick)
    (hp : ∀ i,pick i∈a.pool ∧ factor (place i) (pick i).val) :
    ∃ j : Fin 6,wt (pick (.inr (.inr j))).val=7 := by
  classical
  let B (j : Fin 6) := pick (.inr (.inr j))
  have bi : Function.Injective B := fun _ _ eq => Sum.inr.inj (Sum.inr.inj (inj eq))
  by_contra! none
  let I := (Finset.univ : Finset (Fin 6)).image B
  have cover : I ⊆ classSet c a.pool 5 ∪ classSet c a.pool 9 := by
    rintro _ hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have h := hp (.inr (.inr j))
    have paid := factor_wt h.2
    change wt (H j)≤wt (B j).val at paid
    rw [wH] at paid
    obtain one|⟨i,wi⟩ := weights Boundary50.boundary (B j)
    · omega
    · have positive := positive_count a h.1 i wi
      rw [row] at positive
      have options : ∀ i : Fin 15,0<ProfileReduction50.retained 0 i → weight i=5 ∨ weight i=7 ∨ weight i=9 := by decide +kernel
      rcases options i positive with w|w|w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1,wi.trans w⟩)
      · exact (none j (wi.trans w)).elim
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1,wi.trans w⟩)
  have size := Finset.card_le_card cover
  have both := Finset.card_union_le (classSet c a.pool 5) (classSet c a.pool 9)
  have five : (classSet c a.pool 5).card=4 := congrFun row (1 : Fin 15)
  have nine : (classSet c a.pool 9).card=1 := congrFun row (3 : Fin 15)
  have six : I.card=6 := by simp [I,Finset.card_image_of_injective _ bi]
  omega

#print axioms four
#print axioms exists_mark
end
end SaturatedSeptic50

import QuinticSlots51
import Rows51
import Boundary51

namespace SaturatedSeptic51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors


/-- Every marked septic uses its full four-reader allowance when all eleven
small places are needed to reach 51 readers. -/
theorem four {c : Full 51 87} (hyp : Hyp 51 87) (id : c.bits=LinearMap.id) (a : Assignment c)
    (low : ∀ b∈a.pool,wt b.val≤21) (tight : total (counts a.pool) (fun i : Fin 16 => i.val+1)=40)
    (b : BoundaryBlocks.Block c) (hb : b∈a.pool) (w : wt b.val=7) (hit : ∃ i,factor (place i) b.val) :
    (a.readers b).card=4 := by
  classical
  let p : Profile 16 := fun i => i.val+1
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
  have budget : (∑ t∈a.pool,cost t)≤51 := by
    change (∑ t∈a.pool,(allowance p (wt t.val)+mark (marked t)))≤51
    rw [Finset.sum_add_distrib,sum_allowance,mark_sum]
    change total (counts a.pool) (fun i : Fin 16 => i.val+1)+M.card≤51
    omega
  have same : (a.readers b).card=cost b := by
    by_contra ne
    have strict := lt_of_le_of_ne (part _ hb) ne
    have lt := Finset.sum_lt_sum part ⟨b,hb,strict⟩
    have covers := a.covers
    omega
  have cost7 : cost b=4 := by
    change allowance p (wt b.val)+mark (marked b)=4
    rw [show wt b.val=CountProfiles.weight (2 : Fin 16) from w,at_weight,show mark (marked b)=1 by exact if_pos (show marked b from hit)]
    rfl
  exact same.trans cost7

#print axioms four
end
end SaturatedSeptic51

import ManyBlockPlane
import ReaderCharges51
import SaturatedPlaces

namespace MarkedPlane51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors

/-- Equality of the eleven-place budget allows at most one rational, cubic or
quintic place in each block, even when a place appears with multiplicity. -/
theorem matching {c : Full 51 87} (hyp : Hyp 51 87) (id : c.bits=LinearMap.id) (a : Assignment c)
    (low : ∀ b∈a.pool,wt b.val≤21) (tight : total (counts a.pool) (fun i : Fin 16 => i.val+1)=40) :
    (∀ b∈a.pool,∀ i j : Slot,factor (place i) b.val → factor (place j) b.val → i=j) ∧
    (∃ pick : Slot→BoundaryBlocks.Block c,Function.Injective pick ∧ ∀ i,pick i∈a.pool ∧ factor (place i) (pick i).val) := by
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
  have total := Finset.sum_le_sum per
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at total
  change 51≤CountProfiles.total (counts a.pool) (fun i : Fin 16 => i.val+1)+M.card at total
  rw [tight] at total
  have hit (b : ↥M) : ∃ j,factor (place j) b.val.val := (Finset.mem_filter.mp b.property).2
  have bound := BoundarySlots.slots hyp (by decide) M place place_positive (fun b hb => hit ⟨b,hb⟩)
  have same : Fintype.card ↥M=Fintype.card Slot := by
    simp only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at bound ⊢
    omega
  have apart : Pairwise fun x y : ↥M => Apart x.val.val y.val.val := fun x y ne =>
    separate c hyp (by rw [finrank_fin_fun]) (by decide) x.val.property y.val.property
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
end MarkedPlane51

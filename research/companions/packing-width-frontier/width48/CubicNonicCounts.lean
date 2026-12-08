import SaturatedPlaces

namespace CubicNonicCounts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots NonicFactors NineQuintics
variable {c : Full 48 81}

def Marked (b : BoundaryBlocks.Block c) := ∃ j,factor (place j) b.val

theorem full (hyp : Hyp 48 81) (id : c.bits=LinearMap.id) (I : Finset (BoundaryBlocks.Block c))
    (bits : BoundaryBlocks.Block c→Finset (Fin 48)) (covers : 48=∑ b∈I,(bits b).card)
    (use : ∀ b,∀ i∈bits b,Uses c i b)
    (shape : ∀ b∈I,wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9)
    (three : (classSet c I 3).card=1) (five : (classSet c I 5).card=4)
    (seven : (classSet c I 7).card=8) (nine : (classSet c I 9).card=1) :
    ∃ M : Finset (BoundaryBlocks.Block c), M⊆I ∧
      ∃ e : Slot ≃ ↥M,∀ j b,factor (place j) b.val.val ↔ e j=b := by
  classical
  let M := I.filter Marked
  have per (b : BoundaryBlocks.Block c) (hb : b∈I) :
      (bits b).card≤mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+mark (Marked b) := by
    have cap := BoundaryReaders.price c id b (bits b) (use b)
    have fee := b.property.1.2.2
    by_cases hit : Marked b
    · rcases shape b hb with w|w|w|w|w <;> simp [mark,w,hit] <;> omega
    have clear : Clear b.val := fun j h => hit ⟨j,h⟩
    rcases shape b hb with w|w|w|w|w
    · exact (hit (lowSlot b.val (Or.inl w))).elim
    · exact (hit (lowSlot b.val (Or.inr (Or.inl w)))).elim
    · exact (hit (lowSlot b.val (Or.inr (Or.inr w)))).elim
    · have le : (bits b).card≤3 := by
        by_contra! many
        exact Width53.no_seven w clear (BoundaryReaders.residue c id b clear _ (use b) 4 (by omega))
      simpa [mark,w,hit] using le
    · have le : (bits b).card≤4 := by
        by_contra! many
        exact Width53.no_nine w clear (BoundaryReaders.residue c id b clear _ (use b) 5 (by omega))
      simpa [mark,w,hit] using le
  have charged := Finset.sum_le_sum per
  rw [←covers] at charged
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at charged
  change 48≤(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+
    4*(classSet c I 9).card+M.card at charged
  have every (b : ↥M) : ∃ j,factor (place j) b.val.val := (Finset.mem_filter.mp b.property).2
  have bound := BoundarySlots.slots hyp (by decide) M place place_positive (fun b hb => every ⟨b,hb⟩)
  have total : Fintype.card ↥M=Fintype.card Slot := by
    simp only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at bound ⊢
    omega
  have apart : Pairwise fun x y : ↥M => Apart x.val.val y.val.val := by
    intro x y ne
    exact separate c hyp (by rw [finrank_fin_fun]) (by decide) x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  exact ⟨M,Finset.filter_subset _ _,SaturatedPlaces.matching _ apart place place_positive every total⟩

#print axioms full
end
end CubicNonicCounts

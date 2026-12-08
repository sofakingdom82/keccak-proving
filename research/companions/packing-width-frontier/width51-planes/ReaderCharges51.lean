import AssignedReaders51
import CriticalDegree23
import FullDegree25
import CleanPlaces51

namespace ReaderCharges51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open NonicFactors (Clear)
open AssignedReaders51
variable {c : Full 51 87}

def price (i : Fin 16) : ℕ := i.val+1+if 14 ≤ i.val then 1 else 0

theorem bound (hyp : Hyp 51 87) (a : Assignment c) (id : c.bits=LinearMap.id) :
    51≤total (counts a.pool) price+11 := by
  classical
  have paid := budget hyp a place place_positive price (by
    intro b hb
    have readCap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee_eq := b.property.1.2.2
    rcases weights hyp b with w|⟨i,w⟩
    · have marked := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,marked]]
      omega
    · rw [w,at_weight]
      have spec : wt b.val=2*i.val+3 := by unfold weight at w; omega
      rcases Classical.em (Clear b.val) with clear|marked
      · by_cases small : wt b.val≤21
        · have cap : (a.readers b).card<fee c b.val := by
            by_contra! many
            exact CleanLocalCapacity.exclude b.val _ clear small (by omega)
              (BoundaryReaders.residue c id b clear _ (a.uses b) _ many)
          unfold price; omega
        · by_cases mid : wt b.val=23
          · have cap : (a.readers b).card≤11 := by
              by_contra! many
              exact CriticalDegree23.exclude b.val clear mid (BoundaryReaders.residue c id b clear _ (a.uses b) 12 many)
            unfold price; omega
          by_cases large : wt b.val=25
          · have cap : (a.readers b).card≤12 := by
              by_contra! many
              exact FullDegree25.exclude clear large (BoundaryReaders.residue c id b clear _ (a.uses b) 13 (by omega))
            unfold price; omega
          · by_cases e27 : wt b.val=27
            · have cap : (a.readers b).card≤13 := by
                by_contra! many
                exact CleanPlaces50.degree27 clear e27 (BoundaryReaders.residue c id b clear _ (a.uses b) 14 (by omega))
              unfold price; omega
            by_cases e29 : wt b.val=29
            · have cap : (a.readers b).card≤14 := by
                by_contra! many
                exact CleanPlaces51.degree29 clear e29 (BoundaryReaders.residue c id b clear _ (a.uses b) 15 (by omega))
              unfold price; omega
            have idx := i.isLt
            have last : 14 ≤ i.val := by omega
            simp [price,last]; omega
      · have hit : ∃ j,factor (place j) b.val := by unfold Clear at marked; push Not at marked; exact marked
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        unfold price; omega)
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin] using paid

#print axioms bound
end
end ReaderCharges51

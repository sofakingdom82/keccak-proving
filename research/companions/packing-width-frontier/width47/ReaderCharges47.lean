import AssignedReaders47
import CriticalDegree23
import CriticalDegree25

namespace ReaderCharges47
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open NonicFactors (Clear)
open AssignedReaders47
variable {c : Full 47 79}

/-- A clean weight-25 block may cost one extra reader only while fewer than ten
weight-five blocks are known. All small-place bonuses share eleven places. -/
def price (ten : Bool) (i : Fin 12) : ℕ := i.val+1+if !ten && i.val==11 then 1 else 0

theorem bound (a : Assignment c) (id : c.bits=LinearMap.id) (ten : Bool)
    (ten_count : ten=true → (classSet c a.pool 5).card=10) :
    47≤total (counts a.pool) (price ten)+11 := by
  classical
  have paid := budget a place place_positive (price ten) (by
    intro b hb
    have readCap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee_eq := b.property.1.2.2
    rcases weights b with w|⟨i,w⟩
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
          have large : wt b.val=25 := by have idx := i.isLt; omega
          by_cases use : ten=true
          · have cap : (a.readers b).card≤12 := by
              by_contra! many
              apply CriticalDegree25.exclude b.val clear large _ (BoundaryReaders.residue c id b clear _ (a.uses b) 13 many)
              intro q dv two
              have nq : q≠0 := fun eq => b.val.nz (by simpa [eq] using dv)
              have clean := (NonicFactors.clean clear).2
              have irr := NonicFactors.irr nq (Or.inl two) (fun t h => clean t (h.trans dv))
              have eq := UndecicCapacity.quadratic_eq irr two
              exact TenQuintics23.free_quadratic Boundary47.boundary (by decide) a.pool (ten_count use) b (by omega) (eq ▸ dv)
            simp [price,use]; omega
          · have last : i.val=11 := by omega
            simp [price,Bool.eq_false_of_not_eq_true use,last]; omega
      · have hit : ∃ j,factor (place j) b.val := by unfold Clear at marked; push_neg at marked; exact marked
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        unfold price; omega)
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin] using paid

theorem ten_quintics (a : Assignment c) (id : c.bits=LinearMap.id)
    (eq : counts a.pool=(![0,10,1,0,0,0,0,0,0,0,0,1] : Profile 12)) : False := by
  have ten : (classSet c a.pool 5).card=10 := congrFun eq (1:Fin 12)
  have h := bound a id true (fun _ => ten)
  rw [eq] at h
  exact (by decide +kernel : ¬(47≤total (![0,10,1,0,0,0,0,0,0,0,0,1] : Profile 12) (price true)+11)) h

#print axioms ten_quintics
end
end ReaderCharges47

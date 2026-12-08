import ReaderCharges51
import CleanPlaces51

namespace ExceptionalRows51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors

def Shape (c : Full 51 87) (a : Assignment c) (w k : ℕ) := ∃ b∈a.pool,
  wt b.val=w ∧ Clear b.val ∧ NonicResidual.Residue k b.val.p ∧
  ((classSet c a.pool 5).card=10 → ∀ q : P,q∣b.val.p → q.natDegree≠2)

theorem alternative {c : Full 51 87} (hyp : Hyp 51 87) (id : c.bits=LinearMap.id) (a : Assignment c) :
    51≤total (counts a.pool) (fun i : Fin 16 => i.val+1)+11 ∨ Shape c a 31 16 ∨ Shape c a 33 17 := by
  classical
  by_contra! none
  let p : Profile 16 := fun i => i.val+1
  have paid := budget hyp a place place_positive p (by
    intro b hb
    have limit := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    obtain w|⟨i,w⟩ := weights hyp b
    · have marked := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,marked]]
      omega
    · rw [w,at_weight]
      have ds : wt b.val=2*i.val+3 := w
      by_cases clear : Clear b.val
      · by_cases enough : (a.readers b).card ≤ i.val+1
        · dsimp [p]; omega
        exfalso
        have full := BoundaryReaders.residue c id b clear _ (a.uses b) (i.val+2) (by omega)
        have no2 (ten : (classSet c a.pool 5).card=10) (q : P) (dv : q∣b.val.p) (two : q.natDegree=2) : False := by
          have nq : q≠0 := fun eq => b.val.nz (by simpa [eq] using dv)
          have irr := NonicFactors.irr nq (Or.inl two) (fun t h => (NonicFactors.clean clear).2 t (h.trans dv))
          have eq := UndecicCapacity.quadratic_eq irr two
          by_cases quint : wt b.val=5
          · obtain ⟨j,atPlace⟩ := BoundarySlots.lowSlot b.val (Or.inr (Or.inr quint))
            exact clear j atPlace
          exact TenQuintics23.free_quadratic hyp (by decide) a.pool ten b quint (eq ▸ dv)
        by_cases small : wt b.val≤21
        · exact CleanLocalCapacity.exclude b.val _ clear small (by omega) full
        have upper := i.isLt
        rcases (show i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 by omega) with h|h|h|h|h|h
        · rw [h] at full; exact CriticalDegree23.exclude b.val clear (by omega) full
        · rw [h] at full; exact FullDegree25.exclude clear (by omega) full
        · rw [h] at full; exact CleanPlaces50.degree27 clear (by omega) full
        · rw [h] at full; exact CleanPlaces51.degree29 clear (by omega) full
        · rw [h] at full; exact none.2.1 ⟨b,hb,by omega,clear,full,no2⟩
        · rw [h] at full; exact none.2.2 ⟨b,hb,by omega,clear,full,no2⟩
      · have marked : ∃ j,factor (place j) b.val := by unfold Clear at clear; push Not at clear; exact clear
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,marked]]
        dsimp [p]; omega)
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at paid
  change 51≤total (counts a.pool) (fun i : Fin 16 => i.val+1)+11 at paid
  exact (Nat.not_lt_of_ge paid) none.1

#print axioms alternative
end
end ExceptionalRows51

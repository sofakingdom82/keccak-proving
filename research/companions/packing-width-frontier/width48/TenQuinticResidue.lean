import ProfileReduction48

namespace TenQuinticResidue
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders48 NonicFactors

theorem required {c : Full 48 81} (hyp : Hyp 48 81) (id : c.bits=LinearMap.id) (a : Assignment c) :
    ∃ z : Divisor,
    wt z=27 ∧ Clear z ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 14 z.p := by
  classical
  have row := ProfileReduction48.remaining hyp id a
  have ten : (classSet c a.pool 5).card=10 := congrFun row (1:Fin 13)
  by_contra no
  let price : Profile 13 := fun i => i.val+1
  have paid := budget hyp a place place_positive price (by
    intro b hb
    have readCap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    obtain w|⟨i,w⟩ := weights hyp b
    · have marked := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,marked]]
      omega
    · rw [w,at_weight]
      have spec : wt b.val=2*i.val+3 := w
      by_cases clear : Clear b.val
      · have positive := positive_count a hb i w
        rw [row] at positive
        have choices : ∀ j : Fin 13,0<ProfileReduction48.ten j → j.val=1 ∨ j.val=2 ∨ j.val=12 := by decide +kernel
        rcases choices i positive with five|seven|big
        · obtain ⟨j,h⟩ := BoundarySlots.lowSlot b.val (Or.inr (Or.inr (by omega)))
          exact (clear j h).elim
        · have cap : (a.readers b).card≤3 := by
            by_contra! many
            exact Width53.no_seven (by omega) clear (BoundaryReaders.residue c id b clear _ (a.uses b) 4 (by omega))
          dsimp [price]; omega
        · have no2 (q : P) (dv : q∣b.val.p) (two : q.natDegree=2) : False := by
            have nq : q≠0 := fun eq => b.val.nz (by simpa [eq] using dv)
            have irr := NonicFactors.irr nq (Or.inl two) (fun t h => (NonicFactors.clean clear).2 t (h.trans dv))
            have eq := UndecicCapacity.quadratic_eq irr two
            exact TenQuintics23.free_quadratic hyp (by decide) a.pool ten b (by omega) (eq ▸ dv)
          have cap : (a.readers b).card≤13 := by
            by_contra! many
            exact no ⟨b.val,by omega,clear,no2,BoundaryReaders.residue c id b clear _ (a.uses b) 14 (by omega)⟩
          dsimp [price]; omega
      · have hit : ∃ j,factor (place j) b.val := by unfold Clear at clear; push Not at clear; exact clear
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        dsimp [price]; omega)
  rw [row] at paid
  exact (by decide +kernel : ¬(48≤total ProfileReduction48.ten (fun i => i.val+1)+11)) paid

#print axioms required
end
end TenQuinticResidue

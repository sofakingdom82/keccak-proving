import OriginalWidth50

namespace CleanPlaces51
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem degree29 {z : Divisor} (cl : Clear z) (w : wt z=29) : ¬NonicResidual.Residue 15 z.p := by
  intro p
  by_cases quad : ∃ q : P,q∣z.p ∧ q.natDegree=2
  · have f := RemainingFields50.five cl (Or.inl w) (fun _ => quad) (by omega) (by omega) p
    exact FiveResidues50.exclude (Or.inl w) f (by omega) p
  exact CleanPlaces50.degree29 cl w (fun q h d => quad ⟨q,h,d⟩) p

theorem degree31 {z : Divisor} (cl : Clear z) (w : wt z=31) (no : ∀ q : P,q∣z.p → q.natDegree≠2) :
    ¬NonicResidual.Residue 16 z.p := by
  intro p
  have f := RemainingFields50.five cl (Or.inr w) (by omega) (fun _ => no) (by omega) p
  exact FiveResidues50.exclude (Or.inr w) f (by omega) p

#print axioms degree29
#print axioms degree31
end CleanPlaces51

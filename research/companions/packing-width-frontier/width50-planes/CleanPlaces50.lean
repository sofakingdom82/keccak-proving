import FivePlaceResidue

namespace CleanPlaces50
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem degree27 {z : Divisor} (cl : Clear z) (deg : wt z=27) : ¬NonicResidual.Residue 14 z.p := by
  intro pack
  have h := FivePlaceShape.required cl (Or.inl deg) (by omega) (by omega) pack
  rw [deg] at h
  exact FivePlaceResidue.exclude (a:=1) (Or.inl rfl) h rfl pack

theorem degree29 {z : Divisor} (cl : Clear z) (deg : wt z=29) (no2 : ∀ q : P,q∣z.p → q.natDegree≠2) :
    ¬NonicResidual.Residue 15 z.p := by
  intro pack
  have h := FivePlaceShape.required cl (Or.inr deg) (fun _ => no2) (by omega) pack
  rw [deg] at h
  exact FivePlaceResidue.exclude (a:=2) (Or.inr rfl) h rfl pack

#print axioms degree27
#print axioms degree29
end CleanPlaces50

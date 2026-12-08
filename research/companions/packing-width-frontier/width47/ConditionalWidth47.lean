import Width47Classification
import Profiles47

namespace ConditionalWidth47
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders47

theorem absent : ¬Pack 47 80 := by
  intro pack
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=47) (n:=79) pack
  obtain ⟨a⟩ := exists_assignment id
  have count := ReaderCharges47.bound a id false (by intro impossible; cases impossible)
  have eq : ReaderCharges47.price false=(![1,2,3,4,5,6,7,8,9,10,11,13] : Profile 12) := by
    funext i; fin_cases i <;> decide +kernel
  rw [eq] at count
  have many : 36≤CertifyProfiles47.loads (counts a.pool) := by unfold CertifyProfiles47.loads; omega
  obtain ⟨i,row⟩ := Exhaustive47.sampled a.pool many
  have cases := Width47Classification.classify i
  rw [←row] at cases
  rcases cases with h|h|h|h|⟨small,too_few⟩
  · exact QuinticLift47.exclude a.pool _ (fun _ => le_rfl) h
  · exact ReaderCharges47.ten_quintics a id h
  · exact WeightedProfile47.exclude a.pool _ (fun _ => le_rfl) 3 h
  · exact WeightedProfile47.exclude a.pool _ (fun _ => le_rfl) 4 h
  · have cap := SmallCharges47.small_total a id (by
      intro b hb
      rcases weights b with w|⟨j,w⟩
      · exact Or.inl w
      · rw [w]; exact Or.inr (small j (positive_count a hb j w)))
    omega

theorem optimal (d : ℕ) : Pack 47 d ↔ 81≤d := by
  constructor
  · intro pack
    by_contra! low
    exact absent (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 47 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 47 81 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room
#print axioms absent
end
end ConditionalWidth47

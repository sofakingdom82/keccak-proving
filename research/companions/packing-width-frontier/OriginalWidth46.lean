/-
Exact width at 46 channels in the unrestricted model.
sofakingdom82 with Codex, December 2026.
-/

import Profiles46

namespace ConditionalWidth46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders46

def seven : Profile 11 := ![0,7,7,0,0,0,0,0,0,0,0]
def ten : Profile 11 := ![0,10,1,0,0,0,0,0,0,0,1]
def Low (p : Profile 11) := ∀ i,0<p i → weight i=3 ∨ weight i=5 ∨ weight i=7 ∨ weight i=9 ∨ weight i=11
instance (p : Profile 11) : Decidable (Low p) := by unfold Low; infer_instance

theorem absent (last : ∀ (c : Full 46 77) (J : Finset (BoundaryBlocks.Block c)),Fits seven (counts J) → False) :
    ¬Pack 46 78 := by
  intro pack
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=46) (n:=77) pack
  obtain ⟨a⟩ := exists_assignment id
  have count := ReaderCharges46.bound a id false (by intro impossible; cases impossible)
  have eq : ReaderCharges46.price false=(![1,2,3,4,5,6,7,8,9,10,12] : Profile 11) := by
    funext i; fin_cases i <;> decide +kernel
  rw [eq] at count
  have many : 35≤CertifyProfiles46.loads (counts a.pool) := by unfold CertifyProfiles46.loads; omega
  obtain ⟨i,row⟩ := Exhaustive46.sampled a.pool many
  have pass : ∀ j,
      Exhaustive46.endpoint j=seven ∨ Exhaustive46.endpoint j=ten ∨
      WeightedProfile46.Bad (Exhaustive46.endpoint j) 3 ∨ WeightedProfile46.Bad (Exhaustive46.endpoint j) 4 ∨
      (Low (Exhaustive46.endpoint j) ∧ total (Exhaustive46.endpoint j) SmallCharges46.low_price+6<46) := by decide +kernel
  have cases := pass i
  rw [←row] at cases
  rcases cases with h|h|h|h|⟨small,too_few⟩
  · exact last c a.pool (fun j => le_of_eq (congrFun h.symm j))
  · exact ReaderCharges46.ten_quintics a id h
  · exact WeightedProfile46.exclude a.pool _ (fun _ => le_rfl) 3 h
  · exact WeightedProfile46.exclude a.pool _ (fun _ => le_rfl) 4 h
  · have cap := SmallCharges46.small_total a id (by
      intro b hb
      rcases weights b with w|⟨j,w⟩
      · exact Or.inl w
      · rw [w]; exact Or.inr (small j (positive_count a hb j w)))
    omega

theorem optimal (absent : ¬Pack 46 78) (d : ℕ) : Pack 46 d ↔ 79≤d := by
  constructor
  · intro pack
    by_contra! low
    exact absent (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,deg,prod⟩ := WideFamily.upper 46 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 46 79 from ⟨e,p,⟨ae,deg,prod⟩,ap⟩) room
#print axioms absent
end
end ConditionalWidth46

namespace OriginalWidth46
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction OriginalTrack.Packing32

private theorem absent : ¬Pack 46 78 :=
  ConditionalWidth46.absent (fun _ pool fits => SevenQuinticSeptic.exclude pool fits)

theorem exact46 (d : ℕ) : PolyRMFE 46 d ↔ 79≤d :=
  ((bundled_iff 46 d).symm.trans (TrackWidth32.model 46 d)).trans (ConditionalWidth46.optimal absent d)

theorem rate (k d : ℕ) (large : 46≤k) (packing : PolyRMFE k d) : 7*k≤4*d+9 :=
  Rate46.propagate absent d k large (((bundled_iff k d).symm.trans (TrackWidth32.model k d)).mp packing)

#print axioms exact46
#print axioms rate
end OriginalWidth46

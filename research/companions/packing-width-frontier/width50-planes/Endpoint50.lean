import ProfileReduction50
import ExceptionalRows50

namespace Endpoint50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles AssignedReaders50 NonicFactors

def Small (i : Fin 17) := CountProfiles.total (ProfileReduction50.retained i) (fun j => j.val+1)=39
instance (i : Fin 17) : Decidable (Small i) := by unfold Small; infer_instance
private theorem dichotomy : ∀ i : Fin 17,Small i ∨
    total (ProfileReduction50.retained i) (fun j => j.val+1)+11<50 := by decide +kernel

theorem remaining (packing : OriginalTrack.Packing32.PolyRMFE 50 86) :
    (∃ (c : Full 50 85) (a : Assignment c) (i : Fin 17),c.bits=LinearMap.id ∧ Small i ∧ counts a.pool=ProfileReduction50.retained i) ∨
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ (∃ q : P,q∣z.p ∧ q.natDegree=2) ∧ NonicResidual.Residue 15 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=31 ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 16 z.p) := by
  classical
  have p := (((OriginalTrack.Packing32.bundled_iff 50 86).symm.trans (TrackWidth32.model 50 86)).mp packing)
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=50) (n:=85) p
  obtain ⟨a⟩ := exists_assignment Boundary50.boundary id
  obtain ⟨i,row⟩ := ProfileReduction50.classify id a
  rcases dichotomy i with small|low
  · exact Or.inl ⟨c,a,i,id,small,row⟩
  have high (j : Fin 17) : ¬Small j → 0<ProfileReduction50.retained j 14 → ProfileReduction50.retained j 1=10 := by
    revert j; decide +kernel
  rcases ExceptionalRows50.alternative Boundary50.boundary id a with total|⟨b,hb,w,cl,sub,no2⟩|⟨b,hb,w,cl,sub,no2⟩
  · rw [row] at total; omega
  · have quad : ∃ q : P,q∣b.val.p ∧ q.natDegree=2 := by
      by_contra! h
      exact CleanPlaces50.degree29 cl w h sub
    exact Or.inr (Or.inl ⟨b.val,cl,w,quad,sub⟩)
  · have pos := positive_count a hb (14 : Fin 15) w
    rw [row] at pos
    have notSmall : ¬Small i := by unfold Small; omega
    have ten : (classSet c a.pool 5).card=10 := (congrFun row (1 : Fin 15)).trans (high i notSmall pos)
    exact Or.inr (Or.inr ⟨b.val,cl,w,no2 ten,sub⟩)

#print axioms remaining
end
end Endpoint50

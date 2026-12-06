/-
Exact width 77 at 45 channels for the original polynomial packing model.
sofakingdom82 with Codex, December 2026.
-/

import PackingOddFactors
import Profiles45
import UpstreamModelAudit

namespace ConditionalEndpoint45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders45
open NonicFactors (Clear)
variable {c : Full 45 75}

/-- The remaining algebraic input is a local capacity bound on unmarked odd
divisors. All reader assignments and the global census are handled internally. -/
def LocalBound := ∀ (z : Divisor) (r : ℕ), Clear z → wt z≤21 → wt z+1=2*r → ¬NonicResidual.Residue r z.p

private theorem many (a : Assignment c) (id : c.bits=LinearMap.id) (bound : LocalBound) :
    34≤CertifyProfiles45.loads (counts a.pool) := by
  classical
  let p : Profile 10 := fun i => i.val+1
  have h := budget a place place_positive p (fun b hb => by
    have readCap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have price := b.property.1.2.2
    by_cases clean : Clear b.val
    · have cap : (a.readers b).card < fee c b.val := by
        by_contra! ge
        have weight : wt b.val≤21 := by
          rcases weights b with w|⟨i,w⟩
          · omega
          · unfold weight at w; omega
        exact bound b.val _ clean weight (by omega) (BoundaryReaders.residue c id b clean _ (a.uses b) _ ge)
      rcases weights b with w|⟨i,w⟩
      · rw [w,at_one]; omega
      · rw [w,at_weight]
        unfold weight at w
        dsimp only [p]; omega
    · have marked : ∃ i,factor (place i) b.val := by unfold Clear at clean; push_neg at clean; exact clean
      rw [show mark (∃ i,factor (place i) b.val)=1 by simp [mark,marked]]
      rcases weights b with w|⟨i,w⟩
      · rw [w,at_one]; omega
      · rw [w,at_weight]; unfold weight at w
        dsimp only [p]; omega)
  change 45≤total (counts a.pool) p+Fintype.card Slot at h
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at h
  have eq : p=(![1,2,3,4,5,6,7,8,9,10] : Profile 10) := by funext i; fin_cases i <;> rfl
  unfold CertifyProfiles45.loads
  rw [←eq]; omega

private def Low (p : Profile 10) := ∀ i,0<p i → weight i=3 ∨ weight i=5 ∨ weight i=7 ∨ weight i=9
private instance (p : Profile 10) : Decidable (Low p) := by unfold Low; infer_instance

theorem absent (bound : LocalBound) : ¬Pack 45 76 := by
  intro pack
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=45) (n:=75) pack
  obtain ⟨a⟩ := exists_assignment id
  obtain ⟨i,row⟩ := Exhaustive45.sampled a.pool (many a id bound)
  have pass : ∀ j, (Fits (![4,4,6,1,0,0,0,0,0,0] : Profile 10) (Exhaustive45.endpoint j)) ∨
      (Low (Exhaustive45.endpoint j) ∧ total (Exhaustive45.endpoint j) SmallCharges45.low_price+6<45) := by decide +kernel
  have now := pass i
  rw [←row] at now
  rcases now with excluded|⟨low,small⟩
  · exact WeightedPlaceZeros.test45 a.pool excluded
  · have cap := SmallCharges45.small_total a id (by
      intro b hb
      rcases weights b with w|⟨j,w⟩
      · exact Or.inl w
      · rw [w]; exact Or.inr (low j (positive_count a hb j w)))
    omega

theorem optimal (bound : LocalBound) (d : ℕ) : Pack 45 d ↔ 77≤d := by
  constructor
  · intro pack
    by_contra! low
    exact absent bound (IndependentFrontier.widen pack (by omega))
  · intro room
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 45 (by decide) (by decide)
    exact IndependentFrontier.widen (show Pack 45 77 from ⟨e,p,⟨ae,degree,prod⟩,ap⟩) room

#print axioms optimal
end
end ConditionalEndpoint45

namespace Rate45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles

theorem propagate (absent : ¬Pack 45 76) (d : ℕ) : ∀ k,45≤k → Pack k d → 7*k≤4*d+10 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width74.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+11 := by omega
    by_cases low : k≤48
    · have endpoint : k=45 ∧ d=76 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have further := Width66.bound _ s (by omega : 40≤s) child
    have last := Width68.bound _ s (by omega : 41≤s) child
    have recent := Width70.bound _ s (by omega : 42≤s) child
    have prior := Width72.bound _ s (by omega : 43≤s) child
    have previous := Width74.bound _ s (by omega : 44≤s) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

#print axioms propagate
end
end Rate45

namespace OriginalWidth45
open OriginalTrack.Packing32

theorem exact45 (d : ℕ) : PolyRMFE 45 d ↔ 77≤d :=
  ((bundled_iff 45 d).symm.trans (TrackWidth32.model 45 d)).trans
    (ConditionalEndpoint45.optimal CleanLocalCapacity.exclude d)

theorem rate (k d : ℕ) (large : 45≤k) (packing : PolyRMFE k d) : 7*k≤4*d+10 :=
  Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) d k large
    (((bundled_iff k d).symm.trans (TrackWidth32.model k d)).mp packing)

#print axioms exact45
#print axioms rate
end OriginalWidth45

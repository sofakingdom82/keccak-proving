import FrontierStep

namespace Width111Reduction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks
open OriginalTrack.Packing32

private theorem earlier (t : ℕ) (closed : ∀ j,48≤j → j<t → ¬Pack j (2*j-14))
    (j d : ℕ) (small : j<t) (p : Pack j d) : 2*j≤d+13 := by
  by_cases lo : j<48
  · exact Boundary48.boundary.earlier j d lo p
  · by_contra! low
    exact closed j (by omega) small (IndependentFrontier.widen p (by omega))

private theorem rate (t : ℕ) (lo : 48≤t)
    (closed : ∀ j,48≤j → j≤t → ¬Pack j (2*j-14)) :
    ∀ k d,t≤k → Pack k d → 7*k+t≤4*d+55 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases first : t=48
    · subst t
      intro k d big pack
      have bound := FrontierStep.uniform48 k d big pack
      omega
    · intro k d big pack
      have previous := ih (t-1) (by omega) (by omega) (fun j jlo jhi => closed j jlo (by omega))
      apply FrontierStep.advance t (by omega) _ (earlier t (fun j jlo jhi => closed j jlo (by omega)))
        (closed t lo le_rfl) d k big pack
      intro j w high allowed
      have bound := previous j w (by omega) allowed
      omega

/-- Any 64-channel packing at coefficient width 111 would induce one of four
diagonal endpoint packings. All four are expressed in ETHPQ's original model. -/
theorem remaining (pack : PolyRMFE 64 111) :
    PolyRMFE 49 84 ∨ PolyRMFE 50 86 ∨ PolyRMFE 51 88 ∨ PolyRMFE 52 90 := by
  let equiv (k d : ℕ) := (bundled_iff k d).symm.trans (TrackWidth32.model k d)
  by_contra! none
  have closed (j : ℕ) (lo : 48≤j) (hi : j≤52) : ¬Pack j (2*j-14) := by
    interval_cases j
    · exact OriginalWidth48.absent
    · exact fun h => none.1 ((equiv 49 84).mpr h)
    · exact fun h => none.2.1 ((equiv 50 86).mpr h)
    · exact fun h => none.2.2.1 ((equiv 51 88).mpr h)
    · exact fun h => none.2.2.2 ((equiv 52 90).mpr h)
  have stop := rate 52 (by decide) closed 64 111 (by decide) ((equiv 64 111).mp pack)
  omega

#print axioms remaining
end
end Width111Reduction

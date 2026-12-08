import OriginalWidth48

namespace FrontierStep
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks

/-- Improving one endpoint by one coefficient advances the uniform rate for
all larger channel counts when every smaller code satisfies the diagonal bound. -/
theorem advance (t : ℕ) (large : 40≤t)
    (prior : ∀ k d,t≤k → Pack k d → 7*k+t≤4*d+56)
    (earlier : ∀ j d,j<t → Pack j d → 2*j≤d+13)
    (absent : ¬Pack t (2*t-14)) :
    ∀ d k,t≤k → Pack k d → 7*k+t≤4*d+55 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := prior k d lo p
    by_contra! fail
    have line : 7*k+t=4*d+56 := by omega
    by_cases first : k<t+4
    · have narrow : k=t ∧ d=2*t-14 := by omega
      obtain ⟨rfl,rfl⟩ := narrow
      exact absent p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have bound := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at bound
      omega
    obtain ⟨r,j,rank,cap,loss,child⟩ := step c (by omega) six
    have eligible : t≤j := by
      by_contra! below
      have weak := earlier j (n-r+1) below child
      omega
    have next := ih (n-r+1) (by omega) j eligible child
    omega

theorem uniform47 (k d : ℕ) (lo : 47≤k) (p : Pack k d) : 7*k+47≤4*d+55 := by
  apply advance 47 (by decide) _ Boundary47.boundary.earlier ConditionalWidth47.absent d k lo p
  intro j w big pack
  have a46 := ConditionalWidth46.absent (fun _ pool fits => SevenQuinticSeptic.exclude pool fits)
  have le := Rate46.propagate a46 w j (by omega) pack
  omega

theorem uniform48 (k d : ℕ) (lo : 48≤k) (p : Pack k d) : 7*k≤4*d+7 := by
  have next := advance 48 (by decide) (fun j w big pack => by have h := uniform47 j w (by omega) pack; omega)
    Boundary48.boundary.earlier OriginalWidth48.absent d k lo p
  omega

#print axioms advance
#print axioms uniform48
end
end FrontierStep

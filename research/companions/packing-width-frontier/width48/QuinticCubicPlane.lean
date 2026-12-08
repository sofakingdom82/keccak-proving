import FourQuinticCubic

namespace QuinticCubicPlane
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts FourQuinticCubic

/-- Distinct blocks of weight five force distinct nonzero vectors in the plane.
If the cubic and two rational sites avoid these blocks, the cubic kernel is small. -/
theorem bound (v : Space→ₗ[F] D 5) (inj : Function.Injective v) (a : Fin 4→Divisor)
    (five : ∀ i,wt (a i)=5) (different : Function.Injective a)
    (kernels : ∀ i,1≤finrank F ((multiples 5 (a i)).comap v))
    (c r s : Divisor) (wc : wt c=3) (wr : wt r=1) (ws : wt s=1)
    (cr : Apart c r) (cs : Apart c s) (rs : Apart r s)
    (ac : ∀ i,Apart (a i) c) (ar : ∀ i,Apart (a i) r) (as' : ∀ i,Apart (a i) s) :
    finrank F ((multiples 5 c).comap v)≤1 := by
  classical
  have pick (i) := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (kernels i))
  choose q member nonzero using pick
  have nz (i) : (v (q i):P)≠0 := fun e => nonzero i (inj ((Subtype.ext e : v (q i)=0).trans v.map_zero.symm))
  have eq (i) : a i=lift (v (q i):P) 5 (nz i) :=
    factor_eq ((membership _ (by rw [five]) _ (nz i)).mp (member i))
      ((five i).trans (wt_lift (nz i) (v (q i)).property).symm)
  have distinct : Function.Injective q := by
    intro i j h
    apply different
    rw [eq i,eq j]
    apply Divisor.ext <;> simp only [lift,h]
  have outside (i) (z : Divisor) (pos : 0<wt z) (low : wt z≤5) (away : Apart (a i) z) :
      v (q i)∉multiples 5 z := by
    intro inside
    have divides := (membership z low _ (nz i)).mp inside
    rw [←eq i] at divides
    exact (Nat.ne_of_gt pos) (both_zero away divides ⟨dvd_refl _,le_rfl⟩)
  exact FourQuinticCubic.bound v inj q distinct c r s wc wr ws cr cs rs
    (fun i => outside i c (by omega) (by omega) (ac i))
    (fun i => outside i r (by omega) (by omega) (ar i))
    (fun i => outside i s (by omega) (by omega) (as' i))

#print axioms bound
end
end QuinticCubicPlane

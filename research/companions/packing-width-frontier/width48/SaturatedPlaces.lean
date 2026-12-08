import PackingWidth42

namespace SaturatedPlaces
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks
variable {ι α : Type} [Fintype ι] [Fintype α] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))
variable (site : α→Divisor) (pos : ∀ i,0<wt (site i))

include apart pos in
/-- At equality in the distinct-place bound, each block contains exactly one of the
marked sites and every site occurs. The site-to-block assignment is unique. -/
theorem matching (hit : ∀ j,∃ i,factor (site i) (b j)) (full : Fintype.card ι=Fintype.card α) :
    ∃ e : α≃ι,∀ i j,factor (site i) (b j) ↔ e i=j := by
  classical
  choose pick picked using hit
  have unique {i : α} {j l : ι} (a : factor (site i) (b j)) (c : factor (site i) (b l)) : j=l := by
    by_contra ne
    exact (Nat.ne_of_gt (pos i)) (both_zero (apart ne) a c)
  have inj : Function.Injective pick := fun x y eq => unique (picked x) (eq.symm ▸ picked y)
  let f := Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card pick).2 ⟨inj,full⟩)
  refine ⟨f.symm,?_⟩
  intro i j
  have uses : factor (site i) (b (f.symm i)) := by
    have same : pick (f.symm i)=i := f.apply_symm_apply i
    have h := picked (f.symm i)
    rw [same] at h
    exact h
  exact ⟨fun h => unique uses h,fun e => e ▸ uses⟩

#print axioms matching
end
end SaturatedPlaces

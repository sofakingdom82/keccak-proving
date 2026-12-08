import DiagonalBlocks

namespace DiagonalSlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
open BoundaryCuts (classSet)
variable {k n s : ℕ} {c : Full k n}

theorem slots (hyp : DiagonalBlocks.Geometry k n s) {ι : Type} [Fintype ι] (I : Finset (BoundaryBlocks.Block c)) (p : ι→Divisor)
    (pos : ∀ i,0<wt (p i)) (cover : ∀ b∈I,∃ i,factor (p i) b.val) : I.card≤Fintype.card ι := by
  classical
  let pick (b : I) := Classical.choose (cover b.val b.property)
  have hit (b : I) : factor (p (pick b)) b.val.val := Classical.choose_spec (cover b.val b.property)
  have inj : Function.Injective pick := by
    intro x y eq
    by_contra ne
    have diff : x.val.val≠y.val.val := fun e => ne (Subtype.ext (Subtype.ext e))
    have sep := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.val.property y.val.property diff
    have hy := hit y
    rw [←eq] at hy
    exact (Nat.ne_of_gt (pos (pick x))) (both_zero sep (hit x) hy)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj

open BoundarySlots (lowSlot)
theorem limits (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (BoundaryBlocks.Block c)) :
    (classSet c I 3).card≤5 ∧ (classSet c I 5).card≤10 ∧
    (classSet c I 3).card+(classSet c I 5).card≤11 := by
  classical
  let A := classSet c I 3
  let B := classSet c I 5
  have a {b} (h : b∈A) : wt b.val=3 := (Finset.mem_filter.mp h).2
  have b {j} (h : j∈B) : wt j.val=5 := (Finset.mem_filter.mp h).2
  let low : Fin 3 ⊕ Fin 2 → Divisor := Sum.elim R Cb
  let high : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have la := slots hyp A low (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · change 0<wt (Cb j); simp) (by
    intro x hx
    rcases rational_or_cubic x.val (a hx) with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr j,h ▸ factor_self _⟩)
  have lb := slots hyp B high (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · rcases j with j|j
      · change 0<wt Q; simp
      · change 0<wt (H j); simp) (by
    intro x hx
    rcases high_cover x.val (b hx) with ⟨j,h⟩|⟨_,q,_⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl ()),q⟩
    · exact ⟨.inr (.inr j),h ▸ factor_self _⟩)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x l r => by have := a l; have := b r; omega)
  have lc := slots hyp (A∪B) place place_positive (by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact lowSlot x.val (Or.inr (Or.inl (a h)))
    · exact lowSlot x.val (Or.inr (Or.inr (b h))))
  rw [Finset.card_union_of_disjoint dis] at lc
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using And.intro la (And.intro lb lc)

end
end DiagonalSlots

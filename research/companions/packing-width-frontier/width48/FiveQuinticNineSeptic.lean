import FiniteQuinticBudget

namespace FiveQuinticNineSeptic
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots LowSepticPlaces44
open NonicFactors (Clear)

abbrev Site := Fin 3 ⊕ (Unit ⊕ Fin 2)
def site : Site→Divisor := Sum.elim R (Sum.elim (fun _ => Q) Cb)
def Hit (b : Divisor) := ∃ j,factor (site j) b

private theorem positive (i : Site) : 0<wt (site i) := by
  rcases i with i|u|j
  · change 0<wt (R i); simp
  · change 0<wt Q; simp
  · change 0<wt (Cb j); simp

private theorem finite_or_hit (b : Divisor) : b.e=0 ∨ Hit b := by
  by_cases z : b.e=0
  · exact Or.inl z
  · have infP : (R 2).p=1 := val_one_bits 1
    have infE : (R 2).e=1 := by have t := wR 2; unfold wt at t; simpa [infP] using t
    exact Or.inr ⟨Sum.inl 2,(show factor (R 2) b from ⟨infP ▸ one_dvd _,by rw [infE]; omega⟩)⟩

variable {k n : ℕ} {c : Full k n}

private theorem septic {b : BoundaryBlocks.Block c} (id : c.bits=LinearMap.id) (s : Finset (Fin k)) (u : ∀ i∈s,Uses c i b)
    (w : wt b.val=7) (high : 3<s.card) : Hit b.val := by
  have marked : ¬Clear b.val := fun cl => Width53.no_seven w cl
    (BoundaryReaders.residue c id b cl s u 4 (by omega))
  rcases (seven w marked).1 with ⟨i,h⟩|h|⟨i,h⟩
  · exact ⟨Sum.inl i,h⟩
  · exact ⟨Sum.inr (Sum.inl ()),h⟩
  · exact ⟨Sum.inr (Sum.inr i),h⟩

theorem budget (hyp : Hyp k n) (small : k≤61) (id : c.bits=LinearMap.id)
    (I : Finset (BoundaryBlocks.Block c)) (bits : BoundaryBlocks.Block c→Finset (Fin k))
    (use : ∀ b,∀ i∈bits b,Uses c i b)
    (shape : ∀ b∈I, wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7) :
    (∑ b∈I,(bits b).card)≤2*(classSet c I 5).card+3*(classSet c I 7).card+
      (I.filter (fun b => wt b.val=5 ∧ b.val.e=0)).card+6 := by
  classical
  let finite (b : BoundaryBlocks.Block c) := wt b.val=5 ∧ b.val.e=0
  have per (b : BoundaryBlocks.Block c) (hb : b∈I) :
      (bits b).card≤2*mark (wt b.val=5)+3*mark (wt b.val=7)+mark (finite b)+mark (Hit b.val) := by
    have cap := BoundaryReaders.price c id b (bits b) (use b)
    have fee := b.property.1.2.2
    rcases shape b hb with w|w|w
    · obtain ⟨j,hj⟩ := is_rational b.val w
      have hit : Hit b.val := ⟨Sum.inl j,by change factor (R j) b.val; rw [hj]; exact factor_self _⟩
      simp [mark,finite,w,hit]; omega
    · rcases finite_or_hit b.val with f|h
      · simp [mark,finite,w,f]; split <;> omega
      · simp [mark,finite,w,h]; split <;> omega
    · by_cases h : Hit b.val
      · simp [mark,finite,w,h]; omega
      · have le : (bits b).card≤3 := by by_contra! high; exact h (septic id _ (use b) w high)
        simpa [mark,finite,w,h] using le
  have charged := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at charged
  have used := BoundarySlots.slots hyp small (I.filter fun b => Hit b.val) site positive
    (fun b hb => (Finset.mem_filter.mp hb).2)
  simp only [Site,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at used
  change (∑ b∈I,(bits b).card)≤2*(classSet c I 5).card+3*(classSet c I 7).card+
    (I.filter finite).card+(I.filter fun b => Hit b.val).card at charged
  exact charged.trans (Nat.add_le_add_left used _)

#print axioms budget
end
end FiveQuinticNineSeptic

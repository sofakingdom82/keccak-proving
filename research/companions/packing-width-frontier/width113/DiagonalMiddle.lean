import DiagonalSmall

namespace DiagonalMiddle
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles DiagonalCharges LowSepticPlaces44
open NonicFactors (Clear)

abbrev Site := Fin 3 ⊕ (Unit ⊕ (Fin 2 ⊕ Fin 3))
def site : Site→Divisor := Sum.elim R (Sum.elim (fun _ => Q) (Sum.elim Cb fourth))
def price {s : ℕ} (i : Fin s) := if i.val=0 ∨ i.val=2 ∨ i.val=3 then i.val+1 else i.val+2

private theorem lift_hit {z : Divisor} (h : Rational z ∨ factor Q z ∨ Cubic z ∨ Quartic z) :
    ∃ j,factor (site j) z := by
  rcases h with ⟨j,h⟩|h|⟨j,h⟩|⟨j,h⟩
  · exact ⟨.inl j,h⟩
  · exact ⟨.inr (.inl ()),h⟩
  · exact ⟨.inr (.inr (.inl j)),h⟩
  · exact ⟨.inr (.inr (.inr j)),h⟩

private theorem nine {z : Divisor} (w : wt z=9) (marked : ¬Clear z) : ∃ j,factor (site j) z := by
  unfold Clear at marked
  push Not at marked
  obtain ⟨j,h⟩ := marked
  rcases j with j|j|j
  · exact ⟨.inl j,h⟩
  · exact ⟨.inr (.inr (.inl j)),h⟩
  · change factor (H j) z at h
    obtain ⟨a,e,div⟩ := complement h
    have ds := congrArg wt e
    rw [wt_mul,wH,w] at ds
    rcases four (a:=a) (by omega) with ⟨i,r⟩|q|⟨i,r⟩
    · exact ⟨.inl i,factor_trans r div⟩
    · exact ⟨.inr (.inl ()),factor_trans q div⟩
    · exact ⟨.inr (.inr (.inr i)),factor_trans r div⟩

theorem bound {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s) (a : Assignment c) (id : c.bits=LinearMap.id) :
    k≤total (counts a.pool) (price (s:=s))+9 := by
  classical
  have paid := budget hyp a site (by
    rintro (i|u|j|v) <;> simp [site]) price (by
    intro b _
    have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    obtain w|⟨i,w⟩ := weights hyp b
    · obtain ⟨j,eq⟩ := is_rational b.val w
      have h : ∃ j,factor (site j) b.val := ⟨.inl j,by change factor (R j) b.val; rw [eq]; exact factor_self _⟩
      rw [w,at_one,show mark (∃ j,factor (site j) b.val)=1 by simp [mark,h]]
      omega
    · rw [w,at_weight]
      have ds : wt b.val=2*i.val+3 := w
      by_cases mid : i.val=0 ∨ i.val=2 ∨ i.val=3
      · rw [price,if_pos mid]
        by_cases enough : (a.readers b).card ≤ i.val+1
        · omega
        have h : ∃ j,factor (site j) b.val := by
          rcases mid with m|m|m
          · rcases rational_or_cubic b.val (by omega) with ⟨j,hj⟩|⟨j,hj⟩
            · exact lift_hit (Or.inl ⟨j,hj⟩)
            · exact lift_hit (Or.inr (Or.inr (Or.inl ⟨j,hj ▸ factor_self _⟩)))
          · have marked := DiagonalSmall.seven_marked a id (by omega : wt b.val=7) (by omega)
            rcases (seven (by omega : wt b.val=7) marked).1 with r|q|c
            · exact lift_hit (Or.inl r)
            · exact lift_hit (Or.inr (Or.inl q))
            · exact lift_hit (Or.inr (Or.inr (Or.inl c)))
          · apply nine (by omega)
            intro cl
            exact Width53.no_nine (by omega) cl (BoundaryReaders.residue c id b cl _ (a.uses b) 5 (by omega))
        rw [show mark (∃ j,factor (site j) b.val)=1 by simp [mark,h]]
        omega
      · rw [price,if_neg mid]
        omega)
  simpa only [Site,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] using paid

#print axioms bound
end
end DiagonalMiddle

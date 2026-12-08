import DiagonalCharges

namespace DiagonalSmall
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles DiagonalCharges LowSepticPlaces44
open NonicFactors (Clear)
variable {k n s : ℕ} {c : Full k n}

abbrev SmallSite := Fin 3 ⊕ (Unit ⊕ Fin 2)
def small : SmallSite→Divisor := Sum.elim R (Sum.elim (fun _ => Q) Cb)
private theorem charge {k p : ℕ} (cap : k≤p+1) (S : Prop) (need : p<k → S) : k≤p+mark S := by
  classical
  by_cases yes : S
  · simpa [mark,yes] using cap
  · simp [mark,yes]; by_contra! h; exact yes (need h)

theorem seven_marked (a : Assignment c) (id : c.bits=LinearMap.id) {b : BoundaryBlocks.Block c}
    (w : wt b.val=7) (full : 3<(a.readers b).card) : ¬Clear b.val := by
  intro cl
  exact Width53.no_seven w cl (BoundaryReaders.residue c id b cl (a.readers b) (a.uses b) 4 (by omega))

def low_price : Profile s := fun i => if i.val=0 then 1 else if i.val=2 then 3 else i.val+2

theorem small_total (hyp : DiagonalBlocks.Geometry k n s) (a : Assignment c) (id : c.bits=LinearMap.id) :
    k≤total (counts a.pool) (low_price (s:=s))+6 := by
  have estimate := budget hyp a small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) low_price (by
    intro b _
    have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    obtain w|⟨i,w⟩ := weights hyp b
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,at_weight]
      by_cases zero : i.val=0
      · have w : wt b.val=3 := by unfold weight at w; omega
        rw [low_price,if_pos zero]
        apply charge (by omega)
        intro _
        rcases rational_or_cubic b.val w with ⟨r,hr⟩|⟨i,hi⟩
        · exact ⟨Sum.inl r,hr⟩
        · exact ⟨Sum.inr (Sum.inr i),by change factor (Cb i) b.val; rw [hi]; exact factor_self _⟩
      by_cases two : i.val=2
      · have w : wt b.val=7 := by unfold weight at w; omega
        rw [low_price,if_neg zero,if_pos two]
        apply charge (by omega)
        intro full
        rcases (seven w (seven_marked a id w full)).1 with ⟨i,h⟩|h|⟨i,h⟩
        · exact ⟨Sum.inl i,h⟩
        · exact ⟨Sum.inr (Sum.inl ()),h⟩
        · exact ⟨Sum.inr (Sum.inr i),h⟩
      rw [low_price,if_neg zero,if_neg two]
      unfold weight at w
      omega)
  simpa only [SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate

#print axioms small_total

end
end DiagonalSmall

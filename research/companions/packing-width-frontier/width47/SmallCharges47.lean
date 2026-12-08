import AssignedReaders47

namespace SmallCharges47
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders47 LowSepticPlaces44
open NonicFactors (Clear)
variable {c : Full 47 79}

abbrev SmallSite := Fin 3 ⊕ (Unit ⊕ Fin 2)
abbrev BigSite := Fin 3 ⊕ (Unit ⊕ Fin 6)
def small : SmallSite→Divisor := Sum.elim R (Sum.elim (fun _ => Q) Cb)
def big (extra : Divisor) : BigSite→Divisor := Sum.elim R (Sum.elim (fun _ => extra) H)
def Hit {ι : Type} (site : ι→Divisor) (b : Divisor) := ∃ i,factor (site i) b

private theorem charge {k p : ℕ} (cap : k≤p+1) (S : Prop) (need : p<k → S) : k≤p+mark S := by
  classical
  by_cases yes : S
  · simpa [mark,yes] using cap
  · simp [mark,yes]; by_contra! h; exact yes (need h)

theorem seven_marked (a : Assignment c) (id : c.bits=LinearMap.id) {b : BoundaryBlocks.Block c}
    (w : wt b.val=7) (full : 3<(a.readers b).card) : ¬Clear b.val := by
  intro cl
  exact Width53.no_seven w cl (BoundaryReaders.residue c id b cl (a.readers b) (a.uses b) 4 (by omega))

def low_price : Profile 12 := ![1,3,3,5,6,7,0,0,0,0,0,0]
theorem small_total (a : Assignment c) (id : c.bits=LinearMap.id)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 ∨ wt b.val=13) :
    47≤total (counts a.pool) low_price+6 := by
  have estimate := budget a small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) low_price (by
    intro b hb
    have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    rcases shape b hb with w|w|w|w|w|w|w
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,show 3=weight (0:Fin 12) by decide,at_weight]
      change _≤1+mark _
      apply charge (by omega)
      intro _
      rcases rational_or_cubic b.val w with ⟨r,hr⟩|⟨i,hi⟩
      · exact ⟨Sum.inl r,hr⟩
      · exact ⟨Sum.inr (Sum.inr i),by change factor (Cb i) b.val; rw [hi]; exact factor_self _⟩
    · rw [w,show 5=weight (1:Fin 12) by decide,at_weight]
      change _≤3+mark _; omega
    · rw [w,show 7=weight (2:Fin 12) by decide,at_weight]
      change _≤3+mark _
      apply charge (by omega)
      intro full
      rcases (seven w (seven_marked a id w full)).1 with ⟨i,h⟩|h|⟨i,h⟩
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr (Sum.inl ()),h⟩
      · exact ⟨Sum.inr (Sum.inr i),h⟩
    · rw [w,show 9=weight (3:Fin 12) by decide,at_weight]
      change _≤5+mark _; omega
    · rw [w,show 11=weight (4:Fin 12) by decide,at_weight]
      change _≤6+mark _; omega
    · rw [w,show 13=weight (5:Fin 12) by decide,at_weight]
      change _≤7+mark _; omega)
  simpa only [SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate


end
end SmallCharges47

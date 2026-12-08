import PackingQuarticPlaces
namespace AssignedReaders48
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {c : Full 48 81}

structure Assignment (c : Full 48 81) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin 48)
  covers : 48=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (hyp : Hyp 48 81) (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using BoundaryReaders.locate c hyp (by decide) id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Profile 13) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Profile 13) (i : Fin 13) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin 13→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Profile 13) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=13) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Profile 13) :
    (∑ b∈I,allowance p (wt b.val))=total (counts I) p := by
  classical
  unfold allowance total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ b∈I, if wt b.val=weight i then p i else 0)=(classSet c I (weight i)).card*p i
  rw [←Finset.sum_filter]
  simp [classSet]

theorem budget (hyp : Hyp 48 81) (a : Assignment c) {ι : Type} [Fintype ι] (site : ι→Divisor)
    (pos : ∀ j,0<wt (site j)) (p : Profile 13)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    48≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := BoundarySlots.slots hyp (by decide) marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change 48≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (hyp : Hyp 48 81) (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin 13,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega

theorem positive_count (a : Assignment c) {b : BoundaryBlocks.Block c} (hb : b∈a.pool) (i : Fin 13)
    (w : wt b.val=weight i) : 0<counts a.pool i := by
  exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,w⟩⟩

end
end AssignedReaders48

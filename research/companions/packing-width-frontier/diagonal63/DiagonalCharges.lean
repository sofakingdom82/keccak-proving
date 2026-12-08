import DiagonalSlots
namespace DiagonalCharges
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {k n s : ℕ} {c : Full k n}

structure Assignment (c : Full k n) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin k)
  covers : k=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (hyp : DiagonalBlocks.Geometry k n s) (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using DiagonalReaders.locate c hyp id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Profile s) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Profile s) (i : Fin s) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin s→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Profile s) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=s) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Profile s) :
    (∑ b∈I,allowance p (wt b.val))=total (counts I) p := by
  classical
  unfold allowance total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ b∈I, if wt b.val=weight i then p i else 0)=(classSet c I (weight i)).card*p i
  rw [←Finset.sum_filter]
  simp [classSet]

theorem budget (hyp : DiagonalBlocks.Geometry k n s) (a : Assignment c) {ι : Type} [Fintype ι] (site : ι→Divisor)
    (pos : ∀ j,0<wt (site j)) (p : Profile s)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    k≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := DiagonalSlots.slots hyp marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change k≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (hyp : DiagonalBlocks.Geometry k n s) (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin s,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := DiagonalBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega


theorem readers (edge : DiagonalBlocks.Geometry k n s) (id : c.bits=LinearMap.id) (a : Assignment c) :
    k≤total (counts a.pool) (fun i : Fin s => i.val+1)+11 := by
  classical
  have bound := budget edge a place place_positive (fun i : Fin s => i.val+1) (by
    intro b hb
    have cap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have eq := b.property.1.2.2
    rcases weights edge b with w|⟨i,w⟩
    · have hit := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
      omega
    · rw [w,at_weight]
      have deg : wt b.val=2*i.val+3 := w
      by_cases cl : NonicFactors.Clear b.val
      · have lim := edge.smallIndex
        have cap : (a.readers b).card ≤ i.val+1 := by
          by_contra! high
          apply CleanLocalCapacity.exclude b.val (i.val+2) cl (by have := i.isLt; omega) (by omega)
          exact BoundaryReaders.residue c id b cl _ (a.uses b) _ (by omega)
        omega
      · have hit : ∃ j,factor (place j) b.val := by unfold NonicFactors.Clear at cl; push Not at cl; exact cl
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        omega)
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin] using bound

#print axioms readers
end
end DiagonalCharges

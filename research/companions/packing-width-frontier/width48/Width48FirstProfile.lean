import FiveQuinticNineSeptic

namespace Width48FirstProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts
variable {c : Full 48 81}

theorem exclude (hyp : Hyp 48 81) (id : c.bits=LinearMap.id)
    (I : Finset (BoundaryBlocks.Block c)) (bits : BoundaryBlocks.Block c→Finset (Fin 48))
    (covers : 48=∑ b∈I,(bits b).card) (use : ∀ b,∀ i∈bits b,Uses c i b)
    (shape : ∀ b∈I, wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7)
    (quints : (classSet c I 5).card=5) (septics : (classSet c I 7).card=9) : False := by
  classical
  let A := classSet c I 5
  let B := classSet c I 7
  let T := I.filter fun b => wt b.val=5 ∧ b.val.e=0
  have paid := FiveQuinticNineSeptic.budget hyp (by decide) id I bits use shape
  rw [←covers,quints,septics] at paid
  change 48≤2*5+3*9+T.card+6 at paid
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro b ha hb
    have wa := (Finset.mem_filter.mp ha).2
    have wb := (Finset.mem_filter.mp hb).2
    omega)
  have sumw (w : ℕ) : (∑ b∈classSet c I w,wt b.val)=(classSet c I w).card*w := by
    calc
      _ = ∑ _b∈classSet c I w,w := Finset.sum_congr rfl fun _ hb => (Finset.mem_filter.mp hb).2
      _ = _ := by simp
  have sumd (w t : ℕ) (eq : w=2*t+1) :
      (∑ b∈classSet c I w,(wt b.val-fee c b.val))=(classSet c I w).card*t := by
    have same (b : BoundaryBlocks.Block c) (hb : b∈classSet c I w) : wt b.val-fee c b.val=t := by
      have wt' := (Finset.mem_filter.mp hb).2
      have fee := b.property.1.2.2
      omega
    rw [Finset.sum_congr rfl same]; simp
  have total : (∑ b∈A∪B,wt b.val)=88 := by
    rw [Finset.sum_union dis,sumw,sumw,quints,septics]
  have room : (∑ b∈A∪B,(wt b.val-fee c b.val))=37 := by
    rw [Finset.sum_union dis,sumd 5 2 (by decide),sumd 7 3 (by decide),quints,septics]
  have cap := FiniteQuinticBudget.four hyp (by decide) (A∪B) T
    (fun b hb => Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2.1⟩))
    (fun b hb => (Finset.mem_filter.mp hb).2.1) (fun b hb => (Finset.mem_filter.mp hb).2.2)
    (by rw [total] <;> decide) (by rw [total] <;> decide) (by rw [room] <;> decide)
  omega

#print axioms exclude
end
end Width48FirstProfile

/-
At 43 binary channels, the minimum input coefficient width is 73.
A finite divisor profile certificate and the degree-15 and degree-17
residue inequalities exclude width 72.
sofakingdom82 with Codex, December 2026.
-/

import PackingResidues17

namespace SeventeenSlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
open BoundarySlots (mark mark_sum lowSlot slots)
open BoundaryCuts (classSet)
variable {k n : ℕ} {c : Full k n}

theorem free_quadratic (hyp : Hyp k n) (limit : k≤61) (I : Finset (BoundaryBlocks.Block c))
    (ten : (classSet c I 5).card=10) (b : BoundaryBlocks.Block c) (degree : wt b.val=17) : ¬Q.p∣b.val.p := by
  classical
  intro divides
  have degQ : 2≤Q.p.natDegree := by
    apply le_natDegree_of_ne_zero
    change (val quadratic).coeff 2≠0
    rw [coeff_val]
    decide
  have w := wQ
  unfold wt at w
  have hit : factor Q b.val := ⟨divides,by omega⟩
  let B := classSet c I 5
  have outside : b∉B := fun h => by have wc : wt b.val=5 := (Finset.mem_filter.mp h).2; omega
  let high : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have bound := slots hyp limit (insert b B) high (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · rcases j with j|j
      · change 0<wt Q; simp
      · change 0<wt (H j); simp) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|rest
    · exact ⟨.inr (.inl ()),hit⟩
    have five : wt x.val=5 := (Finset.mem_filter.mp rest).2
    rcases high_cover x.val five with ⟨j,h⟩|⟨_,q,_⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl ()),q⟩
    · exact ⟨.inr (.inr j),h ▸ factor_self _⟩)
  rw [Finset.card_insert_of_notMem outside] at bound
  change B.card=10 at ten
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at bound
  omega

theorem per_block (hyp : Hyp k n) (upper : k≤43) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (z : ℕ) (rate : z=8 ∨ z=9)
    (free : z=8 → wt b.val=17 → ¬Q.p∣b.val.p) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+7*mark (wt b.val=15)+z*mark (wt b.val=17) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 ∨ wt b.val=13 ∨ wt b.val=15 ∨ wt b.val=17 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h|h|h|h|h
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inl h); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inl h)); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inr h)); exact (clear s f).elim
    · have cap : J.card≤3 := by
        by_contra! high
        exact Width53.no_seven h clear (BoundaryReaders.residue c id b clear J use 4 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤4 := by
        by_contra! high
        exact Width53.no_nine h clear (BoundaryReaders.residue c id b clear J use 5 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤5 := by
        by_contra! high
        exact UndecicCapacity.no_eleven h clear (BoundaryReaders.residue c id b clear J use 6 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤6 := by
        by_contra! high
        exact ExceptionalResidues.thirteen h clear (BoundaryReaders.residue c id b clear J use 7 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤7 := by
        by_contra! high
        have p := BoundaryReaders.residue c id b clear J use 8 (by omega)
        by_cases q : Q.p∣b.val.p
        · exact FifteenQuadraticResidue.exclude h clear q p
        · exact ExceptionalResidues.fifteen h clear q p
      simpa [mark,clear,h] using cap
    · have cap : J.card≤z := by
        rcases rate with rfl|rfl
        · by_contra! high
          exact SeventeenResidue.exclude h clear (free rfl h) (BoundaryReaders.residue c id b clear J use 9 (by omega))
        · omega
      simpa [mark,clear,h] using cap
  · rcases shape with h|h|h|h|h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem account (hyp : Hyp k n) (upper : k≤43) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+7*(classSet c I 15).card+
      (if (classSet c I 5).card=10 then 8 else 9)*(classSet c I 17).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let z := if (classSet c I 5).card=10 then 8 else 9
  have rate : z=8 ∨ z=9 := by unfold z; split <;> omega
  have free (b : BoundaryBlocks.Block c) (eq : z=8) (degree : wt b.val=17) : ¬Q.p∣b.val.p := by
    have ten : (classSet c I 5).card=10 := by unfold z at eq; split at eq <;> omega
    exact free_quadratic hyp (by omega) I ten b degree
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+7*mark (wt b.val=15)+z*mark (wt b.val=17)) := by
    apply Finset.sum_le_sum
    intro b hb
    exact per_block hyp upper id b z rate (free b) (bits b) (fun i hi => (Finset.mem_filter.mp hi).2 ▸ use i)
  let healthy := I.filter fun b => ¬Clear b.val
  have used := slots hyp (by omega) healthy place place_positive (by
    intro b hb
    have h : ¬ Clear b.val := (Finset.mem_filter.mp hb).2
    unfold Clear at h
    push_neg at h
    exact h)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at bound
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+7*(classSet c I 15).card+z*(classSet c I 17).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  refine ⟨I,?_⟩
  change k≤11+_+_+_+_+_+_+_+z*_
  omega

end
end SeventeenSlots

namespace Census43
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts CountProfiles

structure Row where
  b : ℕ
  q : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
deriving Inhabited

def Row.values (r : Row) : Profile 8 := ![r.b,r.q,r.s,r.t,r.u,r.v,r.w,r.x]
def Row.weight (r : Row) := 3*r.b+5*r.q+7*r.s+9*r.t+11*r.u+13*r.v+15*r.w+17*r.x
def Row.price (r : Row) := 2*r.b+3*r.q+4*r.s+5*r.t+6*r.u+7*r.v+8*r.w+9*r.x
def fits (r : Row) (b q s t u v w x : ℕ) := r.b≤b ∧ r.q≤q ∧ r.s≤s ∧ r.t≤t ∧ r.u≤u ∧ r.v≤v ∧ r.w≤w ∧ r.x≤x
instance (r b q s t u v w x) : Decidable (fits r b q s t u v w x) := by unfold fits; infer_instance

def passes (r : Row) := (r.weight≤71 → 43≤72-r.weight+r.price ∧ 215≤3*(72-r.weight)+8+5*r.price) ∧ (71<r.weight → 43≤r.price)
instance (r) : Decidable (passes r) := by unfold passes; infer_instance
def obstacles : Array Row := #[
  ⟨0,0,10,0,0,0,0,0⟩,⟨0,0,0,5,0,0,0,0⟩,⟨0,0,0,0,4,0,0,0⟩,⟨0,0,0,0,0,3,0,0⟩,
  ⟨0,0,0,0,0,0,2,0⟩,⟨0,0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,0,1⟩,⟨0,0,0,0,2,1,0,0⟩,
  ⟨0,0,0,1,0,2,0,0⟩,⟨0,0,0,1,1,0,1,0⟩,⟨0,0,0,2,0,0,0,1⟩,⟨0,0,1,0,0,1,1,0⟩,
  ⟨0,0,1,0,1,0,0,1⟩,⟨0,0,1,0,3,0,0,0⟩,⟨0,0,0,3,0,1,0,0⟩,⟨0,0,0,0,0,0,1,1⟩,
  ⟨0,0,0,2,2,0,0,0⟩,⟨0,0,2,0,0,2,0,0⟩,⟨0,0,1,2,0,0,1,0⟩,⟨0,0,1,1,1,1,0,0⟩,
  ⟨0,0,1,3,1,0,0,0⟩,⟨0,0,2,0,1,0,1,0⟩,⟨0,0,4,0,0,0,0,1⟩,⟨0,0,6,0,0,1,0,0⟩,
  ⟨0,0,4,0,2,0,0,0⟩,⟨0,0,5,0,0,0,1,0⟩,⟨0,0,0,0,2,0,0,1⟩,⟨0,0,4,3,0,0,0,0⟩,
  ⟨0,0,5,1,1,0,0,0⟩,⟨0,0,0,0,2,0,1,0⟩,⟨0,0,2,2,0,1,0,0⟩,⟨0,0,0,0,1,2,0,0⟩,
  ⟨0,0,3,0,1,1,0,0⟩,⟨0,0,0,1,0,1,1,0⟩,⟨0,0,0,3,0,0,1,0⟩,⟨0,0,0,1,3,0,0,0⟩,
  ⟨0,0,2,1,0,0,0,1⟩,⟨0,0,2,1,2,0,0,0⟩,⟨0,0,2,4,0,0,0,0⟩,⟨0,0,3,1,0,0,1,0⟩,
  ⟨0,0,3,2,1,0,0,0⟩,⟨0,0,4,1,0,1,0,0⟩,⟨0,0,6,2,0,0,0,0⟩,⟨0,0,7,0,1,0,0,0⟩,
  ⟨0,0,8,1,0,0,0,0⟩,⟨0,0,0,0,0,2,1,0⟩,⟨0,0,0,2,1,1,0,0⟩,⟨0,0,0,4,1,0,0,0⟩,
  ⟨0,0,0,0,1,1,1,0⟩,⟨0,0,0,1,1,0,0,1⟩,⟨0,3,8,0,0,0,0,0⟩,⟨0,4,6,1,0,0,0,0⟩,
  ⟨0,5,4,2,0,0,0,0⟩,⟨0,5,5,0,1,0,0,0⟩,⟨0,6,2,3,0,0,0,0⟩,⟨0,6,3,1,1,0,0,0⟩,
  ⟨0,6,4,0,0,1,0,0⟩,⟨0,6,6,0,0,0,0,0⟩,⟨0,7,0,4,0,0,0,0⟩,⟨0,7,1,2,1,0,0,0⟩,
  ⟨0,7,2,0,2,0,0,0⟩,⟨0,7,2,1,0,1,0,0⟩,⟨0,7,3,0,0,0,1,0⟩,⟨0,7,4,1,0,0,0,0⟩,
  ⟨0,8,0,1,2,0,0,0⟩,⟨0,8,0,2,0,1,0,0⟩,⟨0,8,1,0,1,1,0,0⟩,⟨0,8,1,1,0,0,1,0⟩,
  ⟨0,8,2,2,0,0,0,0⟩,⟨0,8,3,0,1,0,0,0⟩,⟨0,9,0,0,0,2,0,0⟩,⟨0,9,0,0,1,0,1,0⟩,
  ⟨0,9,0,3,0,0,0,0⟩,⟨0,9,1,1,1,0,0,0⟩,⟨0,9,2,0,0,1,0,0⟩,⟨0,7,0,3,1,0,0,0⟩,
  ⟨0,8,0,0,3,0,0,0⟩,⟨0,8,0,1,1,1,0,0⟩,⟨0,8,0,2,0,0,1,0⟩,⟨0,8,2,0,0,0,0,1⟩,
  ⟨0,9,0,0,0,1,1,0⟩,⟨0,9,0,1,0,0,0,1⟩,⟨1,1,9,0,0,0,0,0⟩,⟨1,2,7,1,0,0,0,0⟩,
  ⟨1,3,5,2,0,0,0,0⟩,⟨1,3,6,0,1,0,0,0⟩,⟨1,4,3,3,0,0,0,0⟩,⟨1,4,4,1,1,0,0,0⟩,
  ⟨1,4,5,0,0,1,0,0⟩,⟨1,4,7,0,0,0,0,0⟩,⟨1,5,1,4,0,0,0,0⟩,⟨1,5,2,2,1,0,0,0⟩,
  ⟨1,5,3,0,2,0,0,0⟩,⟨1,5,3,1,0,1,0,0⟩,⟨1,5,4,0,0,0,1,0⟩,⟨1,5,5,1,0,0,0,0⟩,
  ⟨1,6,1,1,2,0,0,0⟩,⟨1,6,1,2,0,1,0,0⟩,⟨1,6,2,0,1,1,0,0⟩,⟨1,6,2,1,0,0,1,0⟩,
  ⟨1,6,3,2,0,0,0,0⟩,⟨1,6,4,0,1,0,0,0⟩,⟨1,7,1,0,0,2,0,0⟩,⟨1,7,1,0,1,0,1,0⟩,
  ⟨1,7,1,3,0,0,0,0⟩,⟨1,7,2,1,1,0,0,0⟩,⟨1,7,3,0,0,1,0,0⟩,⟨1,8,0,2,1,0,0,0⟩,
  ⟨1,8,1,0,2,0,0,0⟩,⟨1,8,1,1,0,1,0,0⟩,⟨1,8,2,0,0,0,1,0⟩,⟨1,9,1,0,0,0,0,1⟩,
  ⟨3,5,0,3,1,0,0,0⟩,⟨3,6,0,0,3,0,0,0⟩,⟨3,6,0,1,1,1,0,0⟩,⟨3,6,0,2,0,0,1,0⟩,
  ⟨0,7,3,0,0,0,0,1⟩,⟨0,8,1,1,0,0,0,1⟩,⟨0,9,0,0,1,0,0,1⟩,⟨0,10,0,0,2,0,0,0⟩,
  ⟨0,10,0,1,0,1,0,0⟩,⟨0,10,1,0,0,0,1,0⟩,⟨1,6,3,0,0,0,0,1⟩,⟨1,7,1,1,0,0,0,1⟩,
  ⟨1,8,0,0,0,1,1,0⟩,⟨1,8,0,0,1,0,0,1⟩,⟨1,9,0,0,1,1,0,0⟩,⟨1,9,0,1,0,0,1,0⟩,
  ⟨2,2,8,0,0,0,0,0⟩,⟨2,3,6,1,0,0,0,0⟩,⟨2,4,4,2,0,0,0,0⟩,⟨2,4,5,0,1,0,0,0⟩,
  ⟨2,5,2,3,0,0,0,0⟩,⟨2,5,3,1,1,0,0,0⟩,⟨2,5,4,0,0,1,0,0⟩,⟨2,6,0,4,0,0,0,0⟩,
  ⟨2,6,1,2,1,0,0,0⟩,⟨2,6,2,0,2,0,0,0⟩,⟨2,6,2,1,0,1,0,0⟩,⟨2,6,3,0,0,0,1,0⟩,
  ⟨2,7,0,1,2,0,0,0⟩,⟨2,7,0,2,0,1,0,0⟩,⟨2,7,1,0,1,1,0,0⟩,⟨2,7,1,1,0,0,1,0⟩,
  ⟨2,7,2,0,0,0,0,1⟩,⟨2,8,0,1,0,0,0,1⟩,⟨3,0,9,0,0,0,0,0⟩,⟨3,1,7,1,0,0,0,0⟩,
  ⟨3,2,5,2,0,0,0,0⟩,⟨3,2,6,0,1,0,0,0⟩,⟨3,3,3,3,0,0,0,0⟩,⟨3,3,4,1,1,0,0,0⟩,
  ⟨3,3,5,0,0,1,0,0⟩,⟨3,4,1,4,0,0,0,0⟩,⟨3,4,2,2,1,0,0,0⟩,⟨3,4,3,0,2,0,0,0⟩,
  ⟨3,4,3,1,0,1,0,0⟩,⟨3,4,4,0,0,0,1,0⟩,⟨3,5,1,1,2,0,0,0⟩,⟨3,5,1,2,0,1,0,0⟩,
  ⟨3,5,2,0,1,1,0,0⟩,⟨3,5,2,1,0,0,1,0⟩,⟨3,5,3,0,0,0,0,1⟩,⟨3,6,1,0,0,2,0,0⟩,
  ⟨3,6,1,0,1,0,1,0⟩,⟨3,6,1,1,0,0,0,1⟩,⟨3,7,0,0,1,0,0,1⟩]
def geometry : Array Row := #[
  ⟨0,9,5,0,0,0,0,0⟩,⟨0,10,0,2,1,0,0,0⟩,⟨0,10,3,1,0,0,0,0⟩,⟨0,10,4,0,0,0,0,0⟩,
  ⟨1,8,5,0,0,0,0,0⟩,⟨1,9,3,1,0,0,0,0⟩,⟨1,10,1,2,0,0,0,0⟩,⟨1,10,2,0,1,0,0,0⟩,
  ⟨2,9,4,0,0,0,0,0⟩,⟨3,7,5,0,0,0,0,0⟩,⟨3,8,3,1,0,0,0,0⟩,⟨4,3,7,0,0,0,0,0⟩,
  ⟨4,4,5,1,0,0,0,0⟩,⟨4,5,3,2,0,0,0,0⟩,⟨4,5,4,0,1,0,0,0⟩,⟨4,5,6,0,0,0,0,0⟩,
  ⟨4,6,1,3,0,0,0,0⟩,⟨4,6,2,1,1,0,0,0⟩,⟨4,6,3,0,0,1,0,0⟩,⟨4,6,4,1,0,0,0,0⟩,
  ⟨4,6,5,0,0,0,0,0⟩,⟨4,7,2,2,0,0,0,0⟩,⟨4,7,3,0,1,0,0,0⟩,⟨5,6,2,0,0,0,0,1⟩]
def row (i : Fin 167) := obstacles[i.val]!
def last (i : Fin 24) := geometry[i.val]!
theorem invalid : ∀ i,¬passes (row i) := by decide +kernel
end Census43

namespace Census43
private def Below (a b : Row) := fits a b.b b.q b.s b.t b.u b.v b.w b.x
private instance (a b : Row) : Decidable (Below a b) := by unfold Below; infer_instance
private def readers (x : Row) := x.b+2*x.q+3*x.s+4*x.t+5*x.u+6*x.v+7*x.w+8*x.x
private def Guard (l h : Row) := 11<l.b+l.q ∨ readers h+(if l.q=10 ∧ h.q=10 then 0 else h.x)<32
private instance (l h : Row) : Decidable (Guard l h) := by unfold Guard; infer_instance
private inductive Axis | b | q | s | t | u | v | w | x
private def get (x : Row) : Axis→ℕ
  | .b => x.b
  | .q => x.q
  | .s => x.s
  | .t => x.t
  | .u => x.u
  | .v => x.v
  | .w => x.w
  | .x => x.x
private def put (x : Row) (v : ℕ) : Axis→Row
  | .b => {x with b:=v}
  | .q => {x with q:=v}
  | .s => {x with s:=v}
  | .t => {x with t:=v}
  | .u => {x with u:=v}
  | .v => {x with v:=v}
  | .w => {x with w:=v}
  | .x => {x with x:=v}

private theorem below_trans {a b c : Row} (ab : Below a b) (bc : Below b c) : Below a c := by
  unfold Below fits at *
  exact ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.1.trans bc.2.2.1,ab.2.2.2.1.trans bc.2.2.2.1,ab.2.2.2.2.1.trans bc.2.2.2.2.1,ab.2.2.2.2.2.1.trans bc.2.2.2.2.2.1,ab.2.2.2.2.2.2.1.trans bc.2.2.2.2.2.2.1,ab.2.2.2.2.2.2.2.trans bc.2.2.2.2.2.2.2⟩

private theorem trim_hi (x h : Row) (j : Axis) (c : ℕ) (le : Below x h) (cut : get x j<c) : Below x (put h (c-1) j) := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem trim_lo (l x : Row) (j : Axis) (c : ℕ) (le : Below l x) (cut : c≤get x j) : Below (put l c j) x := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem skipped (x l h : Row) (lo : Below l x) (hi : Below x h) (g : Guard l h)
    (slots : x.b+x.q≤11) (many : 32≤readers x+(if x.q=10 then 0 else x.x)) : False := by
  unfold Guard readers at g
  unfold Below fits at lo hi
  unfold readers at many
  split_ifs at g many <;> omega

private inductive Tree
  | skip
  | g (i : Fin 24)
  | o (i : Fin 167)
  | branch (j : Axis) (cut : ℕ) (low high : Tree)

private def Tree.valid : Tree→Row→Row→Bool
  | .skip,l,h => decide (Guard l h)
  | .g i,l,_ => decide (Below (last i) l)
  | .o i,l,_ => decide (Below (row i) l)
  | .branch j c a b,l,h => a.valid l (put h (c-1) j) && b.valid (put l c j) h

private theorem Tree.sound (tree : Tree) (x : Row) (slots : x.b+x.q≤11)
    (many : 32≤readers x+(if x.q=10 then 0 else x.x)) :
    ∀ l h,tree.valid l h=true → Below l x → Below x h → (∃ i,Below (last i) x) ∨ ∃ i,Below (row i) x := by
  induction tree with
  | skip =>
    intro l h ok lo hi
    exact (skipped x l h lo hi (of_decide_eq_true ok) slots many).elim
  | g i =>
    intro l h ok lo _
    exact Or.inl ⟨i,below_trans (of_decide_eq_true ok) lo⟩
  | o i =>
    intro l h ok lo _
    exact Or.inr ⟨i,below_trans (of_decide_eq_true ok) lo⟩
  | branch j c a b left right =>
    intro l h ok lo hi
    change _ && _ = true at ok
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp ok
    by_cases cut : get x j<c
    · exact left _ _ low lo (trim_hi x h j c hi cut)
    · exact right _ _ high (trim_lo l x j c lo (Nat.le_of_not_gt cut)) hi

private def lower : Row := ⟨0,0,0,0,0,0,0,0⟩
private def upper : Row := ⟨5,10,9,4,3,2,1,1⟩

private def certificate : Tree :=
  .branch .u 2
    (.branch .x 1
    (.branch .v 2
    (.branch .s 5
    (.branch .t 4
    (.branch .t 3
    (.branch .q 10
    (.branch .q 9
    (.branch .q 1
    (.branch .u 1
    (.branch .s 2 (.skip)
    (.branch .v 1
    (.branch .t 2 (.skip)
    (.branch .w 1 (.skip) (.o 18)))
    (.branch .w 1 (.skip) (.o 11))))
    (.branch .w 1
    (.branch .t 2
    (.branch .s 4 (.skip)
    (.branch .v 1 (.skip) (.o 32)))
    (.branch .v 1 (.skip) (.o 46)))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 9)) (.o 21))))
    (.branch .q 8
    (.branch .b 5
    (.branch .q 2
    (.branch .s 2
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 46))))
    (.branch .v 1
    (.branch .u 1
    (.branch .t 2 (.skip)
    (.branch .w 1 (.skip) (.o 18)))
    (.branch .w 1 (.skip) (.o 21)))
    (.branch .t 2
    (.branch .w 1
    (.branch .s 3 (.skip)
    (.branch .u 1 (.skip) (.o 32))) (.o 11)) (.o 30))))
    (.branch .b 1
    (.branch .q 3
    (.branch .t 1
    (.branch .s 4 (.skip)
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 32))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9))
    (.branch .s 1 (.skip) (.o 19)))))
    (.branch .q 4
    (.branch .t 2
    (.branch .v 1
    (.branch .s 4 (.skip)
    (.branch .t 1 (.skip)
    (.branch .w 1 (.skip) (.o 39))))
    (.branch .w 1
    (.branch .s 4 (.skip)
    (.branch .t 1 (.skip) (.o 41)))
    (.branch .s 1 (.skip) (.o 11))))
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .v 1 (.skip) (.o 30)))
    (.branch .s 1
    (.branch .u 1 (.skip) (.o 9)) (.o 18))))
    (.branch .s 1
    (.branch .q 7
    (.branch .t 1 (.skip)
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .w 1 (.skip) (.o 9))))
    (.branch .t 2
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 48))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 46)))))
    (.branch .v 1
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .s 3
    (.branch .q 7 (.skip)
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 59))))
    (.branch .q 6
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 40)))
    (.branch .u 1
    (.branch .s 4 (.skip)
    (.branch .t 2 (.skip) (.o 52)))
    (.branch .t 1 (.skip) (.o 55))))))
    (.branch .u 1
    (.branch .s 3
    (.branch .t 2 (.skip) (.o 18))
    (.branch .q 7
    (.branch .t 1 (.skip) (.o 39)) (.o 62)))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 9)) (.o 21))))
    (.branch .t 2
    (.branch .w 1
    (.branch .s 3
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 19)))
    (.branch .u 1
    (.branch .s 4
    (.branch .q 7 (.skip)
    (.branch .t 1 (.skip) (.o 61)))
    (.branch .q 6
    (.branch .t 1 (.skip) (.o 41)) (.o 56))) (.o 32))) (.o 11))
    (.branch .s 2
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 11)) (.o 19)) (.o 30)))))))
    (.branch .q 3
    (.branch .v 1
    (.branch .w 1
    (.branch .s 4 (.skip)
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 40))))
    (.branch .u 1
    (.branch .s 1 (.skip)
    (.branch .t 2 (.skip) (.o 18)))
    (.branch .s 2 (.skip) (.o 21))))
    (.branch .w 1
    (.branch .t 2
    (.branch .s 4
    (.branch .s 3 (.skip)
    (.branch .u 1 (.skip) (.o 32)))
    (.branch .t 1 (.skip) (.o 41)))
    (.branch .s 2 (.skip) (.o 30)))
    (.branch .s 1
    (.branch .t 1 (.skip) (.o 33)) (.o 11))))
    (.branch .q 4
    (.branch .t 1
    (.branch .v 1
    (.branch .s 4 (.skip)
    (.branch .u 1 (.skip)
    (.branch .w 1 (.skip) (.o 21))))
    (.branch .w 1
    (.branch .s 4 (.skip)
    (.branch .u 1 (.skip) (.o 32)))
    (.branch .s 1 (.skip) (.o 11))))
    (.branch .u 1
    (.branch .v 1
    (.branch .s 4
    (.branch .s 3 (.skip)
    (.branch .w 1 (.skip) (.o 39)))
    (.branch .w 1 (.skip) (.o 39)))
    (.branch .w 1
    (.branch .t 2
    (.branch .s 4 (.skip) (.o 41))
    (.branch .s 2 (.skip) (.o 30))) (.o 33)))
    (.branch .w 1
    (.branch .v 1
    (.branch .s 4
    (.branch .s 3 (.skip)
    (.branch .t 2 (.skip) (.o 40)))
    (.branch .t 2 (.skip) (.o 40)))
    (.branch .s 1 (.skip) (.o 19))) (.o 9))))
    (.branch .b 2
    (.branch .s 1
    (.branch .t 2
    (.branch .v 1 (.skip)
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .w 1 (.skip) (.o 48)))
    (.branch .w 1 (.skip) (.o 33))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 46))))
    (.branch .v 1
    (.branch .w 1
    (.branch .u 1
    (.branch .q 6 (.skip)
    (.branch .s 3 (.skip)
    (.branch .t 2 (.skip) (.o 100))))
    (.branch .s 3
    (.branch .q 6 (.skip)
    (.branch .s 2 (.skip)
    (.branch .t 2 (.skip) (.o 91))))
    (.branch .t 2
    (.branch .s 4
    (.branch .q 6 (.skip)
    (.branch .t 1 (.skip) (.o 55)))
    (.branch .q 6
    (.branch .t 1 (.skip) (.o 87)) (.o 101))) (.o 40))))
    (.branch .u 1
    (.branch .t 2
    (.branch .s 3
    (.branch .q 7 (.skip)
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 99))))
    (.branch .s 4
    (.branch .t 1 (.skip) (.o 39))
    (.branch .q 5
    (.branch .t 1 (.skip) (.o 39)) (.o 94)))) (.o 18))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 9)) (.o 21))))
    (.branch .t 2
    (.branch .w 1
    (.branch .s 3
    (.branch .t 1
    (.branch .q 7 (.skip)
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 98))))
    (.branch .u 1 (.skip) (.o 19)))
    (.branch .q 7
    (.branch .u 1
    (.branch .q 5 (.skip)
    (.branch .t 1 (.skip) (.o 93))) (.o 32)) (.o 106))) (.o 11))
    (.branch .q 6
    (.branch .s 2
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 11)) (.o 19)) (.o 30)) (.o 97)))))
    (.branch .s 4
    (.branch .q 5
    (.branch .s 1
    (.branch .t 1 (.skip)
    (.branch .v 1
    (.branch .u 1 (.skip)
    (.branch .w 1 (.skip) (.o 9)))
    (.branch .w 1 (.skip) (.o 33))))
    (.branch .v 1
    (.branch .t 2
    (.branch .s 2 (.skip)
    (.branch .u 1
    (.branch .b 4 (.skip)
    (.branch .s 3 (.skip)
    (.branch .t 1 (.skip)
    (.branch .w 1 (.skip) (.o 39)))))
    (.branch .w 1 (.skip) (.o 21))))
    (.branch .w 1
    (.branch .s 3 (.skip)
    (.branch .u 1 (.skip) (.o 40))) (.o 18)))
    (.branch .u 1
    (.branch .t 2
    (.branch .w 1 (.skip) (.o 11))
    (.branch .s 2
    (.branch .w 1 (.skip) (.o 11)) (.o 30)))
    (.branch .t 1
    (.branch .s 3
    (.branch .w 1 (.skip) (.o 11)) (.o 32)) (.o 19)))))
    (.branch .b 3
    (.branch .q 6
    (.branch .s 1
    (.branch .t 1 (.skip)
    (.branch .w 1 (.skip)
    (.branch .u 1
    (.branch .v 1 (.skip) (.o 33)) (.o 9))))
    (.branch .v 1
    (.branch .t 2
    (.branch .s 2 (.skip)
    (.branch .w 1 (.skip)
    (.branch .u 1
    (.branch .s 3 (.skip)
    (.branch .t 1 (.skip) (.o 39))) (.o 21))))
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 91))) (.o 18)))
    (.branch .u 1
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .t 2 (.skip) (.o 30))) (.o 11))
    (.branch .t 1
    (.branch .s 3
    (.branch .w 1 (.skip) (.o 11)) (.o 32)) (.o 19)))))
    (.branch .s 3
    (.branch .s 1
    (.branch .t 2
    (.branch .w 1 (.skip)
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 48)))
    (.branch .u 1
    (.branch .v 1 (.skip) (.o 33)) (.o 9))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 46))))
    (.branch .v 1
    (.branch .t 2
    (.branch .w 1 (.skip)
    (.branch .q 7
    (.branch .u 1 (.skip)
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 9)) (.o 21)))
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 103)) (.o 143))))
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 18)) (.o 136)))
    (.branch .t 2
    (.branch .w 1
    (.branch .q 7
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 19)))
    (.branch .u 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 61))) (.o 142))) (.o 11)) (.o 97))))
    (.branch .t 2
    (.branch .w 1
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 32)))
    (.branch .u 1
    (.branch .v 1 (.skip) (.o 93)) (.o 55))) (.o 139)) (.o 100))))
    (.branch .q 6
    (.branch .s 1
    (.branch .t 2
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 48))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 46))))
    (.branch .v 1
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip)
    (.branch .s 3
    (.branch .t 2 (.skip) (.o 91)) (.o 133)))))
    (.branch .t 1
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 21)))
    (.branch .s 2
    (.branch .t 2
    (.branch .u 1 (.skip) (.o 9)) (.o 18)) (.o 161))))
    (.branch .t 2
    (.branch .u 1
    (.branch .w 1
    (.branch .s 3 (.skip)
    (.branch .t 1 (.skip) (.o 93))) (.o 11))
    (.branch .s 2
    (.branch .t 1
    (.branch .w 1 (.skip) (.o 11)) (.o 19)) (.o 160))) (.o 159))))
    (.branch .t 2
    (.branch .s 3
    (.branch .b 4
    (.branch .q 7
    (.branch .u 1
    (.branch .w 1 (.skip)
    (.branch .v 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 99)))
    (.branch .s 1
    (.branch .t 1 (.skip) (.o 33)) (.o 11))))
    (.branch .w 1
    (.branch .v 1 (.skip)
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 114)) (.o 98)))
    (.branch .s 1
    (.branch .v 1 (.skip) (.o 48)) (.o 164))))
    (.branch .s 1
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 48))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 114))))
    (.branch .t 1
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 11)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 103)) (.o 142)))
    (.branch .w 1
    (.branch .s 2
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 19)))
    (.branch .u 1
    (.branch .v 1 (.skip) (.o 61)) (.o 105))) (.o 143)))))
    (.branch .q 7
    (.branch .v 1
    (.branch .w 1 (.skip)
    (.branch .u 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 99)))
    (.branch .s 1
    (.branch .t 1 (.skip) (.o 9)) (.o 164))))
    (.branch .s 1
    (.branch .w 1 (.skip)
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 48)) (.o 33)))
    (.branch .w 1
    (.branch .s 2
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 19)))
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 98)) (.o 138))) (.o 11))))
    (.branch .s 1
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 48))))
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 33)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 114))))
    (.branch .t 1
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .w 1 (.skip) (.o 11)))
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 103)) (.o 142)))
    (.branch .w 1
    (.branch .s 2
    (.branch .u 1 (.skip)
    (.branch .v 1 (.skip) (.o 19)))
    (.branch .u 1
    (.branch .v 1 (.skip) (.o 61)) (.g 17))) (.o 143))))))
    (.branch .w 1
    (.branch .u 1
    (.branch .v 1 (.skip)
    (.branch .q 7
    (.branch .t 1 (.skip) (.o 93)) (.o 106)))
    (.branch .t 1
    (.branch .v 1
    (.branch .b 4 (.skip)
    (.branch .q 7 (.skip) (.g 22))) (.o 32)) (.o 55))) (.o 139)))
    (.branch .s 3
    (.branch .u 1
    (.branch .v 1
    (.branch .w 1
    (.branch .b 4 (.skip)
    (.branch .q 7 (.skip)
    (.branch .s 2 (.skip) (.g 21)))) (.o 115))
    (.branch .q 7
    (.branch .s 1
    (.branch .w 1 (.skip) (.o 33)) (.o 97)) (.o 141)))
    (.branch .s 1
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 46)) (.o 136))) (.o 100))))))
    (.branch .v 1
    (.branch .w 1
    (.branch .t 1
    (.branch .q 6 (.skip)
    (.branch .u 1 (.skip) (.o 101)))
    (.branch .t 2
    (.branch .u 1
    (.branch .b 4
    (.branch .q 7 (.skip) (.o 63))
    (.branch .q 6 (.skip) (.g 19))) (.o 87)) (.o 130)))
    (.branch .b 3
    (.branch .q 5
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 21)) (.o 39)) (.o 94)) (.o 157)))
    (.branch .q 5
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 11)) (.o 32)) (.o 41)) (.o 134)))))))))
    (.branch .q 7
    (.branch .q 2
    (.branch .u 1
    (.branch .v 1
    (.branch .s 4 (.skip)
    (.branch .t 1 (.skip)
    (.branch .w 1 (.skip) (.o 39))))
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .t 2 (.skip) (.o 30)))
    (.branch .s 1 (.skip) (.o 11))))
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .v 1
    (.branch .s 3 (.skip)
    (.branch .t 2 (.skip) (.o 40)))
    (.branch .t 1 (.skip) (.o 19))))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 9)) (.o 21))))
    (.branch .q 3
    (.branch .w 1
    (.branch .v 1
    (.branch .s 4 (.skip)
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 40))))
    (.branch .s 2 (.skip)
    (.branch .u 1
    (.branch .t 2 (.skip) (.o 30))
    (.branch .s 3
    (.branch .t 1 (.skip) (.o 19)) (.o 32)))))
    (.branch .s 1
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 9)))
    (.branch .t 2
    (.branch .v 1
    (.branch .t 1
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 21)))
    (.branch .s 3 (.skip) (.o 39))) (.o 11)) (.o 18))))
    (.branch .s 1
    (.branch .u 1
    (.branch .t 1 (.skip)
    (.branch .v 1
    (.branch .q 6 (.skip)
    (.branch .t 2 (.skip)
    (.branch .w 1 (.skip) (.o 115))))
    (.branch .w 1 (.skip) (.o 33))))
    (.branch .w 1
    (.branch .t 2
    (.branch .q 6 (.skip)
    (.branch .t 1 (.skip)
    (.branch .v 1 (.skip) (.o 114))))
    (.branch .v 1 (.skip) (.o 46)))
    (.branch .t 1
    (.branch .v 1 (.skip) (.o 48)) (.o 9))))
    (.branch .v 1
    (.branch .t 2
    (.branch .s 2
    (.branch .u 1 (.skip)
    (.branch .t 1
    (.branch .q 6 (.skip)
    (.branch .w 1 (.skip) (.o 164)))
    (.branch .w 1 (.skip) (.o 9))))
    (.branch .u 1
    (.branch .q 6
    (.branch .t 1
    (.branch .s 4 (.skip)
    (.branch .q 4 (.skip)
    (.branch .w 1 (.skip) (.o 157))))
    (.branch .w 1 (.skip)
    (.branch .q 5
    (.branch .s 3 (.skip) (.o 39)) (.o 161))))
    (.branch .w 1
    (.branch .s 4 (.skip)
    (.branch .t 1 (.skip) (.g 19)))
    (.branch .s 3
    (.branch .t 1 (.skip) (.o 99)) (.o 139))))
    (.branch .w 1
    (.branch .q 5
    (.branch .s 4 (.skip)
    (.branch .t 1 (.skip) (.o 151)))
    (.branch .t 1
    (.branch .s 4 (.skip) (.g 14))
    (.branch .q 6
    (.branch .s 3 (.skip) (.o 133)) (.g 17)))) (.o 21))))
    (.branch .s 4
    (.branch .w 1
    (.branch .s 3
    (.branch .q 4 (.skip)
    (.branch .u 1 (.skip)
    (.branch .q 6
    (.branch .s 2 (.skip) (.o 154)) (.o 136))))
    (.branch .q 5
    (.branch .u 1 (.skip) (.o 40)) (.g 13))) (.o 18))
    (.branch .q 4
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 18)) (.o 40)) (.o 130))))
    (.branch .t 2
    (.branch .w 1
    (.branch .t 1
    (.branch .s 3
    (.branch .q 5 (.skip)
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 160))))
    (.branch .u 1
    (.branch .q 5 (.skip)
    (.branch .q 6
    (.branch .s 4 (.skip) (.o 134)) (.g 18))) (.o 32)))
    (.branch .s 4
    (.branch .u 1
    (.branch .s 3
    (.branch .q 6 (.skip)
    (.branch .s 2 (.skip) (.o 138)))
    (.branch .q 4 (.skip) (.o 156))) (.o 19)) (.o 41))) (.o 11))
    (.branch .q 5
    (.branch .s 2
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 11)) (.o 19)) (.o 30)) (.o 159))))))) (.skip)))
    (.branch .b 5
    (.branch .s 4
    (.branch .t 2
    (.branch .s 3
    (.branch .b 4
    (.branch .b 1
    (.branch .v 1
    (.branch .w 1 (.skip)
    (.branch .t 1
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 21)))
    (.branch .s 1
    (.branch .u 1 (.skip) (.o 9)) (.o 67))))
    (.branch .s 1
    (.branch .w 1 (.skip)
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 48)) (.o 33)))
    (.branch .u 1
    (.branch .w 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 61))) (.o 11)) (.o 66))))
    (.branch .v 1
    (.branch .s 2
    (.branch .w 1 (.skip)
    (.branch .s 1
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 9)))
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 103)) (.o 67))))
    (.branch .w 1
    (.branch .t 1 (.skip)
    (.branch .u 1 (.skip) (.o 105))) (.o 110)))
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 124))
    (.branch .s 1
    (.branch .w 1 (.skip) (.o 48)) (.o 66)))
    (.branch .s 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 33)) (.o 77)) (.o 109))))) (.skip))
    (.branch .u 1
    (.branch .b 4
    (.branch .v 1
    (.branch .w 1
    (.branch .b 3 (.skip)
    (.branch .t 1 (.skip) (.g 10))) (.o 62))
    (.branch .b 1
    (.branch .t 1
    (.branch .w 1 (.skip) (.o 11)) (.o 61)) (.o 106))) (.skip)) (.o 69)))
    (.branch .s 2
    (.branch .v 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 78))
    (.branch .b 1
    (.branch .s 1
    (.branch .w 1 (.skip) (.o 9)) (.o 59)) (.o 107))) (.o 65)) (.o 68)))
    (.branch .t 1
    (.branch .u 1
    (.branch .v 1
    (.branch .b 4
    (.branch .w 1 (.skip) (.o 62)) (.skip)) (.o 56)) (.o 69)) (.o 63))) (.skip))))
    (.branch .s 4
    (.branch .b 3
    (.branch .u 1
    (.branch .v 1
    (.branch .s 2
    (.branch .t 1 (.skip)
    (.branch .w 1 (.skip)
    (.branch .s 1
    (.branch .t 2 (.skip) (.o 78)) (.o 67))))
    (.branch .t 1
    (.branch .w 1 (.skip)
    (.branch .b 1
    (.branch .s 3 (.skip) (.o 62)) (.o 110)))
    (.branch .t 2
    (.branch .w 1
    (.branch .b 1 (.skip)
    (.branch .s 3 (.skip) (.g 5))) (.o 67)) (.o 68))))
    (.branch .s 2
    (.branch .t 2
    (.branch .w 1
    (.branch .s 1 (.skip)
    (.branch .b 1 (.skip)
    (.branch .t 1 (.skip) (.o 109)))) (.o 80)) (.o 65)) (.o 74)))
    (.branch .s 3
    (.branch .s 1
    (.branch .w 1
    (.branch .v 1
    (.branch .b 1 (.skip)
    (.branch .t 2 (.skip) (.o 107)))
    (.branch .t 1 (.skip) (.o 77))) (.o 71))
    (.branch .t 1
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 71)) (.o 66)) (.o 73))) (.o 69))) (.skip))
    (.branch .b 3
    (.branch .t 1
    (.branch .u 1
    (.branch .v 1
    (.branch .b 2
    (.branch .w 1 (.skip) (.o 62)) (.g 8)) (.o 56)) (.o 69)) (.o 63)) (.skip))))
    (.branch .b 3
    (.branch .b 2
    (.branch .w 1
    (.branch .v 1
    (.branch .s 1
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.g 1)))
    (.branch .u 1
    (.branch .s 3
    (.branch .t 2 (.skip)
    (.branch .b 1
    (.branch .s 2 (.skip) (.o 68)) (.g 6)))
    (.branch .s 4
    (.branch .t 1 (.skip) (.g 2)) (.g 3)))
    (.branch .s 3
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.g 7))) (.o 73)) (.o 69))))
    (.branch .s 2
    (.branch .t 1
    (.branch .u 1 (.skip)
    (.branch .b 1
    (.branch .s 1 (.skip) (.o 66)) (.o 126))) (.o 120)) (.o 74)))
    (.branch .s 1
    (.branch .u 1
    (.branch .t 2
    (.branch .v 1
    (.branch .b 1 (.skip)
    (.branch .t 1 (.skip) (.o 127))) (.o 80)) (.o 78)) (.o 71)) (.o 121))) (.skip)) (.skip)))
    (.branch .v 1
    (.branch .s 4
    (.branch .q 10
    (.branch .q 9
    (.branch .w 1
    (.branch .s 1
    (.branch .u 1
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip)
    (.branch .q 8 (.skip) (.skip))))
    (.branch .q 1 (.skip)
    (.branch .q 5 (.skip)
    (.branch .b 3
    (.branch .q 7 (.skip) (.o 75)) (.o 112)))))
    (.branch .q 1 (.skip)
    (.branch .u 1
    (.branch .q 2 (.skip)
    (.branch .q 8
    (.branch .q 7
    (.branch .s 2
    (.branch .b 5 (.skip)
    (.branch .q 6 (.skip) (.g 16)))
    (.branch .q 4
    (.branch .b 5 (.skip)
    (.branch .q 3 (.skip)
    (.branch .s 3 (.skip) (.o 150))))
    (.branch .b 1
    (.branch .q 6 (.skip) (.o 54))
    (.branch .q 5
    (.branch .s 3 (.skip) (.o 86))
    (.branch .b 2
    (.branch .s 3 (.skip) (.o 86)) (.o 132))))))
    (.branch .b 1
    (.branch .s 2 (.skip) (.o 54)) (.o 104)))
    (.branch .b 1
    (.branch .s 2 (.skip) (.o 54)) (.o 104)))) (.o 20)))) (.o 34)) (.o 72)) (.o 72)) (.o 27)) (.o 14)))
    (.branch .s 2
    (.branch .u 1
    (.branch .v 1
    (.branch .q 1 (.skip)
    (.branch .q 10
    (.branch .q 9
    (.branch .q 8
    (.branch .w 1
    (.branch .q 4 (.skip)
    (.branch .q 7
    (.branch .b 3
    (.branch .q 6 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 1 (.skip) (.o 90))))
    (.branch .q 6
    (.branch .s 1 (.skip) (.o 153)) (.o 135))) (.o 58))) (.o 34)) (.o 58)) (.o 58)) (.o 58))) (.o 14)) (.o 47)) (.o 38)))
    (.branch .t 4
    (.branch .t 3
    (.branch .q 10
    (.branch .q 9
    (.branch .v 1
    (.branch .t 2
    (.branch .q 8
    (.branch .q 7
    (.branch .q 6
    (.branch .u 1
    (.branch .w 1
    (.branch .q 3
    (.branch .s 6 (.skip)
    (.branch .s 8
    (.branch .b 3 (.skip)
    (.branch .s 7 (.skip)
    (.branch .q 1 (.skip)
    (.branch .t 1 (.skip) (.o 147)))))
    (.branch .t 1
    (.branch .b 3
    (.branch .q 2 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 9 (.skip) (.o 82))))
    (.branch .q 2
    (.branch .s 9 (.skip) (.o 146)) (.o 128))) (.o 44))))
    (.branch .s 9
    (.branch .s 6
    (.branch .b 3 (.skip)
    (.branch .q 4 (.skip)
    (.branch .t 1 (.skip)
    (.branch .b 4
    (.branch .q 5 (.skip) (.o 95)) (.g 12)))))
    (.branch .t 1
    (.branch .s 8
    (.branch .q 4
    (.branch .b 5 (.skip)
    (.branch .s 7 (.skip) (.g 11)))
    (.branch .s 7
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip)
    (.branch .q 5 (.skip) (.g 15))))
    (.branch .b 1 (.skip) (.o 89)))) (.o 50))
    (.branch .b 3
    (.branch .b 2
    (.branch .q 4
    (.branch .s 7 (.skip)
    (.branch .b 1
    (.branch .s 8 (.skip) (.o 44)) (.o 83))) (.o 51)) (.o 129)) (.o 129)))) (.o 50))) (.o 25))
    (.branch .s 7
    (.branch .t 1
    (.branch .q 5
    (.branch .w 1
    (.branch .b 1 (.skip)
    (.branch .s 6
    (.branch .b 2 (.skip)
    (.branch .q 4 (.skip) (.o 131)))
    (.branch .b 3
    (.branch .q 4 (.skip) (.o 85))
    (.branch .q 2 (.skip) (.o 149))))) (.o 21)) (.o 53)) (.o 28)) (.o 43)))
    (.branch .s 6
    (.branch .u 1
    (.branch .b 5
    (.branch .t 1
    (.branch .w 1 (.skip) (.o 25))
    (.branch .b 1
    (.branch .w 1 (.skip) (.o 25)) (.o 95))) (.g 20)) (.o 53)) (.o 57)))
    (.branch .b 3
    (.branch .s 6
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 25)) (.o 53)) (.o 63)) (.o 57)) (.g 9)))
    (.branch .b 1
    (.branch .s 6
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 25)) (.o 53)) (.o 63)) (.o 57)) (.g 4)))
    (.branch .s 6
    (.branch .u 1
    (.branch .q 4
    (.branch .w 1
    (.branch .b 3 (.skip)
    (.branch .q 2 (.skip) (.o 148))) (.o 18))
    (.branch .b 1
    (.branch .q 5
    (.branch .w 1 (.skip) (.o 18)) (.o 52)) (.o 84))) (.o 28)) (.o 42)))
    (.branch .s 6
    (.branch .t 1
    (.branch .u 1
    (.branch .q 4
    (.branch .w 1
    (.branch .b 3 (.skip)
    (.branch .q 3 (.skip) (.o 152))) (.o 11))
    (.branch .b 1
    (.branch .q 6
    (.branch .w 1 (.skip) (.o 11)) (.o 56)) (.o 88))) (.o 32)) (.o 41)) (.o 23))) (.g 0)) (.g 0)) (.o 27)) (.o 27)))
    (.branch .s 5
    (.branch .s 2
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1
    (.branch .q 1 (.skip)
    (.branch .q 6 (.skip)
    (.branch .q 7
    (.branch .b 3 (.skip)
    (.branch .s 1 (.skip) (.o 163)))
    (.branch .b 5
    (.branch .q 9
    (.branch .s 1
    (.branch .b 4 (.skip)
    (.branch .q 8 (.skip) (.skip)))
    (.branch .b 1 (.skip) (.o 102))) (.o 70)) (.skip))))) (.o 45)) (.o 31)) (.o 8)) (.o 17)) (.o 17)))
    (.branch .t 2
    (.branch .s 5
    (.branch .v 1
    (.branch .s 4
    (.branch .u 1
    (.branch .w 1
    (.branch .s 2
    (.branch .q 1 (.skip)
    (.branch .q 2 (.skip)
    (.branch .q 10
    (.branch .q 3 (.skip)
    (.branch .q 9
    (.branch .t 1
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip)
    (.branch .q 8 (.skip) (.skip))))
    (.branch .q 4 (.skip)
    (.branch .q 5 (.skip)
    (.branch .b 1
    (.branch .q 8 (.skip)
    (.branch .s 1 (.skip) (.o 117)))
    (.branch .q 8
    (.branch .b 2 (.skip)
    (.branch .s 1
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .q 6 (.skip)
    (.branch .b 3
    (.branch .q 7 (.skip) (.o 123)) (.o 165)))))
    (.branch .b 2
    (.branch .s 1 (.skip) (.o 117)) (.o 145)))))))
    (.branch .b 3
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 1 (.skip) (.o 111))) (.o 81)) (.skip))))
    (.branch .b 3
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 1 (.skip) (.o 111))) (.o 81)) (.skip)))))
    (.branch .t 1
    (.branch .q 5 (.skip)
    (.branch .b 5
    (.branch .q 6
    (.branch .b 4 (.skip)
    (.branch .s 3 (.skip) (.o 162)))
    (.branch .b 2
    (.branch .s 3
    (.branch .q 8 (.skip) (.o 79))
    (.branch .q 7 (.skip) (.o 116)))
    (.branch .q 7
    (.branch .s 3 (.skip) (.o 122)) (.o 144))))
    (.branch .q 6
    (.branch .s 3 (.skip) (.o 162)) (.g 23)))) (.o 36))) (.o 15))
    (.branch .s 1
    (.branch .t 1
    (.branch .w 1
    (.branch .q 1 (.skip)
    (.branch .q 6 (.skip)
    (.branch .b 3
    (.branch .q 8 (.skip)
    (.branch .b 1
    (.branch .q 9 (.skip) (.o 118)) (.o 125)))
    (.branch .q 7 (.skip) (.o 166))))) (.o 15)) (.o 49)) (.o 12))) (.o 22)) (.o 6)) (.o 22)) (.o 10)))
    (.branch .t 2
    (.branch .s 5
    (.branch .v 1
    (.branch .w 1
    (.branch .s 4
    (.branch .q 10
    (.branch .u 3
    (.branch .x 1
    (.branch .s 2
    (.branch .q 1 (.skip)
    (.branch .q 9
    (.branch .b 1
    (.branch .q 8 (.skip)
    (.branch .t 1 (.skip) (.o 64)))
    (.branch .q 2 (.skip)
    (.branch .q 8
    (.branch .s 1
    (.branch .q 7 (.skip)
    (.branch .b 2 (.skip)
    (.branch .t 1 (.skip) (.o 140))))
    (.branch .t 1
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .b 3
    (.branch .q 7 (.skip) (.o 96))
    (.branch .q 5 (.skip) (.o 158)))))
    (.branch .s 1
    (.branch .t 1 (.skip) (.o 64)) (.o 108)))))
    (.branch .b 3
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 1 (.skip) (.o 108))) (.o 64)) (.skip))))
    (.branch .q 1 (.skip)
    (.branch .q 2 (.skip)
    (.branch .q 9
    (.branch .q 8
    (.branch .q 7
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 3
    (.branch .b 2 (.skip)
    (.branch .q 6 (.skip) (.o 137)))
    (.branch .b 3
    (.branch .q 6 (.skip) (.o 92))
    (.branch .q 4 (.skip) (.o 155))))) (.o 37)) (.o 60)) (.o 60)) (.o 60))))) (.o 26))
    (.branch .s 1
    (.branch .t 1
    (.branch .x 1
    (.branch .q 5 (.skip)
    (.branch .q 7
    (.branch .b 3 (.skip)
    (.branch .q 6 (.skip) (.o 113)))
    (.branch .b 3
    (.branch .q 8 (.skip) (.o 76)) (.o 113)))) (.o 26)) (.o 35)) (.o 13))) (.o 119)) (.o 24)) (.o 29)) (.o 7)) (.o 24)) (.o 16))

set_option maxRecDepth 4096 in
private theorem checked : certificate.valid lower upper=true := by decide +kernel

theorem covers (b : Fin 6) (q : Fin 11) (s : Fin 10) (t : Fin 5) (u : Fin 4) (v : Fin 3) (w : Fin 2) (extra : Fin 2)
    (slots : b.val+q.val≤11)
    (many : 32≤b.val+2*q.val+3*s.val+4*t.val+5*u.val+6*v.val+7*w.val+8*extra.val+(if q.val=10 then 0 else extra.val)) :
    (∃ i,fits (last i) b q s t u v w extra) ∨ ∃ i,fits (row i) b q s t u v w extra := by
  let x : Row := ⟨b,q,s,t,u,v,w,extra⟩
  have lo : Below lower x := by simp [Below,fits,lower,x]
  have hi : Below x upper := ⟨Nat.le_of_lt_succ b.isLt,Nat.le_of_lt_succ q.isLt,Nat.le_of_lt_succ s.isLt,Nat.le_of_lt_succ t.isLt,Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ v.isLt,Nat.le_of_lt_succ w.isLt,Nat.le_of_lt_succ extra.isLt⟩
  exact certificate.sound x slots many lower upper checked lo hi

end Census43

namespace Census43
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts CountProfiles

theorem convert (r : Row) (p : Profile 8) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) :
    Fits r.values p := by
  rcases h with ⟨a,b,c,d,e,f,g,h⟩
  intro i
  fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact g | exact h

theorem amount (r : Row) : total r.values CountProfiles.weight=r.weight ∧ total r.values cost=r.price := by
  simp [total,Row.values,Row.weight,Row.price,CountProfiles.weight,CountProfiles.cost,Fin.sum_univ_succ,Nat.mul_comm,Nat.add_assoc]

set_option maxRecDepth 8192 in
theorem force {c : Code (PackingReduction.V 43) 43 71} (hyp : Hyp 43 71) (I : Finset (Block c))
    (cubes : (counts (s:=8) I 0)≤5) (quints : (counts (s:=8) I 1)≤10) (slots : counts (s:=8) I 0+counts (s:=8) I 1≤11)
    (readers : 32≤counts (s:=8) I 0+2*counts (s:=8) I 1+3*counts (s:=8) I 2+4*counts (s:=8) I 3+5*counts (s:=8) I 4+6*counts (s:=8) I 5+7*counts (s:=8) I 6+8*counts (s:=8) I 7+
      (if counts (s:=8) I 1=10 then 0 else counts (s:=8) I 7)) : ∃ i,Fits (last i).values (counts (s:=8) I) := by
  let p := counts (s:=8) I
  have checked (r : Row) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) : passes r := by
    obtain ⟨J,_,proof⟩ := realize I _ (convert r p h)
    have test := BoundaryCuts.test c hyp (by rw [finrank_fin_fun]) (by decide) J
    dsimp only at test
    rw [weight_sum proof,cost_sum proof,(amount r).1,(amount r).2] at test
    exact test
  have h2 : p 2<10 := by
    by_contra! too
    exact invalid 0 (checked (row 0) ⟨Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h3 : p 3<5 := by
    by_contra! too
    exact invalid 1 (checked (row 1) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h4 : p 4<4 := by
    by_contra! too
    exact invalid 2 (checked (row 2) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h5 : p 5<3 := by
    by_contra! too
    exact invalid 3 (checked (row 3) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _⟩)
  have h6 : p 6<2 := by
    by_contra! too
    exact invalid 4 (checked (row 4) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _⟩)
  have h7 : p 7<2 := by
    by_contra! too
    exact invalid 5 (checked (row 5) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too⟩)
  let b : Fin 6 := ⟨p 0,Nat.lt_succ_of_le cubes⟩
  let q : Fin 11 := ⟨p 1,Nat.lt_succ_of_le quints⟩
  let s : Fin 10 := ⟨p 2,h2⟩
  let t : Fin 5 := ⟨p 3,h3⟩
  let u : Fin 4 := ⟨p 4,h4⟩
  let v : Fin 3 := ⟨p 5,h5⟩
  let w : Fin 2 := ⟨p 6,h6⟩
  let extra : Fin 2 := ⟨p 7,h7⟩
  rcases covers b q s t u v w extra slots readers with ⟨i,yes⟩|⟨i,no⟩
  · exact ⟨i,convert _ p yes⟩
  · exact (invalid i (checked _ no)).elim

end Census43

namespace Geometry43
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (PackingReduction.V 43) 43 71}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 43 71) (I : Finset (Block c)) (r : ℕ) (p q : Profile 8)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 29+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤71+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤71+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 71+1-43+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := WeightedMirror.count c hyp (by rw [finrank_fin_fun]) (by decide) r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  omega

theorem exclude (hyp : Hyp 43 71) (I : Finset (Block c)) (i : Fin 24) (h : Fits (Census43.last i).values (counts I)) : False := by
  fin_cases i
  · apply mirror hyp I 3 _ ![0,9,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![0,10,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![0,10,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![0,10,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,8,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,9,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,10,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,10,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,9,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,7,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,8,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,5,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,6,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,7,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,7,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![5,0,0,0,0,0,0,0] h <;> decide +kernel

end
end Geometry43

namespace Width72
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37
open BoundaryBlocks BoundaryCuts CountProfiles

theorem boundary : Hyp 43 71 where
  line := by decide
  minimal d p := by have h := Width70.bound d 43 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<42
    · exact Width70.boundary.earlier k d early p
    · have eq : k=42 := by omega
      subst k
      have floor := (Width70.exact42 d).1 p
      omega

theorem absent43 : ¬Pack 43 72 := by
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=43) (n:=71) h
  obtain ⟨I,many⟩ := SeventeenSlots.account boundary (by decide) (by decide) id
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits boundary (by decide) I
  have number : 32≤counts (s:=8) I 0+2*counts (s:=8) I 1+3*counts (s:=8) I 2+4*counts (s:=8) I 3+5*counts (s:=8) I 4+6*counts (s:=8) I 5+7*counts (s:=8) I 6+8*counts (s:=8) I 7+
      (if counts (s:=8) I 1=10 then 0 else counts (s:=8) I 7) := by
    change 43≤11+counts (s:=8) I 0+2*counts (s:=8) I 1+3*counts (s:=8) I 2+4*counts (s:=8) I 3+5*counts (s:=8) I 4+6*counts (s:=8) I 5+7*counts (s:=8) I 6+
      (if counts (s:=8) I 1=10 then 8 else 9)*counts (s:=8) I 7 at many
    by_cases eq : counts (s:=8) I 1=10 <;> simp only [eq,ite_true,ite_false] at * <;> omega
  obtain ⟨i,fit⟩ := Census43.force boundary I cubes quints slots number
  exact Geometry43.exclude boundary I i fit

theorem exact43 (d : ℕ) : Pack 43 d ↔ 73≤d := by
  constructor
  · intro p
    by_contra! fail
    exact absent43 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 43 (by decide) (by decide)
    have p : Pack 43 73 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,43≤k → Pack k d → 7*k≤4*d+12 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width70.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+13 := by omega
    by_cases low : k≤46
    · have endpoint : k=43 ∧ d=72 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent43 p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have further := Width66.bound _ s (by omega : 40≤s) child
    have last := Width68.bound _ s (by omega : 41≤s) child
    have recent := Width70.bound _ s (by omega : 42≤s) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

end
end Width72

namespace ExactThrough43
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤43) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  by_cases earlier : k≤42
  · exact ExactThrough42.optimal_width lo earlier
  · have eq : k=43 := by omega
    subst k
    exact Width72.exact43 d
end ExactThrough43

#print axioms Width72.absent43
#print axioms ExactThrough43.optimal_width
#print axioms Width72.bound

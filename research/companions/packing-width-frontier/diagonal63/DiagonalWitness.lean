import DiagonalLift
import DiagonalMirror
import DiagonalProfile
import DiagonalCut
import DiagonalSmall

namespace DiagonalWitness
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {k n s : ℕ} {c : Code (V k) k n}

private theorem lift_reject (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (Block c)) (p q : Profile s)
    (fit : Fits p (counts I)) (inner : Fits q p) (r M : ℕ)
    (excess : n+1<total p weight) (room : n+1-k+(r+1)≤total p (fun i => i.val+1))
    (eligible : ∀ i,0<q i → total p weight≤n+2+weight i)
    (bounded : ∀ i,0<q i → 2^(r+1-(i.val+1))-1≤M)
    (many : 2^r+M<total q (fun i => 2^(r+1-(i.val+1))-1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have val (i : Fin s) (b : Block c) (w : wt b.val=weight i) : DiagonalLift.price (r+1) b=2^(r+1-(i.val+1))-1 := by
    have eq := b.property.1.2.2
    have e : wt b.val-fee c b.val=i.val+1 := by unfold weight at w; omega
    unfold DiagonalLift.price
    rw [e]
  have b := DiagonalLift.count hyp J T sub r M
    (by rw [weight_sum jr]; exact excess) (by
      intro t ht
      obtain ⟨i,pos,wi⟩ := tr.covered _ ht
      rw [weight_sum jr,wi]; exact eligible _ pos)
    (by rw [deficit_sum jr]; exact room) (by
      intro t ht
      obtain ⟨i,pos,wi⟩ := tr.covered _ ht
      rw [val i t wi]; exact bounded _ pos)
  rw [tr.sum _ _ (fun i t _ w => val i t w)] at b
  omega

inductive Evidence (s : ℕ) where
  | cut
  | weighted (r : ℕ)
  | mirror (r : ℕ) (q : Profile s)
  | lift (r M : ℕ) (q : Profile s)

def Valid (k n : ℕ) (p : Profile s) : Evidence s → Prop
  | .cut => ¬DiagonalCut.Pass k n (total p weight) (total p cost)
  | .weighted r => DiagonalProfile.Bad k n p r
  | .mirror r q => Fits q p ∧ n+1-k+r≤total p (fun i => i.val+1) ∧
    2^r≤total q (fun i => 2^(r-(i.val+1))-1) ∧
    ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤n+1+weight i+weight j
  | .lift r M q => Fits q p ∧ n+1<total p weight ∧ n+1-k+(r+1)≤total p (fun i => i.val+1) ∧
    (∀ i,0<q i → total p weight≤n+2+weight i) ∧ (∀ i,0<q i → 2^(r+1-(i.val+1))-1≤M) ∧
    2^r+M<total q (fun i => 2^(r+1-(i.val+1))-1)

instance (k n : ℕ) (p : Profile s) (e : Evidence s) : Decidable (Valid k n p e) := by
  cases e <;> unfold Valid <;> infer_instance

theorem exclude (hyp : DiagonalBlocks.Geometry k n s) (minimal : ∀ d,Pack k d → n+1≤d)
    (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (Block c)) (p : Profile s) (e : Evidence s) (ok : Valid k n p e) : ¬Fits p (counts I) := by
  intro fit
  cases e with
  | cut => exact ok (DiagonalCut.sampled c hyp (by rw [finrank_fin_fun]) minimal previous I p fit)
  | weighted r => exact DiagonalProfile.exclude hyp I p fit r ok
  | mirror r q => exact DiagonalMirror.mirror hyp I r p q fit ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | lift r M q => exact lift_reject hyp I p q fit ok.1 r M ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2

#print axioms exclude
end
end DiagonalWitness

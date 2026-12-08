import SmallWindowCut
import DiagonalMiddle
import PencilProfile
import SepticHalf

namespace ThirdWitness
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
inductive Evidence (s : ℕ) where
  | base (e : SecondWitness.Evidence s)
  | early

def Valid {s : ℕ} (k n : ℕ) (p : Profile s) : Evidence s → Prop
  | .base e => SecondWitness.Valid k n p e
  | .early => total p weight≤n ∧ 2*(n+1-total p weight)+3+3*total p cost<3*k
instance {s} (k n : ℕ) (p : Profile s) (e : Evidence s) : Decidable (Valid k n p e) := by
  cases e <;> unfold Valid <;> infer_instance

theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (minimal : ∀ d,Pack k d → n+1≤d) (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (Block c)) (p : Profile s) (e : Evidence s) (ok : Valid k n p e) : ¬Fits p (counts I) := by
  intro fit
  cases e with
  | base e => exact SecondWitness.exclude hyp minimal previous I p e ok fit
  | early => exact (not_lt_of_ge (SmallWindowCut.sampled c hyp (by rw [finrank_fin_fun]) I p fit ok.1)) ok.2

#print axioms exclude
end
end ThirdWitness

import DiagonalWitness
import DiagonalMiddle
import PencilProfile
import SepticHalf

namespace SecondWitness
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
inductive Evidence (s : ℕ) where
  | base (e : DiagonalWitness.Evidence s)
  | pencil (i : Fin s)
  | septic (q z : Fin s)

def Valid {s : ℕ} (k n : ℕ) (p : Profile s) : Evidence s → Prop
  | .base e => DiagonalWitness.Valid k n p e
  | .pencil i => weight i=5 ∧ 4≤p i ∧ total p weight=n+8 ∧ 6<total p (fun _=>1) ∧ n+1-k+4≤total p (fun j=>j.val+1)
  | .septic q z => weight q=5 ∧ weight z=7 ∧ 2≤p q ∧ 9≤p z ∧ total p weight=n+9 ∧ 7<total p (fun _=>1) ∧ n+1-k+4≤total p (fun j=>j.val+1)
instance {s} (k n : ℕ) (p : Profile s) (e : Evidence s) : Decidable (Valid k n p e) := by
  cases e <;> unfold Valid <;> infer_instance

theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (minimal : ∀ d,Pack k d → n+1≤d) (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (Block c)) (p : Profile s) (e : Evidence s) (ok : Valid k n p e) : ¬Fits p (counts I) := by
  intro fit
  cases e with
  | base e => exact DiagonalWitness.exclude hyp minimal previous I p e ok fit
  | pencil i => exact PencilProfile.exclude hyp I p fit i ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | septic q z => exact SepticHalf.exclude hyp I p fit q z ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2
#print axioms exclude
end
end SecondWitness

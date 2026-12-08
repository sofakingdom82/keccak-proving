import ThirdWitness
import SepticFlagProfile
import TwoCubicProfile

namespace FourthWitness
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles

inductive Evidence (s : ℕ) where
  | base (e : ThirdWitness.Evidence s)
  | flags (small septic : Fin s) (h t : ℕ)
  | cross (cubic quintic : Fin s)

def Valid {s : ℕ} (k n : ℕ) (p : Profile s) : Evidence s → Prop
  | .base e => ThirdWitness.Valid k n p e
  | .flags q z h t => weight z=7 ∧ (weight q=3 ∨ weight q=5) ∧ (2<h → weight q=5) ∧
      h≤p q ∧ t+1≤p z ∧ 0<t ∧ 8<t+2*(h-1) ∧ total p weight=n+9 ∧
      7<total p (fun _=>1) ∧ n+1-k+4≤total p (fun j=>j.val+1)
  | .cross a b => weight a=3 ∧ weight b=5 ∧ 2≤p a ∧ 2≤p b ∧ total p weight=n+10 ∧
      8<total p (fun _=>1) ∧ n+1-k+4≤total p (fun j=>j.val+1)

instance {s} (k n : ℕ) (p : Profile s) (e : Evidence s) : Decidable (Valid k n p e) := by
  cases e <;> unfold Valid <;> infer_instance

theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (minimal : ∀ d,Pack k d → n+1≤d) (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (Block c)) (p : Profile s) (e : Evidence s) (ok : Valid k n p e) : ¬Fits p (counts I) := by
  intro fit
  cases e with
  | base e => exact ThirdWitness.exclude hyp minimal previous I p e ok fit
  | flags q z h t =>
    obtain ⟨ws,kind,cross,count,sept,pos,excess,w,many,room⟩ := ok
    exact SepticFlagProfile.exclude hyp I p fit q z rfl ws kind cross count sept pos excess w many room
  | cross a b =>
    obtain ⟨wa,wb,na,nb,w,many,room⟩ := ok
    exact TwoCubicProfile.exclude hyp I p fit a b wa wb na nb w many room

#print axioms exclude
end
end FourthWitness

import FourthWitness
import ShiftProfile
import ComplementProfile
import CubicCosets

namespace FifthWitness
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles

inductive Evidence (s : ℕ) where
  | base (e : FourthWitness.Evidence s)
  | shift (i : Fin s) (m r h : ℕ)
  | complement (a : Fin s) (m r : ℕ) (q : Profile s)
  | coset (a b : Fin s) (m r h : ℕ)

def Parameters {s : ℕ} (k n : ℕ) (p : Profile s) (m r : ℕ) : Prop :=
  total p weight=n+m+2 ∧ m<total p (fun _=>1) ∧ n+1-k+r≤total p (fun i=>i.val+1)

def Valid {s : ℕ} (k n : ℕ) (p : Profile s) : Evidence s → Prop
  | .base e => FourthWitness.Valid k n p e
  | .shift i m r h => Parameters k n p m r ∧ weight i<m ∧ m-weight i+1+(i.val+1)≤r ∧ h+1≤p i ∧ 2^i.val<h ∧ 2≤h
  | .complement a m r q => Parameters k n p m r ∧ Fits q p ∧ 0<p a ∧ weight a≤m ∧
      (∀ i,0<q i → i≠a ∧ weight i≤m ∧ m<2*weight i) ∧
      2^r-2^(r-(a.val+1))<total q (fun i=>2^(r-(i.val+1))-2^(m+1-(weight i+weight a)))
  | .coset a b m r h => Parameters k n p m r ∧ weight a=3 ∧ h≤p a ∧ 3*h≤m ∧ 3≤m ∧ weight b≤m ∧
      m<3+weight b ∧ m<2*weight b ∧ weight b≠3 ∧ b.val+1<r ∧ 2^(m-3*h+1)<p b

instance {s} (k n : ℕ) (p : Profile s) (e : Evidence s) : Decidable (Valid k n p e) := by
  cases e <;> unfold Valid <;> first | infer_instance | (unfold Parameters; infer_instance)

theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (minimal : ∀ d,Pack k d → n+1≤d) (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (Block c)) (p : Profile s) (e : Evidence s) (ok : Valid k n p e) : ¬Fits p (counts I) := by
  intro fit
  cases e with
  | base e => exact FourthWitness.exclude hyp minimal previous I p e ok fit
  | shift i m r h =>
    obtain ⟨⟨w,many,room⟩,lo,rank,count,enough,two⟩ := ok
    exact ShiftProfile.exclude hyp I p fit i lo rank count enough two w many room
  | complement a m r q =>
    obtain ⟨⟨w,many,room⟩,sub,has,lo,good,excess⟩ := ok
    exact ComplementProfile.exclude hyp I p q fit sub a has lo good w many room excess
  | coset a b m r h =>
    obtain ⟨⟨w,many,room⟩,wc,count,fitC,small,wb,apart,outside,diff,active,excess⟩ := ok
    exact CubicCosets.exclude hyp I p fit a b wc count fitC small wb apart outside diff active excess w many room

#print axioms exclude
end
end FifthWitness

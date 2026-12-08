import SmallEndpoint50
import Width50Plane5Part0
import Width50Plane5Part1
import Width50Plane5Part2
import Width50Plane5Part3
import Width50Plane5Part4
import Width50Plane5Part5
import Width50Plane5Part6
import Width50Plane5Part7
import Width50Plane6Part0
import Width50Plane6Part1
import Width50Plane6Part2
import Width50Plane6Part3
import Width50Plane6Part4
import Width50Plane6Part5
import Width50Plane6Part6
import Width50Plane6Part7

namespace PlaneCensus50
open SmallEndpoint50 PlaneWords50

private theorem stitch {m n : ℕ} (pos : 0<n) (size : 2^(m+1)=8*n)
    (parts : ∀ s : Fin 8,∀ i : Fin n,check m (n*s.val+i.val)=true) : Complete m := by
  intro a
  have bound : a.val<8*n := size ▸ a.isLt
  let s : Fin 8 := ⟨a.val/n,(Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  let i : Fin n := ⟨a.val%n,Nat.mod_lt _ pos⟩
  have step := parts s i
  change check m (n*(a.val/n)+a.val%n)=true at step
  rwa [Nat.div_add_mod] at step

theorem complete5 : Complete 5 := by
  apply stitch (n:=8) (by decide) (by decide)
  intro s; fin_cases s
  · exact check5_0
  · exact check5_1
  · exact check5_2
  · exact check5_3
  · exact check5_4
  · exact check5_5
  · exact check5_6
  · exact check5_7

theorem complete6 : Complete 6 := by
  apply stitch (n:=16) (by decide) (by decide)
  intro s; fin_cases s
  · exact check6_0
  · exact check6_1
  · exact check6_2
  · exact check6_3
  · exact check6_4
  · exact check6_5
  · exact check6_6
  · exact check6_7

theorem complete (m : Nat) (h : m=5 ∨ m=6) : Complete m := by
  rcases h with rfl|rfl
  · exact complete5
  · exact complete6

open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- All small block profiles for 50 channels at width 86 are impossible. -/
theorem large_residue (pack : OriginalTrack.Packing32.PolyRMFE 50 86) :
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ (∃ q : P,q∣z.p ∧ q.natDegree=2) ∧ NonicResidual.Residue 15 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=31 ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 16 z.p) :=
  SmallEndpoint50.remaining complete pack

#print axioms large_residue
end PlaneCensus50

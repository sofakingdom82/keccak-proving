import Grid63Part0
import Grid63Part1
import Grid63Part2
import Grid63Part3
import Grid63Part4
import Grid63Part5
import Frontier62

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders

theorem previous {j d : ℕ} (lo : j<63) (p : Pack j d) : 2*j≤d+15 := by
  by_cases old : j<62
  · exact Grid62.previous old p
  have eq : j=62 := by omega
  subst j
  have h := Grid62.lower62 _ p; omega

theorem absent : ¬Pack 63 110 := by
  intro pack
  have minimal (d' : ℕ) (p : Pack 63 d') : 110≤d' := by
    have h := OriginalWidth51.uniform 63 d' (by decide) p; omega
  have geom : DiagonalBlocks.Geometry 63 109 5 := by
    apply DiagonalBlocks.geometry (off:=16) (lower:=57) (by decide) (by decide) (by decide) (by decide) (by decide) minimal
    · intro j d e p; have h := previous e p; omega
    · intro j d e p; have h := Frontier61.before57 e p; omega
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment geom id
  let x : Profile 5 := counts A.pool
  have no (w : Certificate) : ¬Fits w.p x :=
    DiagonalWitness.exclude geom minimal (fun _ _ => previous) A.pool w.p w.e w.ok
  obtain ⟨ca,cb,ab⟩ := DiagonalSlots.limits geom A.pool
  change x 0≤5 at ca
  change x 1≤10 at cb
  change x 0+x 1≤11 at ab
  have seats := DiagonalCharges.readers geom id A
  have small := DiagonalSmall.small_total geom A id
  change 63≤total x _+11 at seats
  change 63≤total x _+6 at small
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at seats small
  change 63≤(x 0*1 + (x 1*2 + (x 2*3 + (x 3*4 + (x 4*5)))))+11 at seats
  change 63≤(x 0*1 + (x 1*3 + (x 2*3 + (x 3*5 + (x 4*6)))))+6 at small
  have ub2 : x 2<17 := by
    by_contra! high
    apply no r67
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  have ub4 : x 4<2 := by
    by_contra! high
    apply no r1
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  let c' : Fin 17 := ⟨x 2,ub2⟩
  let z : Fin 2 := ⟨x 4,ub4⟩
  have find : ∀ a : Fin 6,a.val+b.val≤11 → ∃ w : Certificate,Fits w.p (minimum a.val b.val c'.val z.val) := by
    intro a; fin_cases a
    · exact case0 b c' z
    · exact case1 b c' z
    · exact case2 b c' z
    · exact case3 b c' z
    · exact case4 b c' z
    · exact case5 b c' z
  obtain ⟨w,fit⟩ := find a ab
  apply no w
  intro t
  apply (fit t).trans
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change max _ _≤x 3
    apply max_le <;> dsimp [a,b,c',z] <;> omega
  · exact le_rfl

theorem lower63 (d : ℕ) (p : Pack 63 d) : 111≤d := by
  by_contra! low
  exact absent (IndependentFrontier.widen p (by omega))

#print axioms lower63
end
end Grid63

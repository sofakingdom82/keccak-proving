import Grid59Part0
import Grid59Part1
import Grid59Part2
import Grid59Part3
import Grid59Part4
import Grid59Part5
import Frontier58

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders

theorem previous {j d : ℕ} (lo : j<59) (p : Pack j d) : 2*j≤d+14 := by
  by_cases old : j<58
  · exact Grid58.previous old p
  have eq : j=58 := by omega
  subst j; have h := Grid58.lower58 _ p; omega

theorem absent : ¬Pack 59 103 := by
  intro pack
  have minimal (d' : ℕ) (p : Pack 59 d') : 103≤d' := by
    have h := OriginalWidth51.uniform 59 d' (by decide) p; omega
  have geom : DiagonalBlocks.Geometry 59 102 6 := by
    apply DiagonalBlocks.geometry (off:=15) (lower:=52) (by decide) (by decide) (by decide) (by decide) (by decide) minimal
    · intro j d e p; have h := previous e p; omega
    · intro j d e p; have h := Boundary52.boundary.earlier _ _ e p; omega
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment geom id
  let x : Profile 6 := counts A.pool
  have no (w : Certificate) : ¬Fits w.p x :=
    FourthWitness.exclude geom minimal (fun j d l p => by have h := previous l p; omega) A.pool w.p w.e w.ok
  obtain ⟨ca,cb,ab⟩ := DiagonalSlots.limits geom A.pool
  change x 0≤5 at ca
  change x 1≤10 at cb
  change x 0+x 1≤11 at ab
  have seats := DiagonalCharges.readers geom id A
  have small := DiagonalSmall.small_total geom A id
  have middle := DiagonalMiddle.bound geom A id
  change 59≤total x _+9 at middle
  change 59≤total x _+11 at seats
  change 59≤total x _+6 at small
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at seats small middle
  change 59≤(x 0*1 + (x 1*2 + (x 2*3 + (x 3*4 + (x 4*5 + (x 5*6))))))+11 at seats
  change 59≤(x 0*1 + (x 1*3 + (x 2*3 + (x 3*5 + (x 4*6 + (x 5*7))))))+6 at small
  change 59≤(x 0*1 + (x 1*3 + (x 2*3 + (x 3*4 + (x 4*6 + (x 5*7))))))+9 at middle
  have ub2 : x 2<16 := by
    by_contra! high
    apply no r115
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  have ub4 : x 4<8 := by
    by_contra! high
    apply no r73
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  have ub5 : x 5<6 := by
    by_contra! high
    apply no r27
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  let c' : Fin 16 := ⟨x 2,ub2⟩
  let z : Fin 8 := ⟨x 4,ub4⟩
  let u : Fin 6 := ⟨x 5,ub5⟩
  have find : ∀ a : Fin 6,a.val+b.val≤11 → ∃ w : Certificate,Fits w.p (minimum a.val b.val c'.val z.val u.val) := by
    intro a; fin_cases a
    · exact case0 b c' z u
    · exact case1 b c' z u
    · exact case2 b c' z u
    · exact case3 b c' z u
    · exact case4 b c' z u
    · exact case5 b c' z u
  obtain ⟨w,fit⟩ := find a ab
  apply no w
  intro t
  apply (fit t).trans
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change max _ _≤x 3
    apply max_le
    · apply max_le <;> (dsimp [a,b,c',z,u]; omega)
    · dsimp [a,b,c',z,u]; omega
  · exact le_rfl
  · exact le_rfl

theorem lower59 (d : ℕ) (p : Pack 59 d) : 104≤d := by
  by_contra! low
  exact absent (IndependentFrontier.widen p (by omega))

#print axioms lower59
end
end Grid59

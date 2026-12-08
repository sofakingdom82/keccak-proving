import Grid57Part0
import Grid57Part1
import Grid57Part2
import Grid57Part3
import Grid57Part4
import Grid57Part5

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders

theorem previous {j d : ℕ} (lo : j<57) (p : Pack j d) : 2*j≤d+14 := Frontier61.before57 lo p

theorem absent : ¬Pack 57 99 := by
  intro pack
  have minimal (d' : ℕ) (p : Pack 57 d') : 99≤d' := by
    have h := OriginalWidth51.uniform 57 d' (by decide) p; omega
  have geom : DiagonalBlocks.Geometry 57 98 4 := by
    apply DiagonalBlocks.geometry (off:=15) (lower:=52) (by decide) (by decide) (by decide) (by decide) (by decide) minimal
    · intro j d e p; have h := previous e p; omega
    · intro j d e p; have h := Boundary52.boundary.earlier _ _ e p; omega
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment geom id
  let x : Profile 4 := counts A.pool
  have no (w : Certificate) : ¬Fits w.p x :=
    SecondWitness.exclude geom minimal (fun j d l p => by have h := previous l p; omega) A.pool w.p w.e w.ok
  obtain ⟨ca,cb,ab⟩ := DiagonalSlots.limits geom A.pool
  change x 0≤5 at ca
  change x 1≤10 at cb
  change x 0+x 1≤11 at ab
  have seats := DiagonalCharges.readers geom id A
  have small := DiagonalSmall.small_total geom A id
  have middle := DiagonalMiddle.bound geom A id
  change 57≤total x _+9 at middle
  change 57≤total x _+11 at seats
  change 57≤total x _+6 at small
  simp only [total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at seats small middle
  change 57≤(x 0*1 + (x 1*2 + (x 2*3 + (x 3*4))))+11 at seats
  change 57≤(x 0*1 + (x 1*3 + (x 2*3 + (x 3*5))))+6 at small
  change 57≤(x 0*1 + (x 1*3 + (x 2*3 + (x 3*4))))+9 at middle
  have ub2 : x 2<16 := by
    by_contra! high
    apply no r105
    intro i
    fin_cases i <;> first | exact high | exact Nat.zero_le _
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  let c' : Fin 16 := ⟨x 2,ub2⟩
  let z : Fin 1 := 0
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
    apply max_le <;> first | apply max_le | skip
    all_goals dsimp [a,b,c',z] <;> omega

theorem lower57 (d : ℕ) (p : Pack 57 d) : 100≤d := by
  by_contra! low
  exact absent (IndependentFrontier.widen p (by omega))

#print axioms lower57
end
end Grid57

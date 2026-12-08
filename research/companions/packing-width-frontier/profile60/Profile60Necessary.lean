import Frontier59
import Profile60Boxes33
import Profile60Rows0
import Profile60Rows2

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders

theorem previous {j d : ℕ} (l : j<60) (h : Pack j d) : 2*j≤d+14 := by
  by_cases p : j<59
  · exact Grid59.previous p h
  have eq : j=59 := by omega
  subst j; have z := Grid59.lower59 _ h; omega

theorem minimal {d : ℕ} (h : Pack 60 d) : 105≤d := by
  by_contra! l
  exact EdgeCover.absent60 (IndependentFrontier.widen h (by omega))

theorem geometry : DiagonalBlocks.Geometry 60 104 7 := by
  apply DiagonalBlocks.geometry (off:=15) (lower:=52) (by decide) (by decide) (by decide) (by decide) (by decide) (fun _=>minimal)
  · intro j d l p; have z := previous l p; omega
  · intro j d l p; have z := Boundary52.boundary.earlier _ _ l p; omega

/-- At width 105, every 60-channel assignment must have one of the five
remaining profiles of nontrivial tight projective divisors. -/
theorem necessary {c : Full 60 104} (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c) :
    ∃ i, (counts A.pool : Row)=endpoint i := by
  let x : Row := counts A.pool
  have safe (w : Certificate) : ¬Fits w.p x :=
    FifthWitness.exclude geometry (fun _=>minimal) (fun j d l p=>by have z := previous l p; omega) A.pool w.p w.e w.ok
  obtain ⟨ca,cb,ab⟩ := DiagonalSlots.limits geometry A.pool
  change x 0≤5 at ca
  change x 1≤10 at cb
  change x 0+x 1≤11 at ab
  have seats := DiagonalCharges.readers geometry id A
  have smallCap := DiagonalSmall.small_total geometry A id
  have middleCap := DiagonalMiddle.bound geometry A id
  have sEq : (DiagonalSmall.low_price : Row)=small := by funext i; fin_cases i <;> rfl
  have mEq : (DiagonalMiddle.price : Row)=middle := by funext i; fin_cases i <;> rfl
  rw [sEq] at smallCap
  rw [mEq] at middleCap
  have bound2 : x 2≤16 := by
    by_contra! high
    apply safe r360
    intro t
    fin_cases t <;> first | exact (show 17≤x 2 by omega) | exact Nat.zero_le _
  have bound3 : x 3≤12 := by
    by_contra! high
    apply safe r94
    intro t
    fin_cases t <;> first | exact (show 13≤x 3 by omega) | exact Nat.zero_le _
  have bound4 : x 4≤7 := by
    by_contra! high
    apply safe r24
    intro t
    fin_cases t <;> first | exact (show 8≤x 4 by omega) | exact Nat.zero_le _
  have bound5 : x 5≤5 := by
    by_contra! high
    apply safe r5
    intro t
    fin_cases t <;> first | exact (show 6≤x 5 by omega) | exact Nat.zero_le _
  have bound6 : x 6≤4 := by
    by_contra! high
    apply safe r0
    intro t
    fin_cases t <;> first | exact (show 5≤x 6 by omega) | exact Nat.zero_le _
  have high : Fits x upper := by
    intro i; fin_cases i
    · exact ca
    · exact cb
    · exact bound2
    · exact bound3
    · exact bound4
    · exact bound5
    · exact bound6
  exact node2990.sound x ab seats smallCap middleCap safe lower upper valid2990 (fun i=>by fin_cases i <;> exact Nat.zero_le _) high

#print axioms necessary

end
end Profile60

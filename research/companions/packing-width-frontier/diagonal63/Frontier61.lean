import DiagonalCharges
import DiagonalProfile

namespace Frontier61
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
abbrev Row := Profile 3

private theorem absent {k n : ℕ} (edge : DiagonalBlocks.Geometry k n 3) {N : ℕ} (w : Fin N→Row×ℕ)
    (valid : ∀ i,DiagonalProfile.Bad k n (w i).1 (w i).2)
    (cover : ∀ a : Fin 6,∀ b : Fin 11,a.val+b.val≤11 → ∃ i,
      Fits (w i).1 (![a.val,b.val,(k-11-a.val-2*b.val+2)/3] : Row)) : ¬Pack k (n+1) := by
  intro pack
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment edge id
  let x : Row := counts A.pool
  have ⟨cx,qx,sx⟩ := DiagonalSlots.limits edge A.pool
  change x 0≤5 at cx
  change x 1≤10 at qx
  change x 0+x 1≤11 at sx
  have bound := DiagonalCharges.readers edge id A
  change k≤total x (fun i : Fin 3 => i.val+1)+11 at bound
  rw [total,Fin.sum_univ_three] at bound
  change k≤x 0*1+x 1*2+x 2*3+11 at bound
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  obtain ⟨i,hi⟩ := cover a b sx
  apply DiagonalProfile.exclude edge A.pool (w i).1 _ (w i).2 (valid i)
  apply fun t => (hi t).trans ?_
  change (![a.val,b.val,(k-11-a.val-2*b.val+2)/3] : Row) t≤x t
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · change (k-11-x 0-2*x 1+2)/3≤x 2
    omega

private def rows : Fin 20→Row×ℕ := ![(![0,2,15],4),
  (![0,5,13],4),
  (![0,8,11],4),
  (![1,0,16],4),
  (![1,3,14],4),
  (![1,6,12],4),
  (![2,1,15],4),
  (![2,4,13],4),
  (![0,10,10],4),
  (![2,7,11],4),
  (![3,2,14],4),
  (![3,5,12],4),
  (![0,0,17],6),
  (![0,1,16],5),
  (![0,4,14],5),
  (![0,7,12],4),
  (![1,9,10],4),
  (![4,0,15],4),
  (![4,3,13],4),
  (![4,6,11],4)]

theorem before57 {j d : ℕ} (low : j<57) (pack : Pack j d) : 2*j≤d+14 := by
  by_cases old : j<52
  · have h := Boundary52.boundary.earlier _ _ old pack; omega
  by_cases endpt : j=56
  · subst j; have h := Frontier56.lower56 _ pack; omega
  have h := OriginalWidth51.uniform j d (by omega) pack; omega

theorem before61 {j d : ℕ} (low : j<61) (pack : Pack j d) : 2*j≤d+15 := by
  by_cases old : j<57
  · have h := before57 old pack; omega
  by_cases endpt : j=60
  · subst j
    by_contra! low
    exact EdgeCover.absent60 (IndependentFrontier.widen pack (by omega))
  have h := OriginalWidth51.uniform j d (by omega) pack; omega

theorem window : DiagonalBlocks.Geometry 61 105 3 := by
  apply DiagonalBlocks.geometry (off:=16) (lower:=57) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro d p; have h := OriginalWidth51.uniform 61 d (by decide) p; omega
  · intro j d l p; have h := before61 l p; omega
  · intro j d l p; have h := before57 l p; omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem absent61 : ¬Pack 61 106 := by
  apply absent window rows
  · decide +kernel
  · decide +kernel

theorem lower61 (d : ℕ) (p : Pack 61 d) : 107≤d := by
  by_contra! low
  exact absent61 (IndependentFrontier.widen p (by omega))

#print axioms lower61
end
end Frontier61

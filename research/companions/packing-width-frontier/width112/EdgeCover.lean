import EdgeCharges
import EdgeProfile

namespace EdgeCover
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
abbrev Row := Profile 3

private theorem absent {k n : ℕ} (edge : EdgeBlocks.Edge k n) {N : ℕ} (w : Fin N→Row×ℕ)
    (valid : ∀ i,EdgeProfile.Bad k n (w i).1 (w i).2)
    (cover : ∀ a : Fin 6,∀ b : Fin 11,a.val+b.val≤11 → ∃ i,
      Fits (w i).1 (![a.val,b.val,(k-11-a.val-2*b.val+2)/3] : Row)) : ¬Pack k (n+1) := by
  intro pack
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := EdgeCharges.exists_assignment edge id
  let x : Row := counts A.pool
  have ⟨cx,qx,sx⟩ := EdgeSlots.limits edge A.pool
  change x 0≤5 at cx
  change x 1≤10 at qx
  change x 0+x 1≤11 at sx
  have bound := EdgeCharges.readers edge id A
  change k≤total x (fun i : Fin 3 => i.val+1)+11 at bound
  rw [total,Fin.sum_univ_three] at bound
  change k≤x 0*1+x 1*2+x 2*3+11 at bound
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  obtain ⟨i,hi⟩ := cover a b sx
  apply EdgeProfile.exclude edge A.pool (w i).1 _ (w i).2 (valid i)
  apply fun t => (hi t).trans ?_
  change (![a.val,b.val,(k-11-a.val-2*b.val+2)/3] : Row) t≤x t
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · change (k-11-x 0-2*x 1+2)/3≤x 2
    omega

private def rows60 : Fin 18→Row×ℕ := ![(![0,0,16],4),
  (![0,2,15],5),
  (![0,3,14],4),
  (![0,5,13],4),
  (![0,6,12],4),
  (![0,8,11],4),
  (![0,9,10],4),
  (![1,1,15],4),
  (![1,4,13],4),
  (![1,7,11],4),
  (![2,2,14],4),
  (![2,5,12],4),
  (![2,8,10],4),
  (![3,0,15],4),
  (![3,3,13],4),
  (![3,6,11],4),
  (![4,1,14],4),
  (![4,4,12],4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem absent60 : ¬Pack 60 104 := by
  apply absent (n:=103) ⟨by decide,by decide,by decide⟩ rows60
  · decide +kernel
  · decide +kernel

private def rows64 : Fin 14→Row×ℕ := ![(![0,0,17],4),
  (![0,3,15],4),
  (![0,5,14],4),
  (![0,6,13],4),
  (![0,8,12],4),
  (![0,9,11],4),
  (![1,1,16],4),
  (![1,4,14],4),
  (![1,7,12],4),
  (![2,2,15],4),
  (![2,5,13],4),
  (![3,0,16],4),
  (![3,3,14],4),
  (![3,6,12],4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem absent64 : ¬Pack 64 111 := by
  apply absent (n:=110) ⟨by decide,by decide,by decide⟩ rows64
  · decide +kernel
  · decide +kernel

#print axioms absent60
#print axioms absent64
end
end EdgeCover

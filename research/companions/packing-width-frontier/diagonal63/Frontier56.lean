import EdgeSeptic56
import EdgeCharges
import EdgeProfile

namespace Frontier56
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
abbrev Row := Profile 3

private theorem absent (edge : EdgeBlocks.Edge 56 96) {N : ℕ} (w : Fin N→Row×ℕ)
    (valid : ∀ i,EdgeProfile.Bad 56 96 (w i).1 (w i).2 ∨ EdgeSeptic56.Bad (w i).1)
    (cover : ∀ a : Fin 6,∀ b : Fin 11,a.val+b.val≤11 → ∃ i,
      Fits (w i).1 (![a.val,b.val,(56-11-a.val-2*b.val+2)/3] : Row)) : ¬Pack 56 97 := by
  intro pack
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := EdgeCharges.exists_assignment edge id
  let x : Row := counts A.pool
  have ⟨cx,qx,sx⟩ := EdgeSlots.limits edge A.pool
  change x 0≤5 at cx
  change x 1≤10 at qx
  change x 0+x 1≤11 at sx
  have bound := EdgeCharges.readers edge id A
  change 56≤total x (fun i : Fin 3 => i.val+1)+11 at bound
  rw [total,Fin.sum_univ_three] at bound
  change 56≤x 0*1+x 1*2+x 2*3+11 at bound
  let a : Fin 6 := ⟨x 0,by omega⟩
  let b : Fin 11 := ⟨x 1,by omega⟩
  obtain ⟨i,hi⟩ := cover a b sx
  suffices h : Fits (w i).1 x by
    rcases valid i with bad|bad
    · exact EdgeProfile.exclude edge A.pool (w i).1 h _ bad
    · exact EdgeSeptic56.exclude edge A.pool (w i).1 h bad
  apply fun t => (hi t).trans ?_
  change (![a.val,b.val,(56-11-a.val-2*b.val+2)/3] : Row) t≤x t
  fin_cases t
  · exact le_rfl
  · exact le_rfl
  · change (56-11-x 0-2*x 1+2)/3≤x 2
    omega

private def rows : Fin 22→Row×ℕ := ![(![0,0,15],0),
  (![0,3,13],4),
  (![0,6,11],4),
  (![0,9,9],4),
  (![1,1,14],4),
  (![1,4,12],4),
  (![1,7,10],4),
  (![2,2,13],4),
  (![2,5,11],4),
  (![3,0,14],4),
  (![3,3,12],4),
  (![3,6,10],4),
  (![2,8,9],4),
  (![4,1,13],4),
  (![4,4,11],4),
  (![0,2,14],5),
  (![0,5,12],5),
  (![0,8,10],4),
  (![1,10,8],4),
  (![4,7,9],4),
  (![5,2,12],4),
  (![5,5,10],4)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem absent56 : ¬Pack 56 97 := by
  apply absent ⟨by decide,by decide,by decide⟩ rows
  · decide +kernel
  · decide +kernel

theorem lower56 (d : ℕ) (p : Pack 56 d) : 98≤d := by
  by_contra! low
  exact absent56 (IndependentFrontier.widen p (by omega))

#print axioms lower56
end
end Frontier56

import Endpoint49
import OccupiedSites49

namespace SmallPlaneProfiles49
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles AssignedReaders49 NonicFactors
open ProfileReduction49 (smallRow)

def Complete (m : ℕ) := ∀ a : Fin (2^(m+1)),PlaneWords49.check m a=true

def param (i : Fin 6) := total (smallRow i) weight-85

private theorem sizes : ∀ i : Fin 6,
    (param i=5 ∨ param i=6) ∧ total (smallRow i) weight=83+param i+2 ∧
    total (smallRow i) (fun t => t.val+1)=38 ∧ param i<total (smallRow i) (fun _ => 1) ∧
    ∀ j : Fin 14,0<smallRow i j → weight j≤21 := by decide +kernel

private theorem choices : ∀ i : Fin 6, let m := param i; let x:=smallRow i
    (m=5 ∧ ((x 0=0 ∧ x 1=5) ∨ (x 0=1 ∧ x 1=4))) ∨
    (m=6 ∧ ((x 0=0 ∧ x 1=7) ∨ (x 0=2 ∧ x 1=4) ∨ (x 0=3 ∧ x 1=3))) := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem exclude (five : Complete 5) (six : Complete 6) {c : Full 49 83}
    (id : c.bits=LinearMap.id) (a : Assignment c) (i : Fin 6) (row : counts a.pool=smallRow i) : False := by
  classical
  let hyp := Boundary49.boundary
  obtain ⟨mdeg,weightEq,room,size,upper⟩ := sizes i
  have low (b : BoundaryBlocks.Block c) (hb : b∈a.pool) : wt b.val≤21 := by
    obtain one|⟨j,w⟩ := weights hyp b
    · omega
    · have count := positive_count a hb j w
      rw [row] at count
      rw [w]; exact upper j count
  have unique := MarkedPlane49.unique_mark hyp id a low (row.symm ▸ room)
  obtain ⟨J,sub,real⟩ := realize a.pool (smallRow i) (fun j => (congrFun row.symm j).le)
  obtain ⟨v,inj,kernel⟩ := ManyBlockPlane.parameters hyp (by decide) J
    ((weight_sum real).trans weightEq) (by rw [deficit_sum real,room]) (by rwa [CountProfiles.card real])
  obtain ⟨x,y,z,bx,by',bz,xy,yz,listed⟩ := BinaryPlaneBasis.canonical v inj
  have pattern := OccupiedSites49.admits_blocks hyp mdeg J v inj listed (fun b hb => unique b (sub hb)) kernel
  have cubes : (classSet c J 3).card=smallRow i 0 := real.numbers (0 : Fin 14)
  have quints : (classSet c J 5).card=smallRow i 1 := real.numbers (1 : Fin 14)
  rw [cubes,quints] at pattern
  have yes : PlaneWords49.viable (param i) x y z=true := by
    rcases choices i with ⟨m,h⟩|⟨m,h⟩
    · rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp only [m,a,b] at pattern <;> simp [PlaneWords49.viable,m,pattern]
    · rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp only [m,a,b] at pattern <;> simp [PlaneWords49.viable,m,pattern]
  have all : Complete (param i) := mdeg.elim (fun h => h.symm ▸ five) (fun h => h.symm ▸ six)
  have no := PlaneWords49.checked (all ⟨x,bx⟩) by' bz xy yz
  rw [yes] at no
  contradiction

theorem reduction (five : Complete 5) (six : Complete 6) (packing : OriginalTrack.Packing32.PolyRMFE 49 84) :
    (∃ z : Divisor,Clear z ∧ wt z=27 ∧ FivePlaceShape.Shape z.p 2 ∧ NonicResidual.Residue 14 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ FivePlaceShape.Shape z.p 4 ∧ NonicResidual.Residue 15 z.p) := by
  rcases Endpoint49.eight packing with ⟨c,a,id,i,row⟩|either
  · exact (exclude five six id a i row).elim
  · exact either

#print axioms reduction
end
end SmallPlaneProfiles49

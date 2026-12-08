import SepticBlock50
import Endpoint50
import SeventhDegreeIncidence
import SaturatedSeptic50

namespace SmallEndpoint50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders50 NonicFactors
open NineQuintics RelativeCuts DivisorAmbient ProjectiveRelationDrop
open ProfileReduction50 (retained)
open SmallPlane50 (param)

def Complete (m : Nat) := ∀ a : Fin (2^(m+1)),PlaneWords50.check m a=true

theorem exclude (checked : ∀ m,m=5 ∨ m=6 → Complete m) {c : Full 50 85}
    (id : c.bits=LinearMap.id) (a : Assignment c) (i : Fin 17) (m : Nat) (hm : param i=m)
    (small : SmallPlane50.Small i) (row : counts a.pool=retained i) : False := by
  classical
  let hyp := Boundary50.boundary
  obtain ⟨mdeg,weightEq,many,upper⟩ := SmallPlane50.sizes i small
  rw [hm] at mdeg weightEq many
  have room : total (retained i) (fun j => j.val+1)=39 := small
  have low (b : BoundaryBlocks.Block c) (hb : b∈a.pool) : wt b.val≤21 := by
    rcases weights hyp b with one|⟨j,w⟩
    · omega
    · have count := positive_count a hb j w
      rw [row] at count
      rw [w]; exact upper j count
  obtain ⟨unique,pick,pi,hp⟩ := MarkedPlane50.matching hyp id a low (row.symm ▸ room)
  obtain ⟨J,sub,real⟩ := realize a.pool (retained i) (fun j => (congrFun row.symm j).le)
  have total := (weight_sum real).trans weightEq
  obtain ⟨G,v,live,inj,kernel,checks,_⟩ := LocalPlaneModel50.parameters hyp (by decide) J total
    (by rw [deficit_sum real,room]) (by rwa [CountProfiles.card real])
  by_cases sevenDeg : m=7
  · have sevenRow : ∀ r : Fin 17,SmallPlane50.Small r → param r=7 → retained r 0=3 ∧ retained r 1=4 := by decide +kernel
    obtain ⟨nc,nq⟩ := sevenRow i small (hm.trans sevenDeg)
    clear hm
    subst m
    have price := SeventhDegreeIncidence.bound hyp J v inj kernel
    have cb : (classSet c J 3).card=3 := (real.numbers (0:Fin 15)).trans nc
    have qb : (classSet c J 5).card=4 := (real.numbers (1:Fin 15)).trans nq
    omega
  obtain ⟨x,y,z,bx,by',bz,xy,yz,listed⟩ := BinaryPlaneBasis.canonical v inj
  have whole : Realizes J (counts a.pool : Profile 15) := row.symm ▸ real
  have fits := PlaneOccupancy50.necessary mdeg hyp a J sub whole v inj listed unique pick pi hp kernel
  have no := PlaneWords50.checked (checked m (by omega) ⟨x,bx⟩) by' bz xy yz
  rw [row,←hm] at fits
  change PlaneWords50.test m x y z=false at no
  rw [←hm] at no
  rcases SmallPlane50.shapes small fits no with ⟨ri,deg,plane⟩|⟨deg,cub,plane⟩
  · have em : m=5 := hm.symm.trans deg
    clear hm
    subst m
    subst i
    -- Eliminate the parameter's definitional degree before using the septic check.
    change FourQuinticCubic.Space→ₗ[F] D 5 at v
    obtain ⟨j,w⟩ := SaturatedSeptic50.exists_mark a row pick pi hp
    let b := pick (.inr (.inr j))
    have used := hp (.inr (.inr j))
    have seven : wt b.val=7 := w
    have common : classSet c J 7=classSet c a.pool 7 := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset_filter _ sub) (whole.numbers (2 : Fin 15)).ge
    have used7 : b∈classSet c a.pool 7 := Finset.mem_filter.mpr ⟨used.1,seven⟩
    rw [←common] at used7
    let l : ↥J := ⟨b,(Finset.mem_filter.mp used7).1⟩
    have four := SaturatedSeptic50.four hyp id a low (row.symm ▸ room) b used.1 seven ⟨_,used.2⟩
    have q2 := QuinticSlots50.septic seven j used.2 (unique b used.1)
    have sep : Pairwise fun l r : ↥J => Apart l.val.val r.val.val := fun l r ne =>
      separate c hyp (by rw [finrank_fin_fun]) (by decide) l.val.property r.val.property
        (fun eq => ne (Subtype.ext (Subtype.ext eq)))
    have size := (Finset.sum_coe_sort J (fun l : BoundaryBlocks.Block c => wt l.val)).trans total
    have primitive := PrimitiveRelation.uses_full_block (fun i : ↥J => i.val.val) sep
      (fun i => i.val.property.1.1) (fun i => (i.val.property.1.2.1).trans (by decide : 85≤90))
      size G live l (H j) used.2 (by rw [wH]; decide) (by change wt (H j)<wt b.val; rw [wH,seven]; decide)
    exact SepticBlock50.exclude id a J l j seven used.2 q2 four.ge v (QuadraticPlane50.covers plane v inj listed)
      G (checks l) primitive
  · exact sevenDeg (hm.symm.trans deg)

/-- A packing would have to contain one of two large clean residues. -/
theorem remaining (checked : ∀ m,m=5 ∨ m=6 → Complete m) (pack : OriginalTrack.Packing32.PolyRMFE 50 86) :
    (∃ z : Divisor,Clear z ∧ wt z=29 ∧ (∃ q : P,q∣z.p ∧ q.natDegree=2) ∧ NonicResidual.Residue 15 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=31 ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 16 z.p) := by
  rcases Endpoint50.remaining pack with ⟨c,a,i,id,small,row⟩|large
  · exact (exclude checked id a i (param i) rfl small row).elim
  · exact large

#print axioms remaining
end
end SmallEndpoint50

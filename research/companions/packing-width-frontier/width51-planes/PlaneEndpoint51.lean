import PossiblePlanes51
import ResourceSites51

namespace PlaneEndpoint51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors
open NineQuintics RelativeCuts DivisorAmbient ProjectiveRelationDrop ProjectiveRelations
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open PlaneWords49 (points)
open PossiblePlanes51 (param)
open ProfileReduction51 (retained)

structure Model (i : Fin 36) (m x y z : Nat) where
  c : Full 51 87
  id : c.bits=LinearMap.id
  a : Assignment c
  row : counts a.pool=retained i
  J : Finset (BoundaryBlocks.Block c)
  sub : J⊆a.pool
  allBlocks : Realizes J (counts a.pool : Profile 16)
  low : ∀ b∈a.pool,wt b.val≤21
  tight : total (counts a.pool) (fun j : Fin 16 => j.val+1)=40
  weightEq : (∑ b∈J,wt b.val)=87+m+2
  unique : ∀ b∈a.pool,∀ s t : Slot,factor (place s) b.val → factor (place t) b.val → s=t
  pick : Slot→BoundaryBlocks.Block c
  pi : Function.Injective pick
  hp : ∀ s,pick s∈a.pool ∧ factor (place s) (pick s).val
  v : Space→ₗ[F] D m
  inj : Function.Injective v
  listed : ∀ t : Space,t≠0 ↔ word (v t)∈points x y z
  G : Relations (fun j : ↥J => j.val.val) (87+m)
  live : G≠0
  checks : ∀ j t u,(G.val j).val (PolynomialRelations.multiply 87 (v t) (c.enc u))=0
  injectAt : ∀ j : ↥J,m<wt j.val.val → Function.Injective
    (fun t => (PolynomialRelations.parameterize (fun b : ↥J => b.val.val)
      (fun b => b.val.property.1.2.1) G (v t)).val j)

theorem no_septic {i : Fin 36} {m x y z : Nat} (p : Model i m x y z) (on : LocalPlane51.Across p.v) :
    ∀ j : Fin 6,wt (p.pick (.inr (.inr j))).val≠7 := by
  intro j w
  exact LocalPlane51.no_septic p.id p.a p.J p.sub p.allBlocks p.weightEq p.low p.tight p.unique
    p.v p.G p.live p.checks on _ (p.hp _).1 w j (p.hp _).2

def Candidate := ∃ (i : Fin 36) (m x y z : Nat),m=param i ∧ (m=5 ∨ m=6) ∧
  x<2^(m+1) ∧ y<2^(m+1) ∧ z<2^(m+1) ∧ PossiblePlanes51.Found i x y z ∧
  AvailableSites51.Fits m x y z (retained i 0) (retained i 1) (total (retained i) PlaneOccupancy51.large) ∧
  Nonempty (Model i m x y z)

theorem small {c : Full 51 87} (id : c.bits=LinearMap.id) (a : Assignment c)
    (i : Fin 36) (m : Nat) (hm : param i=m) (sm : PossiblePlanes51.Small i) (row : counts a.pool=retained i) :
    Candidate := by
  classical
  let hyp := Boundary51.boundary
  obtain ⟨mdeg,weightEq,many,upper⟩ := PossiblePlanes51.sizes i sm
  rw [hm] at mdeg weightEq many
  have room : total (retained i) (fun j => j.val+1)=40 := sm
  have low (b : BoundaryBlocks.Block c) (hb : b∈a.pool) : wt b.val≤21 := by
    rcases weights hyp b with one|⟨j,w⟩
    · omega
    · have count := positive_count a hb j w
      rw [row] at count
      rw [w]; exact upper j count
  have tight : total (counts a.pool) (fun j : Fin 16 => j.val+1)=40 := row.symm ▸ room
  obtain ⟨unique,pick,pi,hp⟩ := MarkedPlane51.matching hyp id a low tight
  obtain ⟨J,sub,real⟩ := realize a.pool (retained i) (fun j => (congrFun row.symm j).le)
  have totalW := (weight_sum real).trans weightEq
  obtain ⟨G,v,live,inj,kernel,checks,faith⟩ := LocalPlaneModel50.parameters hyp (by decide) J totalW
    (by rw [deficit_sum real,room]) (by rwa [CountProfiles.card real])
  have no7 : m≠7 := by
    intro eq
    have prices : ∀ j : Fin 36,PossiblePlanes51.Small j → param j=7 → 14<3*(retained j 0)+2*(retained j 1) := by decide +kernel
    have fail := prices i sm (hm.trans eq)
    clear hm
    subst m
    have price := SeventhDegree51.bound hyp J v inj kernel
    have hc : (classSet c J 3).card=retained i 0 := real.numbers (0:Fin 16)
    have hq : (classSet c J 5).card=retained i 1 := real.numbers (1:Fin 16)
    omega
  have no8 : m≠8 := by
    intro eq
    have prices : ∀ j : Fin 36,PossiblePlanes51.Small j → param j=8 → 7<(retained j 0).choose 2+retained j 1 := by decide +kernel
    have fail := prices i sm (hm.trans eq)
    clear hm
    subst m
    have price := EighthDegreeIncidence.bound hyp (by decide) J v inj kernel
    have hc : (classSet c J 3).card=retained i 0 := real.numbers (0:Fin 16)
    have hq : (classSet c J 5).card=retained i 1 := real.numbers (1:Fin 16)
    rw [hc,hq] at price
    omega
  obtain ⟨x,y,z,bx,by',bz,first,last,listed⟩ := BinaryPlaneBasis.canonical v inj
  have whole : Realizes J (counts a.pool : Profile 16) := row.symm ▸ real
  let model : Model i m x y z := ⟨c,id,a,row,J,sub,whole,low,tight,totalW,unique,pick,pi,hp,v,inj,listed,G,live,checks,faith⟩
  have no2 : m≠2 := by
    intro eq
    have price : ∀ r : Fin 36,PossiblePlanes51.Small r → param r=2 → retained r 1=0 ∧ total (retained r) PlaneOccupancy51.large=5 := by decide +kernel
    obtain ⟨five,big⟩ := price i sm (hm.trans eq)
    clear hm
    subst m
    have on : LocalPlane51.Across model.v := LocalPlane51.across_two v inj
    have full := LocalPlane51.quintic_slots a pick pi hp (no_septic model on)
    let S := Finset.univ.filter fun j : Fin 6 => wt (pick (.inr (.inr j))).val=5
    have empty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have w : wt (pick (.inr (.inr j))).val=5 := (Finset.mem_filter.mp hj).2
      have pos := positive_count a (hp (.inr (.inr j))).1 (1:Fin 16) w
      rw [row,five] at pos; omega
    change 6≤S.card+total (counts a.pool) PlaneOccupancy51.large at full
    rw [row,big,empty,Finset.card_empty] at full; omega
  have deg : m=5 ∨ m=6 := by omega
  have fit := PlaneOccupancy51.necessary (mdeg:=deg.imp_right Or.inl) hyp a J sub whole v inj listed unique pick pi hp kernel
  have n := FrontierPlane51.checked (FinitePlanes51.complete m deg ⟨x,bx⟩) by' bz first last
  change FrontierPlane51.test m x y z=false at n
  have actual := ResourceSites51.necessary deg a J sub whole v inj listed unique pick pi hp kernel (no_septic model)
  rw [row] at actual fit
  rw [←hm] at fit n deg
  have found := PossiblePlanes51.remaining sm deg fit n
  exact ⟨i,m,x,y,z,hm.symm,hm ▸ deg,bx,by',bz,found,actual,⟨model⟩⟩

def Large := (∃ z : Divisor,Clear z ∧ wt z=31 ∧ (∃ q : P,q∣z.p ∧ q.natDegree=2) ∧ NonicResidual.Residue 16 z.p) ∨
    (∃ z : Divisor,Clear z ∧ wt z=33 ∧ (∀ q : P,q∣z.p → q.natDegree≠2) ∧ NonicResidual.Residue 17 z.p)

theorem remaining (packing : OriginalTrack.Packing32.PolyRMFE 51 88) : Candidate ∨ Large := by
  rcases Endpoint51.remaining packing with ⟨c,a,i,id,sm,row⟩|h
  · exact Or.inl (small id a i (param i) rfl sm row)
  · exact Or.inr h

#print axioms remaining
end
end PlaneEndpoint51

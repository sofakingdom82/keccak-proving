import SmallResidues51
import SixShapes51

namespace LargeAssignment51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors
open NineQuintics RelativeCuts
open ProfileReduction51 (retained)

structure Model where
  c : Full 51 87
  id : c.bits=LinearMap.id
  a : Assignment c
  b : BoundaryBlocks.Block c
  hb : b∈a.pool
  clean : Clear b.val
  key : (wt b.val=31 ∧ counts a.pool=retained 10 ∧ factor Q b.val ∧ NonicResidual.Residue 16 b.val.p) ∨
    (wt b.val=33 ∧ counts a.pool=retained 12 ∧ (∀ q : P,q∣b.val.p → q.natDegree≠2) ∧ NonicResidual.Residue 17 b.val.p)

private theorem rows : ∀ i : Fin 36,PossiblePlanes51.Small i ∨ i=10 ∨ i=11 ∨ i=12 := by decide +kernel
private theorem base : ∀ j : Fin 36,j=10 ∨ j=11 ∨ j=12 →
    total (retained j) (fun i : Fin 16 => i.val+1)=39 := by decide +kernel

theorem present (packing : OriginalTrack.Packing32.PolyRMFE 51 88) : Nonempty Model := by
  classical
  have p := (((OriginalTrack.Packing32.bundled_iff 51 88).symm.trans (TrackWidth32.model 51 88)).mp packing)
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=51) (n:=87) p
  obtain ⟨a⟩ := exists_assignment Boundary51.boundary id
  obtain ⟨i,row⟩ := ProfileReduction51.classify id a
  rcases rows i with small|large
  · obtain ⟨j,m,x,y,z,degree,dim,bx,by',bz,found,sites,model⟩ :=
      PlaneEndpoint51.small id a i (PossiblePlanes51.param i) rfl small row
    obtain ⟨rfl,rfl,plane⟩ := SlotFilter51.narrow degree dim bx by' bz found sites
    exact (SmallResidues51.absent model.some plane).elim
  have low := base i large
  rcases ExceptionalRows51.alternative Boundary51.boundary id a with paid|⟨b,hb,w,cl,localPack,free⟩|⟨b,hb,w,cl,localPack,free⟩
  · rw [row,low] at paid; omega
  · have pos := positive_count a hb (14 : Fin 16) w
    rw [row] at pos
    have hit : ∃ q : P,q∣b.val.p ∧ q.natDegree=2 := by
      by_contra! no; exact CleanPlaces51.degree31 cl w no localPack
    obtain ⟨q,dv,deg⟩ := hit
    have nq : q≠0 := by rintro rfl; simp at deg
    have iq := NonicFactors.irr nq (Or.inl deg) (fun t h => (NonicFactors.clean cl).2 t (h.trans dv))
    have eq := UndecicCapacity.quadratic_eq iq deg
    have q0 := wQ
    unfold wt at q0
    rw [←eq,deg] at q0
    have marked : factor Q b.val := ⟨eq ▸ dv,by omega⟩
    rcases large with rfl|rfl|rfl
    · exact ⟨⟨c,id,a,b,hb,cl,Or.inl ⟨w,row,marked,localPack⟩⟩⟩
    · exact (free (congrFun row 1) q dv deg).elim
    · exact (show ¬0<retained 12 14 by decide) pos |>.elim
  · have pos := positive_count a hb (15 : Fin 16) w
    rw [row] at pos
    rcases large with rfl|rfl|rfl
    · exact ((show ¬0<retained 10 15 by decide) pos).elim
    · exact ((show ¬0<retained 11 15 by decide) pos).elim
    · exact ⟨⟨c,id,a,b,hb,cl,Or.inr ⟨w,row,free (congrFun row 1),localPack⟩⟩⟩

theorem others (p : Model) (t : BoundaryBlocks.Block p.c) (ht : t∈p.a.pool) (diff : t≠p.b) :
    wt t.val=1 ∨ wt t.val=5 ∨ wt t.val=7 := by
  rcases weights Boundary51.boundary t with w|⟨i,w⟩
  · exact Or.inl w
  have pos := positive_count p.a ht i w
  have dodge (n : ℕ) (wtb : wt p.b.val=n) (card : (classSet p.c p.a.pool n).card=1) : wt t.val≠n := by
    intro eq
    exact diff (Finset.card_le_one.mp card.le t (Finset.mem_filter.mpr ⟨ht,eq⟩) p.b (Finset.mem_filter.mpr ⟨p.hb,wtb⟩))
  rcases p.key with ⟨big,row,_⟩|⟨big,row,_⟩
  · rw [row] at pos
    have opt : ∀ i : Fin 16,0<retained 10 i → weight i=5 ∨ weight i=7 ∨ weight i=31 := by decide +kernel
    rcases opt i pos with h|h|h
    · exact Or.inr (Or.inl (w.trans h))
    · exact Or.inr (Or.inr (w.trans h))
    · exact (dodge 31 big (congrFun row 14) (w.trans h)).elim
  · rw [row] at pos
    have opt : ∀ i : Fin 16,0<retained 12 i → weight i=5 ∨ weight i=7 ∨ weight i=33 := by decide +kernel
    rcases opt i pos with h|h|h
    · exact Or.inr (Or.inl (w.trans h))
    · exact Or.inr (Or.inr (w.trans h))
    · exact (dodge 33 big (congrFun row 15) (w.trans h)).elim

#print axioms present
end
end LargeAssignment51

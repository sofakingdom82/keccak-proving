import EqualDegreeShifts
import DiagonalParameters

namespace ShiftProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
variable {k n s : ℕ} {c : Full k n}

/-- If a block's entire space of multiples is forced into the image,
its constant and linear shifts constrain the joint residues of all equal-degree blocks. -/
theorem exclude (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (Block c))
    (p : Profile s) (fit : Fits p (counts I)) (i : Fin s) {m r h : ℕ}
    (low : weight i<m) (enoughRank : m-weight i+1+(i.val+1)≤r) (count : h+1≤p i)
    (manyFinite : 2^i.val<h) (two : 2≤h)
    (weightEq : total p weight=n+m+2) (many : m<total p (fun _=>1))
    (room : n+1-k+r≤total p (fun j=>j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=m) hyp r J
    (by rw [weight_sum jr,weightEq])
    (by rw [deficit_sum jr]; exact room) (by omega)
  let Q := classSet c J (weight i)
  let T := Q.filter fun b => b.val.e=0
  let inf := Q.filter fun b => b.val.e≠0
  have infSize : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have dis := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun e => ne (Subtype.ext e))
    exact dis.2.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have enough : h≤Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have counted := jr.numbers i
    have split := Finset.card_filter_add_card_filter_not (s:=Q) (p:=fun b => b.val.e=0)
    change T.card+inf.card=Q.card at split
    change Q.card=p i at counted
    omega
  let ix : Fin h ↪ ↥T := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥T).symm.toEmbedding
  let b (j : Fin h) := (ix j).val.val
  let g (j : Fin h) := (b j).p
  have part (t : T) := Finset.mem_filter.mp t.property
  have weigh (j : Fin h) : wt (b j)=weight i := (Finset.mem_filter.mp (part (ix j)).1).2
  have inJ (j : Fin h) : (ix j).val∈J := (Finset.mem_filter.mp (part (ix j)).1).1
  have fin (j : Fin h) : (b j).e=0 := (part (ix j)).2
  have deg (j : Fin h) : (g j).natDegree=weight i := by
    have h := weigh j
    change (g j).natDegree+(b j).e=weight i at h
    rw [fin,Nat.add_zero] at h
    exact h
  have dis {i j : Fin h} (ne : i≠j) : Apart (b i) (b j) :=
    DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) (ix i).val.property (ix j).val.property
      (fun h => ne (ix.injective (Subtype.ext (Subtype.ext h))))
  have distinct {i j : Fin h} (ne : i≠j) : g i≠g j := by
    intro eq
    apply ne
    apply ix.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Divisor.ext eq ((fin i).trans (fin j).symm)
  have all (j : Fin h) : multiples m (b j)≤range v := by
    let B := multiples m (b j)
    have le : (B.comap v).map v≤B := Submodule.map_comap_le _ _
    have rank := ranks (⟨(ix j).val,inJ j⟩ : J) (by change wt (b j)≤m; rw [weigh]; omega)
    have eq := (ix j).val.property.1.2.2
    change 2*fee c (b j)=wt (b j)+1 at eq
    change r-(wt (b j)-fee c (b j))≤finrank F (B.comap v) at rank
    have d : finrank F B=m-weight i+1 := by rw [show B=multiples m (b j) from rfl, DivisorAmbient.rank _ (by rw [weigh]; omega),weigh]
    have rankMap := (Submodule.equivMapOfInjective v inj (B.comap v)).finrank_eq
    have w := weigh j
    have odd : weight i=2*i.val+3 := rfl
    have full : (B.comap v).map v=B := Submodule.eq_of_le_of_finrank_le le (by omega)
    rw [show multiples m (b j)=B from rfl,←full]
    exact LinearMap.map_le_range

  let a : Fin h := ⟨0,by omega⟩
  let j : Fin h := ⟨1,by omega⟩
  let E := (D m).subtype.comp v
  let L := (AdjoinRoot.mkₐ (g a)).toLinearMap.comp E
  have encoded (y : Fin h) (u : P) (du : u.natDegree≤m-weight i) : g y*u∈range E := by
    let z : D m := ⟨g y*u,memD.mpr ((natDegree_mul_le ..).trans (by rw [deg]; omega))⟩
    have hz : z∈multiples m (b y) := by
      change ∃ q : D (m-wt (b y)),(times (b y).p (m-wt (b y))) q=z.val
      exact ⟨⟨u,memD.mpr (by rw [weigh]; exact du)⟩,rfl⟩
    obtain ⟨x,hx⟩ := all y hz
    exact ⟨x,congrArg Subtype.val hx⟩
  have red {u : P} (hu : u∈range E) : AdjoinRoot.mk (g a) u∈range L := by
    obtain ⟨x,rfl⟩ := hu; exact ⟨x,rfl⟩
  have lim := EqualDegreeShifts.residue_rank (b:=i.val+1) (by omega) g
    (fun x y eq=>by by_contra ne; exact distinct ne eq) (g a) (monic₂ (b a).nz)
    (fun y=>monic₂ (b y).nz) (fun y=>(deg y).trans (deg a).symm)
    ⟨j,(dis (show a≠j from fun e=>by have z := congrArg Fin.val e; change 0=1 at z; contradiction)).1⟩
    (by rw [deg]; unfold weight; omega) (by simpa using manyFinite) (range L)
    (fun y=>red (by simpa using encoded y 1 (by simp)))
    (fun y=>red (by rw [mul_comm X]; exact encoded y X (by rw [natDegree_X]; omega)))
  have rank := ranks (⟨(ix a).val,inJ a⟩ : J) (by change wt (b a)≤m; rw [weigh]; omega)
  let K := (multiples m (b a)).comap v
  have contained : K≤ker L := by
    intro x hx
    obtain ⟨q,hq⟩ := hx
    change AdjoinRoot.mk (g a) (v x:P)=0
    apply AdjoinRoot.mk_eq_zero.mpr
    exact ⟨q.val,hq.symm⟩
  change i.val+1<finrank F (range L) at lim
  have dims := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dims
  have bound := Submodule.finrank_mono contained
  have eq := (ix a).val.property.1.2.2
  change 2*fee c (b a)=wt (b a)+1 at eq
  change r-(wt (b a)-fee c (b a))≤finrank F K at rank
  have w := weigh a
  have odd : weight i=2*i.val+3 := rfl
  omega

#print axioms exclude
end
end ShiftProfile

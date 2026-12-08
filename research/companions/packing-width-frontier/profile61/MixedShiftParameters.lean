import MixedShifts
import DiagonalParameters

namespace MixedShiftParameters
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
variable {k n s : ℕ} {c : Full k n}

private theorem select_finite (hyp : DiagonalBlocks.Geometry k n s) (J : Finset (Block c))
    (w : ℕ) (large : 5≤(classSet c J w).card) :
    ∃ b : Fin 4 ↪ Block c,∀ i,b i∈J ∧ wt (b i).val=w ∧ (b i).val.e=0 := by
  classical
  let U := classSet c J w
  let T := U.filter fun b=>b.val.e=0
  let inf := U.filter fun b=>b.val.e≠0
  have one : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have dis := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun e => ne (Subtype.ext e))
    exact dis.2.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have enough : 4≤Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have split := Finset.card_filter_add_card_filter_not (s:=U) (p:=fun b=>b.val.e=0)
    change T.card+inf.card=U.card at split
    change 5≤U.card at large
    omega
  let pick := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥T).symm.toEmbedding
  refine ⟨⟨fun i=>(pick i).val,fun _ _ eq=>pick.injective (Subtype.ext eq)⟩,?_⟩
  intro i
  have ⟨u,e⟩ := Finset.mem_filter.mp (pick i).property
  have ⟨j,w0⟩ := Finset.mem_filter.mp u
  exact ⟨j,w0,e⟩

/-- A degree-ten interpolation space with six dimensions cannot fit five
septic and five nonic projective supports under the tight divisor bounds. -/
theorem exclude (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (Block c)) (p : Profile s)
    (fit : Fits p (counts I)) (a b : Fin s) (wa : weight a=7) (wb : weight b=9)
    (ca : 5≤p a) (cb : 5≤p b) (mass : total p weight=n+12) (many : 10<total p (fun _=>1))
    (room : n+1-k+6≤total p (fun i=>i.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _=>1) (fun _=>1) (fun _ _ _ _=>rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=10) hyp 6 J
    (by rw [weight_sum jr]; exact mass) (by rw [deficit_sum jr]; exact room)
    (by rw [cnt]; exact many)
  obtain ⟨a,ha⟩ := select_finite hyp J 7 (by rw [←wa,jr.numbers]; exact ca)
  obtain ⟨b,hb⟩ := select_finite hyp J 9 (by rw [←wb,jr.numbers]; exact cb)
  let f (j : Fin 4) := (a j).val.p
  have df (j) : (f j).natDegree=7 := by
    have h := (ha j).2.1
    change (f j).natDegree+(a j).val.e=7 at h
    rwa [(ha j).2.2,Nat.add_zero] at h
  have dg (i) : (b i).val.p.natDegree=9 := by
    have h := (hb i).2.1
    change (b i).val.p.natDegree+(b i).val.e=9 at h
    rwa [(hb i).2.2,Nat.add_zero] at h
  let g (i : Fin 4) : D 9 := ⟨(b i).val.p,memD.mpr (dg i).le⟩
  have separate {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.property y.property (fun e=>ne (Subtype.ext e))
  let E := (D 10).subtype.comp v
  let L (j : Fin 4) := (AdjoinRoot.mkₐ (f j)).toLinearMap.comp E
  have low (j : Fin 4) : finrank F (range (L j))≤3 := by
    let K := (multiples 10 (a j).val).comap v
    have contained : K≤ker (L j) := by
      rintro x ⟨q,eq⟩
      change AdjoinRoot.mk (f j) (v x : P)=0
      exact AdjoinRoot.mk_eq_zero.mpr ⟨q.val,eq.symm⟩
    have dim := (L j).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at dim
    have bound := Submodule.finrank_mono contained
    have rank := ranks (⟨a j,(ha j).1⟩ : J) (by change wt (a j).val≤10; rw [(ha j).2.1]; decide)
    change 6-(wt (a j).val-fee c (a j).val)≤finrank F K at rank
    have eq := (a j).property.1.2.2
    change 2*fee c (a j).val=wt (a j).val+1 at eq
    rw [(ha j).2.1] at rank eq
    omega
  have all (i : Fin 4) : multiples 10 (b i).val≤range v := by
    let B := multiples 10 (b i).val
    have le : (B.comap v).map v≤B := Submodule.map_comap_le _ _
    have rank := ranks (⟨b i,(hb i).1⟩ : J) (by change wt (b i).val≤10; rw [(hb i).2.1]; decide)
    change 6-(wt (b i).val-fee c (b i).val)≤finrank F (B.comap v) at rank
    have eq := (b i).property.1.2.2
    change 2*fee c (b i).val=wt (b i).val+1 at eq
    rw [(hb i).2.1] at rank eq
    have dim : finrank F B=2 := by change finrank F (multiples 10 (b i).val)=2; rw [DivisorAmbient.rank _ (by rw [(hb i).2.1]; decide),(hb i).2.1]
    have d := (Submodule.equivMapOfInjective v inj (B.comap v)).finrank_eq
    have same : (B.comap v).map v=B := Submodule.eq_of_le_of_finrank_le le (by omega)
    rw [show multiples 10 (b i).val=B from rfl,←same]
    exact LinearMap.map_le_range
  have red (i j : Fin 4) (u : P) (small : u.natDegree≤1) :
      AdjoinRoot.mk (f j) ((g i).val*u)∈range (L j) := by
    let z : D 10 := ⟨(g i).val*u,memD.mpr ((natDegree_mul_le ..).trans (by change (b i).val.p.natDegree+u.natDegree≤10; rw [dg]; omega))⟩
    have hz : z∈multiples 10 (b i).val := by
      change ∃ q : D (10-wt (b i).val),(times (b i).val.p (10-wt (b i).val)) q=z.val
      exact ⟨⟨u,memD.mpr (by rw [(hb i).2.1]; exact small)⟩,rfl⟩
    obtain ⟨x,hx⟩ := all i hz
    exact ⟨x,congrArg (AdjoinRoot.mk (f j)) (congrArg Subtype.val hx)⟩
  refine MixedShifts.exclusion (m:=7) (d:=9) (by decide) (by decide) g ?_ f (fun j=>monic₂ (a j).val.nz) df ?_ ?_ (fun j=>range (L j)) low ?_ ?_
  · intro i j eq
    exact b.injective (Subtype.ext (Divisor.ext (congrArg Subtype.val eq) ((hb i).2.2.trans (hb j).2.2.symm)))
  · intro i j ne
    exact (separate (fun e=>ne (a.injective e))).1
  · intro i j
    apply (separate (x:=a j) (y:=b i) (by intro e; have w := (ha j).2.1; rw [e,(hb i).2.1] at w; contradiction)).1
  · intro i j; simpa only [mul_one] using red i j 1 (by simp)
  · intro i j; rw [mul_comm X]; exact red i j X (by simp)

#print axioms exclude
end
end MixedShiftParameters

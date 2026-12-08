import DiagonalParameters

namespace SepticHalf
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
abbrev V4 := Fin 4→F

private theorem outside (f : Fin 8→V4) (fi : Function.Injective f) (top : V4→ₗ[F] F)
    (hit : ∀ i,top (f i)≠0) (B C : Submodule F V4) (db : 2≤finrank F B) (dc : 2≤finrank F C)
    (apart : B⊓C=⊥) (miss : ∀ i,f i∉B ∧ f i∉C) : False := by
  classical
  let H := ker top
  have size := top.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at size
  have small := Submodule.finrank_le (range top)
  rw [Module.finrank_self] at small
  have low : 3≤finrank F H := by change 3≤finrank F (ker top); omega
  have hc : Fintype.card H=2^finrank F H := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F H).equivFun.toEquiv
  let send (i : Fin 8) : {x : V4 // x∉H} := ⟨f i,hit i⟩
  have inject : Function.Injective send := fun i j eq => fi (congrArg Subtype.val eq)
  have c8 : Fintype.card {x : V4 // x∉H}≤8 := by
    rw [Fintype.card_subtype_compl]
    have big := Nat.pow_le_pow_right (by decide : 0<2) low
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at *
    change 16-Fintype.card H≤8
    omega
  have onto : Function.Surjective send := (Fintype.bijective_iff_injective_and_card send).mpr
    ⟨inject,le_antisymm (Fintype.card_le_of_injective send inject) (by simpa using c8)⟩ |>.surjective
  have within (K : Submodule F V4) (avoid : ∀ i,f i∉K) : K≤H := by
    intro x hx
    by_contra nx
    obtain ⟨i,eq⟩ := onto ⟨x,nx⟩
    have same : f i=x := congrArg Subtype.val eq
    exact avoid i (same.symm ▸ hx)
  have contained := sup_le (within B (fun i => (miss i).1)) (within C (fun i => (miss i).2))
  have dims := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [apart,finrank_bot,add_zero] at dims
  have all : B⊔C=⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; have le := Submodule.finrank_le (B⊔C); rw [finrank_fin_fun] at le; omega)
  rw [all] at contained
  exact hit 0 (contained (Submodule.mem_top : f 0∈(⊤ : Submodule F V4)))

/-- Two complementary quintic kernels preclude eight finite septic witnesses
in the affine half of a four-dimensional space of degree-seven parameters. -/
theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (I : Finset (Block c)) (p : Profile s) (fit : Fits p (counts I)) (qi si : Fin s)
    (wq : weight qi=5) (ws : weight si=7) (quint : 2≤p qi) (sept : 9≤p si)
    (weightEq : total p weight=n+9) (many : 7<total p (fun _=>1))
    (room : n+1-k+4≤total p (fun j => j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=7) hyp 4 J
    (by rw [weight_sum jr,weightEq]) (by rw [deficit_sum jr]; exact room) (by omega)
  let Q := classSet c J 5
  let U := classSet c J 7
  let T := U.filter fun b => b.val.e=0
  let inf := U.filter fun b => b.val.e≠0
  have infSize : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have dis := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun e => ne (Subtype.ext e))
    exact dis.2.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have e8 : 8≤Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have count := jr.numbers si
    rw [ws] at count
    have split := Finset.card_filter_add_card_filter_not (s:=U) (p:=fun b => b.val.e=0)
    change T.card+inf.card=U.card at split
    change U.card=p si at count
    omega
  have e2 : 2≤Fintype.card ↥Q := by rw [Fintype.card_coe]; change 2≤(classSet c J 5).card; rw [←wq,jr.numbers]; exact quint
  let z : Fin 8 ↪ ↥T := (Fin.castLEEmb e8).trans (Fintype.equivFin ↥T).symm.toEmbedding
  let q : Fin 2 ↪ ↥Q := (Fin.castLEEmb e2).trans (Fintype.equivFin ↥Q).symm.toEmbedding
  let K (b : Block c) := (multiples 7 b.val).comap v
  have zU (i) : (z i).val∈U := (Finset.mem_filter.mp (z i).property).1
  have w7 (i) : wt (z i).val.val=7 := (Finset.mem_filter.mp (zU i)).2
  have w5 (i) : wt (q i).val.val=5 := (Finset.mem_filter.mp (q i).property).2
  have d7 (i) : 1≤finrank F (K (z i).val) := by
    have h := ranks ⟨(z i).val,(Finset.mem_filter.mp (zU i)).1⟩ ((w7 i).le)
    have e := (z i).val.property.1.2.2
    change 2*fee c (z i).val.val=wt (z i).val.val+1 at e
    change 4-(wt (z i).val.val-fee c (z i).val.val)≤finrank F (K (z i).val) at h
    have w := w7 i; omega
  have d5 (i) : 2≤finrank F (K (q i).val) := by
    have w := w5 i
    have h := ranks ⟨(q i).val,(Finset.mem_filter.mp (q i).property).1⟩ (by change wt (q i).val.val≤7; omega)
    have e := (q i).val.property.1.2.2
    change 2*fee c (q i).val.val=wt (q i).val.val+1 at e
    change 4-(wt (q i).val.val-fee c (q i).val.val)≤finrank F (K (q i).val) at h
    omega
  have pick (i) : ∃ x : V4,x∈K (z i).val ∧ x≠0 := by
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (d7 i)
    exact ⟨x.val,x.property,fun h => nz (Subtype.ext h)⟩
  choose f mem nz using pick
  have joint {a b : Block c} (diff : a≠b) (aw : wt a.val≤7) (bw : wt b.val≤7) (excess : 7<wt a.val+wt b.val)
      {x : V4} (xa : x∈K a) (xb : x∈K b) : x=0 := by
    by_contra ne
    have non : (v x:P)≠0 := fun h => ne (inj ((Subtype.ext h).trans (map_zero v).symm))
    have am := (DivisorAmbient.membership a.val aw (v x) non).mp xa
    have bm := (DivisorAmbient.membership b.val bw (v x) non).mp xb
    have ab := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun h => diff (Subtype.ext h))
    have limit := factor_wt (NineQuintics.combine ab am bm)
    rw [wt_mul,wt_lift _ (v x).property] at limit
    omega
  have fi : Function.Injective f := by
    intro i j same
    by_contra ne
    exact nz i (joint (fun h => ne (z.injective (Subtype.ext h))) (w7 i).le (w7 j).le
      (by rw [w7,w7]; decide) (mem i) (same ▸ mem j))
  let top := ((lcoeff F 7).comp (D 7).subtype).comp v
  have hit (i) : top (f i)≠0 := by
    have non : (v (f i):P)≠0 := fun h => nz i (inj ((Subtype.ext h).trans (map_zero v).symm))
    have h := (DivisorAmbient.membership _ (w7 i).le _ non).mp (mem i)
    have ex := (Finset.mem_filter.mp (z i).property).2
    have w := w7 i
    change (z i).val.val.p.natDegree+(z i).val.val.e=7 at w
    rw [ex,Nat.add_zero] at w
    have lower := natDegree_le_of_dvd h.1 non
    change (z i).val.val.p.natDegree≤(v (f i):P).natDegree at lower
    have upper := memD.mp (v (f i)).property
    change (v (f i):P).coeff 7≠0
    have hdeg : (v (f i):P).natDegree=7 := by omega
    have nzcoeff := leadingCoeff_ne_zero.mpr non
    rw [←coeff_natDegree,hdeg] at nzcoeff
    exact nzcoeff
  have sep : K (q 0).val⊓K (q 1).val=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot _).mpr (joint (fun h => (by decide : (0:Fin 2)≠1) (q.injective (Subtype.ext h)))
      (by rw [w5]; decide) (by rw [w5]; decide) (by rw [w5,w5]; decide) hx.1 hx.2)
  have miss (i j) : f i∉K (q j).val := by
    intro h
    have diff : (z i).val≠(q j).val := fun eq => by have a := w7 i; rw [eq,w5] at a; omega
    exact nz i (joint diff (w7 i).le (by rw [w5]; decide) (by rw [w7,w5]; decide) (mem i) h)
  exact outside f fi top hit _ _ (d5 0) (d5 1) sep (fun i => ⟨miss i 0,miss i 1⟩)

#print axioms exclude
end
end SepticHalf

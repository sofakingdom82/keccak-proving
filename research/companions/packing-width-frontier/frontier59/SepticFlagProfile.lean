import AffineFlagCount

namespace SepticFlagProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
abbrev V4 := Fin 4→F

/-- Finite septic words share the same nonzero leading coefficient. The
remaining kernels supply distinct words in that half of the parameter space. -/
theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (I : Finset (Block c)) (p : Profile s) (fit : Fits p (counts I)) (qi si : Fin s)
    {h t w : ℕ} (wq : weight qi=w) (ws : weight si=7)
    (kind : w=3 ∨ w=5) (cross : 2<h → w=5)
    (smallCount : h≤p qi) (sept : t+1≤p si) (pos : 0<t) (excess : 8<t+2*(h-1))
    (weightEq : total p weight=n+9) (many : 7<total p (fun _=>1))
    (room : n+1-k+4≤total p (fun j => j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=7) hyp 4 J
    (by rw [weight_sum jr,weightEq]) (by rw [deficit_sum jr]; exact room) (by omega)
  let Q := classSet c J w
  let U := classSet c J 7
  let T := U.filter fun b => b.val.e=0
  let inf := U.filter fun b => b.val.e≠0
  have infSize : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have dis := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun e => ne (Subtype.ext e))
    exact dis.2.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have e8 : t≤Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have count := jr.numbers si
    rw [ws] at count
    have split := Finset.card_filter_add_card_filter_not (s:=U) (p:=fun b => b.val.e=0)
    change T.card+inf.card=U.card at split
    change U.card=p si at count
    omega
  have e2 : h≤Fintype.card ↥Q := by rw [Fintype.card_coe]; change h≤(classSet c J w).card; rw [←wq,jr.numbers]; exact smallCount
  let z : Fin t ↪ ↥T := (Fin.castLEEmb e8).trans (Fintype.equivFin ↥T).symm.toEmbedding
  let q : Fin h ↪ ↥Q := (Fin.castLEEmb e2).trans (Fintype.equivFin ↥Q).symm.toEmbedding
  let K (b : Block c) := (multiples 7 b.val).comap v
  have zU (i) : (z i).val∈U := (Finset.mem_filter.mp (z i).property).1
  have w7 (i) : wt (z i).val.val=7 := (Finset.mem_filter.mp (zU i)).2
  have w5 (i) : wt (q i).val.val=w := (Finset.mem_filter.mp (q i).property).2
  have d7 (i) : 1≤finrank F (K (z i).val) := by
    have h := ranks ⟨(z i).val,(Finset.mem_filter.mp (zU i)).1⟩ ((w7 i).le)
    have e := (z i).val.property.1.2.2
    change 2*fee c (z i).val.val=wt (z i).val.val+1 at e
    change 4-(wt (z i).val.val-fee c (z i).val.val)≤finrank F (K (z i).val) at h
    have w := w7 i; omega
  have d5 (i) : 4-(w-1)/2≤finrank F (K (q i).val) := by
    have bound := w5 i
    have h := ranks ⟨(q i).val,(Finset.mem_filter.mp (q i).property).1⟩ (by change wt (q i).val.val≤7; omega)
    have e := (q i).val.property.1.2.2
    change 2*fee c (q i).val.val=wt (q i).val.val+1 at e
    change 4-(wt (q i).val.val-fee c (q i).val.val)≤finrank F (K (q i).val) at h
    rcases kind with rfl|rfl <;> omega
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
  have miss (i j) : f i∉K (q j).val := by
    intro h
    have diff : (z i).val≠(q j).val := fun eq => by have a := w7 i; rw [eq,w5] at a; omega
    exact nz i (joint diff (w7 i).le (by rw [w5]; omega) (by rw [w7,w5]; omega) (mem i) h)

  have diff {i j : Fin h} (ne : i≠j) : (q i).val≠(q j).val := fun e=>ne (q.injective (Subtype.ext e))
  have meet {i j : Fin h} (ne : i≠j) (five : w=5) : K (q i).val⊓K (q j).val=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (Submodule.mem_bot _).mpr (joint (diff ne) (by rw [w5,five]; decide) (by rw [w5,five]; decide)
      (by rw [w5,w5,five]; decide) hx.1 hx.2)
  have spans {i j : Fin h} (ne : i≠j) : K (q i).val⊔K (q j).val=⊤ := by
    have dims := Submodule.finrank_sup_add_finrank_inf_eq (K (q i).val) (K (q j).val)
    have low1 := d5 i
    have low2 := d5 j
    have le := Submodule.finrank_le (K (q i).val⊔K (q j).val)
    rw [finrank_fin_fun] at le
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_fin_fun]
    rcases kind with three|five
    · let A := (q i).val.val
      let B := (q j).val.val
      have wa : wt A=3 := (w5 i).trans three
      have wb : wt B=3 := (w5 j).trans three
      have apart : Apart A B := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun])
        (q i).val.property (q j).val.property (fun e=>diff ne (Subtype.ext e))
      let L := K (q i).val⊓K (q j).val
      have bounded : L.map v≤multiples 7 (mulD A B) := by
        rw [←DivisorAmbient.intersect apart (by omega : wt A+wt B≤7)]
        rintro y ⟨x,hx,rfl⟩
        exact ⟨hx.1,hx.2⟩
      have mapRank := (Submodule.equivMapOfInjective v inj L).finrank_eq
      have rankLe := Submodule.finrank_mono bounded
      rw [DivisorAmbient.rank _ (by rw [wt_mul]; omega),wt_mul,wa,wb] at rankLe
      change finrank F ↥(K (q i).val⊓K (q j).val)=finrank F (L.map v) at mapRank
      rw [three] at low1 low2
      omega
    · rw [meet ne five,finrank_bot,add_zero] at dims
      rw [five] at low1 low2
      omega
  have limit := AffineFlagCount.count f fi top hit pos (fun j=>K (q j).val)
    (fun j=>le_trans (by rcases kind with a|a <;> rw [a] <;> decide) (d5 j))
    (fun _ _ ne=>spans ne) (fun large _ _ ne=>meet ne (cross large)) miss
  omega

#print axioms exclude
end
end SepticFlagProfile

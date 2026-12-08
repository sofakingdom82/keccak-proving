import DiagonalParameters
import DivisorIncidence
import DiagonalCut

namespace CubicCosets
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
abbrev Vn (r : ℕ) := Fin r→F

private theorem sum_inside {r : ℕ} (L : Submodule F (Vn r)) (large : r-1≤finrank F L) {x y : Vn r} (hx : x∉L) (hy : y∉L) : x+y∈L := by
  have rank := L.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at rank
  have xn : L.mkQ x≠0 := fun e => hx ((Submodule.Quotient.mk_eq_zero L).mp e)
  have yn : L.mkQ y≠0 := fun e => hy ((Submodule.Quotient.mk_eq_zero L).mp e)
  have fill : Submodule.span F {L.mkQ x}=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton xn]
    have le := Submodule.finrank_le (Submodule.span F {L.mkQ x})
    rw [finrank_span_singleton xn] at le
    omega
  have mem : L.mkQ y∈Submodule.span F {L.mkQ x} := fill ▸ Submodule.mem_top
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
  have two : ∀ t : F,t=0 ∨ t=1 := by decide
  rcases two t with rfl|rfl
  · exact (yn (by simpa using ht.symm)).elim
  · have eq : L.mkQ x=L.mkQ y := by simpa using ht
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x+y)=0
    rw [map_add,eq]
    simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : F => t • L.mkQ y) (by decide : (1:F)+1=0)


/-- Every large-block witness misses every cubic kernel. Differences of two
witnesses lie in all these binary hyperplanes, hence in the space of
multiples of the product of the cubics. -/
theorem exclude {k n s m r : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (I : Finset (Block c)) (p : Profile s) (fit : Fits p (counts I)) (ci bi : Fin s) {h : ℕ}
    (wc : weight ci=3) (cubes : h≤p ci) (fitC : 3*h≤m) (small : 3≤m)
    (wb : weight bi≤m) (apart : m<3+weight bi) (outside : m<2*weight bi) (different : weight bi≠3)
    (active : bi.val+1<r) (crowded : 2^(m-3*h+1)<p bi)
    (weightEq : total p weight=n+m+2) (many : m<total p (fun _=>1))
    (room : n+1-k+r≤total p (fun j=>j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=m) hyp r J
    (by rw [weight_sum jr,weightEq]) (by rw [deficit_sum jr]; exact room) (by omega)
  have enough : h≤(classSet c J (weight ci)).card := by rw [jr.numbers]; exact cubes
  obtain ⟨C,subC,sizeC⟩ := Finset.exists_subset_card_eq enough
  have cube (b) (hb : b∈C) := Finset.mem_filter.mp (subC hb)
  let B := classSet c J (weight bi)
  have block (b : B) := Finset.mem_filter.mp b.property
  let K (b : Block c) := DivisorIncidence.K v b.val
  have rank {i : Fin s} {b : Block c} (hj : b∈J) (w : wt b.val=weight i) (low : wt b.val≤m) :
      r-(i.val+1)≤finrank F (K b) := by
    have d := ranks ⟨b,hj⟩ low
    change r-(wt b.val-fee c b.val)≤finrank F (K b) at d
    have eq := b.property.1.2.2
    change 2*fee c b.val=wt b.val+1 at eq
    unfold weight at w; omega
  have pick (b : B) : ∃ x : Vn r,x∈K b.val ∧ x≠0 := by
    have pos := rank (block b).1 (block b).2 ((block b).2 ▸ wb)
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0<finrank F (K b.val))
    exact ⟨x.val,x.property,fun e=>nz (Subtype.ext e)⟩
  choose f mem nz using pick
  have joint {x y : Block c} (ne : x≠y) (a : wt x.val≤m) (b : wt y.val≤m) (big : m<wt x.val+wt y.val) :
      K x⊓K y=⊥ :=
    DivisorIncidence.incompatible v inj (DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.property y.property (fun e=>ne (Subtype.ext e))) a b big
  have fi : Function.Injective f := by
    intro a b eq
    by_contra ne
    have both : f a∈K a.val⊓K b.val := ⟨mem a,eq ▸ mem b⟩
    rw [joint (fun e=>ne (Subtype.ext e)) ((block a).2 ▸ wb) ((block b).2 ▸ wb)
      (by rw [(block a).2,(block b).2]; omega),Submodule.mem_bot] at both
    exact nz a both
  have miss (b : B) (a) (ha : a∈C) : f b∉K a := by
    intro hit
    have aw := (cube a ha).2.trans wc
    have bw := (block b).2
    have ne : b.val≠a := fun e=>different (bw.symm.trans (e ▸ aw))
    have both : f b∈K b.val⊓K a := ⟨mem b,hit⟩
    rw [joint ne (bw ▸ wb) (aw ▸ small) (by omega),Submodule.mem_bot] at both
    exact nz b both
  have bcount : B.card=p bi := jr.numbers bi
  obtain ⟨base,baseMem⟩ := Finset.card_pos.mp (show 0<B.card by rw [bcount]; exact (Nat.zero_le _).trans_lt crowded)
  let z (b : B) := f b+f ⟨base,baseMem⟩
  have inside (b : B) (a) (ha : a∈C) : z b∈K a := by
    have d := rank (cube a ha).1 (cube a ha).2 (((cube a ha).2.trans wc) ▸ small)
    have ix : ci.val=0 := by unfold weight at wc; omega
    rw [ix] at d
    exact sum_inside (K a) d (miss b a ha) (miss _ a ha)
  obtain ⟨D0,w,_,div⟩ := DiagonalCut.product c hyp (by rw [finrank_fin_fun]) C
  have weight : wt D0=3*h := by
    rw [w,Finset.sum_congr rfl (fun a ha=>(cube a ha).2.trans wc),Finset.sum_const,sizeC,smul_eq_mul,Nat.mul_comm]
  have lift_all (b : B) : v (z b)∈multiples m D0 := by
    by_cases n0 : (v (z b):P)=0
    · rw [show v (z b)=0 from Subtype.ext n0]; exact Submodule.zero_mem _
    apply (DivisorAmbient.membership _ (weight ▸ fitC) _ n0).mpr
    apply div
    intro a ha
    exact (DivisorAmbient.membership a.val (((cube a ha).2.trans wc) ▸ small) _ n0).mp (inside b a ha)
  have factors (b : B) : ∃ q : D (m-wt D0), D0.p*(q:P)=(v (z b):P) := lift_all b
  choose q val using factors
  let send (b : B) : Fin (2^(m-wt D0+1)) := ⟨BinaryPlaneBasis.word (q b),BinaryPlaneBasis.bound _⟩
  have inject : Function.Injective send := by
    intro a b eq
    have same : q a=q b := BinaryPlaneBasis.injective (congrArg Fin.val eq)
    have poly : (v (z a):P)=(v (z b):P) := by rw [←val,←val b,same]
    exact fi (add_right_cancel (inj (Subtype.ext poly)))
  have bound := Fintype.card_le_of_injective send inject
  rw [Fintype.card_coe,bcount,Fintype.card_fin,weight] at bound
  exact Nat.not_lt_of_ge bound crowded

#print axioms exclude
end
end CubicCosets

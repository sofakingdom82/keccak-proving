import DiagonalParameters

namespace TwoCubicQuintics
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient ExactBlocks
abbrev V4 := Fin 4→F

private theorem sum_inside (L : Submodule F V4) (large : 3≤finrank F L) {x y : V4} (hx : x∉L) (hy : y∉L) : x+y∈L := by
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

private theorem cancel {a b u : Divisor} (sep : Apart a b) (h : factor a (mulD b u)) : factor a u := by
  obtain ⟨x,y,bez⟩ := sep.1
  obtain ⟨q,eq⟩ := h.1
  change b.p*u.p=a.p*q at eq
  refine ⟨⟨x*u.p+y*q,by linear_combination y*eq-u.p*bez⟩,?_⟩
  have bound := h.2
  change a.e≤b.e+u.e at bound
  rcases sep.2 with e|e <;> omega

private theorem same_weight {a b : Divisor} (pol : a.p=b.p) (w : wt a=wt b) : a=b := by
  apply Divisor.ext pol
  unfold wt at w
  rw [pol] at w; omega

/-- Four product words from two cubics and two quintics force the sum of
the two quintics to be divisible by both cubics, exceeding its degree. -/
theorem obstruction (v : V4→ₗ[F] D 8) (inj : Function.Injective v)
    (C Q : Fin 2→Divisor) (wc : ∀ i,wt (C i)=3) (wq : ∀ i,wt (Q i)=5)
    (cs : Pairwise fun i j => Apart (C i) (C j)) (qs : Pairwise fun i j => Apart (Q i) (Q j))
    (cq : ∀ i j,Apart (C i) (Q j))
    (cr : ∀ i,3≤finrank F ((multiples 8 (C i)).comap v))
    (qr : ∀ j,2≤finrank F ((multiples 8 (Q j)).comap v)) : False := by
  classical
  let K (a : Divisor) := (multiples 8 a).comap v
  have witness (i j) : ∃ x : V4,x≠0 ∧ (v x:P)=(C i).p*(Q j).p := by
    have high := Submodule.finrank_sup_add_finrank_inf_eq (K (C i)) (K (Q j))
    have lim := Submodule.finrank_le (K (C i)⊔K (Q j))
    rw [finrank_fin_fun] at lim
    have a : 3≤finrank F (K (C i)) := cr i
    have b : 2≤finrank F (K (Q j)) := qr j
    obtain ⟨x,nx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0<finrank F ↥(K (C i)⊓K (Q j)))
    have nz : x.val≠0 := fun e => nx (Subtype.ext e)
    have non : (v x.val:P)≠0 := fun h => nz (inj ((Subtype.ext h).trans (map_zero v).symm))
    have left := (DivisorAmbient.membership (C i) (by rw [wc]; decide) _ non).mp x.property.1
    have right := (DivisorAmbient.membership (Q j) (by rw [wq]; decide) _ non).mp x.property.2
    have both := NineQuintics.combine (cq i j) left right
    have eq := factor_eq both (by rw [wt_mul,wc,wq,wt_lift _ (v x.val).property])
    exact ⟨x.val,nz,congrArg Divisor.p eq.symm⟩
  choose x nz value using witness
  have out {i t : Fin 2} (diff : i≠t) (j) : x t j∉K (C i) := by
    intro hit
    have non : (v (x t j):P)≠0 := (value t j) ▸ mul_ne_zero (C t).nz (Q j).nz
    have part := (DivisorAmbient.membership (C i) (by rw [wc]; decide) _ non).mp hit
    have eq : lift (v (x t j):P) 8 non=mulD (C t) (Q j) := same_weight (value t j) (by rw [wt_lift _ (v _).property,wt_mul,wc,wq])
    rw [eq] at part
    have no := both_zero (apart_product (cs diff) (cq i j)) (factor_self _) part
    rw [wc] at no; omega
  have different : (Q 0).p≠(Q 1).p := by
    intro h
    have eq := same_weight h ((wq 0).trans (wq 1).symm)
    have no := both_zero (qs (by decide : (0:Fin 2)≠1)) (factor_self (Q 0)) (show factor (Q 0) (Q 1) by rw [eq]; exact factor_self _)
    rw [wq] at no; omega
  let u := (Q 0).p+(Q 1).p
  have nzU : u≠0 := by
    intro h
    change (Q 0).p+(Q 1).p=0 at h
    apply different
    calc
      (Q 0).p=(Q 0).p+((Q 1).p+(Q 1).p) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _=(Q 1).p := by rw [←add_assoc,h,zero_add]
  have degU : u∈D 5 := by
    apply memD.mpr
    apply (natDegree_add_le ..).trans (max_le _ _)
    all_goals have a := wq 0; have b := wq 1; unfold wt at a b; omega
  let z := lift u 5 nzU
  have wz : wt z=5 := wt_lift _ degU
  have divide {i t : Fin 2} (diff : i≠t) : factor (C i) z := by
    let y := x t 0+x t 1
    have hit := sum_inside (K (C i)) (cr i) (out diff 0) (out diff 1)
    have poly : (v y:P)=(C t).p*u := by
      change ((v (x t 0+x t 1)):P)=_
      rw [map_add,Submodule.coe_add,value,value,mul_add]
    have non : (v y:P)≠0 := poly ▸ mul_ne_zero (C t).nz nzU
    have divides := (DivisorAmbient.membership (C i) (by rw [wc]; decide) (v y) non).mp hit
    have eq : lift (v y:P) 8 non=mulD (C t) z := same_weight poly (by rw [wt_lift _ (v _).property,wt_mul,wc,wz])
    rw [eq] at divides
    exact cancel (cs diff) divides
  have bound := factor_wt (NineQuintics.combine (cs (by decide : (0:Fin 2)≠1))
    (divide (by decide : (0:Fin 2)≠1)) (divide (by decide : (1:Fin 2)≠0)))
  rw [wt_mul,wc,wc,wz] at bound
  omega

#print axioms obstruction
end
end TwoCubicQuintics

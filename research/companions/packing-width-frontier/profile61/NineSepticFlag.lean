import TwoPlanesOutside
import DivisorIncidence

namespace NineSepticFlag
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
attribute [local instance] Classical.propDecidable
abbrev V := Fin 4→F
variable (v : V→ₗ[F] D 7)
abbrev K (a : Divisor) := (multiples 7 a).comap v

private theorem away {z r : Divisor} (one : wt r=1) (no : ¬factor r z) : Apart z r := by
  apply apart_of_zero
  have h := meet_right z r
  have cap := factor_wt h
  by_contra nz
  have eq := factor_eq h (by omega)
  have d := meet_left z r
  rw [eq] at d
  exact no d

private theorem rational_sep : Pairwise fun i j=>Apart (R i) (R j) := by
  intro i j ne
  apply away (wR j)
  intro hit
  have eq := factor_eq hit ((wR j).trans (wR i).symm)
  have dig (k : ℕ) : digit (rational j) k=digit (rational i) k := by
    rw [←coeff_val,←coeff_val]
    exact congrArg (fun d : Divisor=>d.p.coeff k) eq
  have uniq : ∀ x y : Fin 3,digit (rational x) 0=digit (rational y) 0 →
      digit (rational x) 1=digit (rational y) 1 → x=y := by decide
  exact ne (uniq j i (dig 0) (dig 1)).symm

private theorem big (j : Fin 3) : 3≤finrank F (K v (R j)) := by
  let M := multiples 7 (R j)
  let L := M.mkQ.comp v
  have exactKer : ker L=K v (R j) := by
    ext x
    change M.mkQ (v x)=0 ↔ v x∈M
    exact Submodule.Quotient.mk_eq_zero M
  have rank := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,exactKer] at rank
  have small := Submodule.finrank_le (range L)
  have dim := M.finrank_quotient_add_finrank
  have base : finrank F M=7 := by
    change finrank F (multiples 7 (R j))=7
    rw [DivisorAmbient.rank _ (by rw [wR]; decide),wR]
  rw [base,dimD] at dim
  change finrank F (range L)≤finrank F (D 7⧸M) at small
  omega

private theorem thin {q : Divisor} (wq : wt q=5) {i j : Fin 3} (ne : i≠j)
    (free : ∀ t,¬factor (R t) q) (inj : Function.Injective v)
    (c1 : K v q≤K v (R i)) (c2 : K v q≤K v (R j)) : finrank F (K v q)≤1 := by
  let Dv := mulD q (mulD (R i) (R j))
  have weight : wt Dv=7 := by simp [Dv,wt_mul,wq]
  have le : (K v q).map v≤multiples 7 Dv := by
    rintro y ⟨x,hx,rfl⟩
    by_cases z : (v x:P)=0
    · have h : v x=0 := Subtype.ext z
      rw [h]; exact Submodule.zero_mem _
    apply (DivisorAmbient.membership Dv weight.le (v x) z).mpr
    have a := (DivisorAmbient.membership q (by omega) (v x) z).mp hx
    have b := (DivisorAmbient.membership (R i) (by rw [wR]; decide) (v x) z).mp (c1 hx)
    have c := (DivisorAmbient.membership (R j) (by rw [wR]; decide) (v x) z).mp (c2 hx)
    exact combine (apart_product (away (wR i) (free i)) (away (wR j) (free j))) a (combine (rational_sep ne) b c)
  have dim := (Submodule.equivMapOfInjective v inj (K v q)).finrank_eq
  have cap := Submodule.finrank_mono le
  rw [DivisorAmbient.rank _ weight.le,weight] at cap
  omega

private theorem outside (t : Fin 3) : Fintype.card {x : V // x∉K v (R t)} ≤ 8 := by
  classical
  let H := K v (R t)
  have card : Fintype.card ↥H=2^finrank F H := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      Fintype.card_congr (Module.finBasis F H).equivFun.toEquiv
  change Fintype.card {x : V // x∉H}≤8
  rw [Fintype.card_subtype_compl,card]
  have space : Fintype.card V=16 := by decide
  rw [space]
  have low := Nat.pow_le_pow_right (by decide : 0<2) (big v t)
  change 2^3≤2^finrank F H at low
  omega

/-- Nine pairwise disjoint septic divisors leave no room for a quintic plane
in a four-dimensional space of binary septics. -/
theorem exclude (inj : Function.Injective v) (q : Divisor) (s : Fin 9→Divisor)
    (wq : wt q=5) (ws : ∀ i,wt (s i)=7) (ss : Pairwise fun i j=>Apart (s i) (s j))
    (sq : ∀ i,Apart (s i) q) (dq : 2≤finrank F (K v q))
    (ds : ∀ i,1≤finrank F (K v (s i))) : False := by
  classical
  let H t := K v (R t)
  have pick (i : Fin 9) : ∃ x : V,x∈K v (s i) ∧ x≠0 := by
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (ds i)
    exact ⟨x.val,x.property,fun h=>nz (Subtype.ext h)⟩
  choose f mem non using pick
  have live (i : Fin 9) : (v (f i) : P)≠0 := fun h=>non i (inj ((Subtype.ext h).trans (map_zero v).symm))
  have atSite (i : Fin 9) (t : Fin 3) (yes : f i∈H t) : factor (R t) (s i) := by
    have h := (DivisorAmbient.membership _ (ws i).le (v (f i)) (live i)).mp (mem i)
    have sum := factor_eq h ((ws i).trans (wt_lift (live i) (v (f i)).property).symm)
    rw [sum]
    exact (DivisorAmbient.membership _ (by rw [wR]; decide) _ (live i)).mp yes
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    have both : f i∈K v (s i)⊓K v (s j) := ⟨mem i,eq ▸ mem j⟩
    rw [DivisorIncidence.incompatible v inj (ss ne) (ws i).le (ws j).le (by rw [ws,ws]; decide),Submodule.mem_bot] at both
    exact non i both
  have miss (i) : f i∉K v q := by
    intro h
    have both : f i∈K v (s i)⊓K v q := ⟨mem i,h⟩
    rw [DivisorIncidence.incompatible v inj (sq i) (ws i).le (by rw [wq]; decide) (by rw [ws,wq]; decide),Submodule.mem_bot] at both
    exact non i both
  have free (t : Fin 3) : ¬factor (R t) q := by
    intro fac
    let g (i : Fin 9) : {x : V // x∉H t} := ⟨f i,fun h=>Nat.ne_of_gt
      (show 0<wt (R t) by simp) (both_zero (sq i) (atSite i t h) fac)⟩
    have cnt := Fintype.card_le_of_injective g (fun i j e=>fi (congrArg Subtype.val e))
    have cap := outside v t
    change Fintype.card {x : V // x∉H t}≤8 at cap
    rw [Fintype.card_fin] at cnt
    omega
  have inside (t : Fin 3) : K v q≤H t := by
    let T := (Finset.univ : Finset (Fin 9)).filter fun i=>f i∈H t
    let B := (Finset.univ : Finset (Fin 9)).filter fun i=>f i∉H t
    have one : T.card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact Nat.ne_of_gt (show 0<wt (R t) by simp) (both_zero (ss ne)
        (atSite i t (Finset.mem_filter.mp hi).2) (atSite j t (Finset.mem_filter.mp hj).2))
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 9))) (p:=fun i=>f i∈H t)
    change T.card+B.card=_ at split
    rw [Finset.card_univ,Fintype.card_fin] at split
    let g (i : B) : {x : V // x∉H t} := ⟨f i.val,(Finset.mem_filter.mp i.property).2⟩
    have gi : Function.Injective g := fun i j h=>Subtype.ext (fi (congrArg Subtype.val h))
    have target : Fintype.card {x : V // x∉H t}≤Fintype.card ↥B := by
      rw [Fintype.card_coe]
      exact (outside v t).trans (by omega)
    have sur := (Fintype.bijective_iff_injective_and_card _).mpr ⟨gi,Nat.le_antisymm (Fintype.card_le_of_injective g gi) target⟩
    intro x hx
    by_contra bad
    obtain ⟨j,e⟩ := sur.2 ⟨x,bad⟩
    have eq : f j.val=x := congrArg Subtype.val e
    exact miss j.val (eq ▸ hx)
  have lim := thin v wq (i:=0) (j:=1) (by decide) free inj (inside 0) (inside 1)
  omega

#print axioms exclude
end
end NineSepticFlag

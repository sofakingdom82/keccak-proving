import TwoPlanesOutside
import DivisorIncidence

namespace FourteenSepticLines
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
attribute [local instance] Classical.propDecidable
abbrev V := Fin 4→F
variable (v : V→ₗ[F] D 8)
abbrev K (a : Divisor) := (multiples 8 a).comap v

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
  let M := multiples 8 (R j)
  let L := M.mkQ.comp v
  have exactKer : ker L=K v (R j) := by
    ext x
    change M.mkQ (v x)=0 ↔ v x∈M
    exact Submodule.Quotient.mk_eq_zero M
  have rank := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,exactKer] at rank
  have small := Submodule.finrank_le (range L)
  have dim := M.finrank_quotient_add_finrank
  have base : finrank F M=8 := by
    change finrank F (multiples 8 (R j))=8
    rw [DivisorAmbient.rank _ (by rw [wR]; decide),wR]
  rw [base,dimD] at dim
  change finrank F (range L)≤finrank F (D 8⧸M) at small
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

/-- Fourteen disjoint septic divisors cannot all have nonzero multiples in
a four-dimensional family of binary octics. Each rational point needs five
extra linear factors, and a septic multiple of weight eight supplies only one. -/
theorem exclude (inj : Function.Injective v) (s : Fin 14→Divisor)
    (ws : ∀ i,wt (s i)=7) (ss : Pairwise fun i j=>Apart (s i) (s j))
    (ds : ∀ i,1≤finrank F (K v (s i))) : False := by
  classical
  let H t := K v (R t)
  have pick (i : Fin 14) : ∃ x : V,x∈K v (s i) ∧ x≠0 := by
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (ds i)
    exact ⟨x.val,x.property,fun h=>nz (Subtype.ext h)⟩
  choose f mem non using pick
  have live (i : Fin 14) : (v (f i) : P)≠0 := fun h=>non i (inj ((Subtype.ext h).trans (map_zero v).symm))
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    have both : f i∈K v (s i)⊓K v (s j) := ⟨mem i,eq ▸ mem j⟩
    rw [DivisorIncidence.incompatible v inj (ss ne) (by rw [ws]; decide) (by rw [ws]; decide) (by rw [ws,ws]; decide),Submodule.mem_bot] at both
    exact non i both
  let T (t : Fin 3) := (Finset.univ : Finset (Fin 14)).filter fun i=>f i∈H t
  let U (t : Fin 3) := (T t).filter fun i=>¬factor (R t) (s i)
  have enough (t : Fin 3) : 5≤Fintype.card ↥(U t) := by
    let B := (Finset.univ : Finset (Fin 14)).filter fun i=>f i∉H t
    let O (i : B) : {x : V // x∉H t} := ⟨f i.val,(Finset.mem_filter.mp i.property).2⟩
    have cap := (Fintype.card_le_of_injective O
      (fun i j h=>Subtype.ext (fi (congrArg Subtype.val h)))).trans (outside v t)
    rw [Fintype.card_coe] at cap
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 14))) (p:=fun i=>f i∈H t)
    change (T t).card+B.card=_ at split
    rw [Finset.card_univ,Fintype.card_fin] at split
    let A := (T t).filter fun i=>factor (R t) (s i)
    have one : A.card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact Nat.ne_of_gt (show 0<wt (R t) by simp)
        (both_zero (ss ne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    have cut := Finset.card_filter_add_card_filter_not (s:=T t) (p:=fun i=>factor (R t) (s i))
    change A.card+(U t).card=(T t).card at cut
    rw [Fintype.card_coe]
    omega
  let ix (t : Fin 3) := (Fin.castLEEmb (enough t)).trans (Fintype.equivFin ↥(U t)).symm.toEmbedding
  let send (a : Fin 3 × Fin 5) := (ix a.1 a.2).val
  have exclusive {i : Fin 14} {t u : Fin 3} (ht : i∈U t) (hu : i∈U u) : t=u := by
    by_contra ne
    obtain ⟨mt,ft⟩ := Finset.mem_filter.mp ht
    obtain ⟨mu,fu⟩ := Finset.mem_filter.mp hu
    have d := (DivisorAmbient.membership (s i) (by rw [ws]; decide) _ (live i)).mp (mem i)
    have r (j : Fin 3) (h : i∈T j) := (DivisorAmbient.membership (R j) (by rw [wR]; decide) _ (live i)).mp (Finset.mem_filter.mp h).2
    have join := combine (apart_product (away (wR t) ft) (away (wR u) fu)) d
      (combine (rational_sep ne) (r t mt) (r u mu))
    have high := factor_wt join
    rw [wt_mul,wt_mul,ws,wR,wR,wt_lift (live i) (v (f i)).property] at high
    omega
  have injSend : Function.Injective send := by
    rintro ⟨t,i⟩ ⟨u,j⟩ eq
    change (ix t i).val=(ix u j).val at eq
    have tu := exclusive (ix t i).property (eq ▸ (ix u j).property)
    subst u
    have ij := (ix t).injective (Subtype.ext eq)
    subst j; rfl
  have cap := Fintype.card_le_of_injective send injSend
  simp at cap

#print axioms exclude
end
end FourteenSepticLines

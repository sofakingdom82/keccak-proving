import AffineFlagCount
import DivisorIncidence

namespace QuinticRationalFreedom
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
abbrev V := Fin 4→F

/-- When all septic words avoid a rational point lying on a quintic, their
number and the disjoint quintic planes exceed the size of its nonzero half. -/
theorem free {a b : ℕ} (v : V→ₗ[F] D 7) (inj : Function.Injective v)
    (q : Fin a→Divisor) (s : Fin b→Divisor) (nonempty : 0<b) (excess : 8<b+2*(a-1))
    (wq : ∀ i,wt (q i)=5) (ws : ∀ i,wt (s i)=7)
    (qq : Pairwise fun i j=>Apart (q i) (q j)) (ss : Pairwise fun i j=>Apart (s i) (s j))
    (sq : ∀ i j,Apart (s i) (q j))
    (dq : ∀ i,2≤finrank F (DivisorIncidence.K v (q i)))
    (ds : ∀ i,1≤finrank F (DivisorIncidence.K v (s i))) :
    ∀ j t,¬factor (R t) (q j) := by
  classical
  intro j t h
  let Q i := DivisorIncidence.K v (q i)
  let S i := DivisorIncidence.K v (s i)
  have pick (i : Fin b) : ∃ x : V,x∈S i ∧ x≠0 := by
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (ds i)
    exact ⟨x.val,x.property,fun h=>nz (Subtype.ext h)⟩
  choose f mem non using pick
  have live (i) : (v (f i) : P)≠0 := fun e=>non i (inj ((Subtype.ext e).trans (map_zero v).symm))
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    have both : f i∈DivisorIncidence.K v (s i)⊓DivisorIncidence.K v (s j) := ⟨mem i,eq ▸ mem j⟩
    rw [DivisorIncidence.incompatible v inj (ss ne) (ws i).le (ws j).le (by rw [ws,ws]; decide),Submodule.mem_bot] at both
    exact non i both
  have miss (i j) : f i∉Q j := by
    intro it
    have both : f i∈DivisorIncidence.K v (s i)⊓DivisorIncidence.K v (q j) := ⟨mem i,it⟩
    rw [DivisorIncidence.incompatible v inj (sq i j) (ws i).le (by rw [wq]; decide) (by rw [ws,wq]; decide),Submodule.mem_bot] at both
    exact non i both
  have dis : Pairwise fun i j=>Q i⊓Q j=⊥ := fun i j ne=>
    DivisorIncidence.incompatible v inj (qq ne) (by rw [wq]; decide) (by rw [wq]; decide) (by rw [wq,wq]; decide)
  have spans : Pairwise fun i j=>Q i⊔Q j=⊤ := by
    intro i j ne
    apply Submodule.eq_top_of_finrank_eq
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (Q i) (Q j)
    rw [dis ne,finrank_bot,add_zero] at dim
    have a : 2≤finrank F (Q i) := dq i
    have b : 2≤finrank F (Q j) := dq j
    have le := Submodule.finrank_le (Q i⊔Q j)
    rw [finrank_fin_fun] at le ⊢
    omega
  let M := multiples 7 (R t)
  have dim := M.finrank_quotient_add_finrank
  have d : finrank F M=7 := DivisorAmbient.rank _ (by rw [wR]; decide) |>.trans (by rw [wR])
  rw [d,dimD] at dim
  let e := LinearEquiv.ofFinrankEq (D 7⧸M) F (R:=F) (by rw [Module.finrank_self]; omega)
  let top := e.toLinearMap.comp (M.mkQ.comp v)
  have out (i) : top (f i)≠0 := by
    intro z
    have inside := (Submodule.Quotient.mk_eq_zero M).mp (e.map_eq_zero_iff.mp z)
    have target := (DivisorAmbient.membership _ (ws i).le _ (live i)).mp (mem i)
    have same := factor_eq target ((ws i).trans (wt_lift (live i) (v (f i)).property).symm)
    have atR := (DivisorAmbient.membership (R t) (by rw [wR]; decide) _ (live i)).mp inside
    rw [←same] at atR
    exact Nat.ne_of_gt (show 0<wt (R t) by simp) (both_zero (sq i j) atR h)
  have bound := AffineFlagCount.count f fi top out nonempty Q dq spans (fun _=>dis) miss
  omega

#print axioms free
end
end QuinticRationalFreedom

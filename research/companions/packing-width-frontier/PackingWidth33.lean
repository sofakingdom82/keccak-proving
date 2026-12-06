/-
Binary polynomial packings at 33 channels. sofakingdom82 and Codex, December 2026.

Width53.exact33 proves that 33 channels fit exactly when the input width is at
least 54. StrictSeven.bound proves 7k ≤ 4d + 18 for every k ≥ 30. Equality
holds at (30,48). At 37 channels this implies d ≥ 61.

This extends the PackingWidth companion in this directory. PR 34 supplies the
upper witness. The degree-nine place catalogues in PR 58 and PR 61 are prior
computational work in the linked CRT construction. The algebraic exclusion
below addresses the unrestricted binary linear packing by reducing its readers
to exceptional septic and nonic factors. The quadratic–septic obstruction
adapts the kernel lifting argument of PR 93 and uses its checked field bound.

The contributor directed the research. Codex developed and formalized the
exceptional-region classification, block census and residue argument.
https://github.com/MuncleUscles/keccak-proving/pull/34
https://github.com/MuncleUscles/keccak-proving/pull/58
https://github.com/MuncleUscles/keccak-proving/pull/61
https://github.com/MuncleUscles/keccak-proving/pull/93
-/
import PackingWidth
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ProductSupport
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
abbrev V := Fin 5 → F
def unit (i : Fin 5) : V := fun j => if i=j then 1 else 0

theorem sum_unit (x : V) : ∑ i,x i • unit i=x := by
  funext j
  simp [unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem unit_coords (x : V) {i j : Fin 5} (diff : i≠j)
    (rest : ∀ t,t≠i → t≠j → x t=0) : x=x i • unit i+x j • unit j := by
  funext t
  by_cases it : i=t
  · subst t; simp [unit,Ne.symm diff]
  by_cases jt : j=t
  · subst t; simp [unit,diff]
  simp [unit,it,jt,rest t (Ne.symm it) (Ne.symm jt)]

def Relation {A : Type} [CommRing A] (u : Fin 5→A) (a : Fin 5) := ∀ i j, i≠j →
  u i*u j=0 ∨ u i*u j=u a*u i ∨ u i*u j=u a*u j ∨ u i*u j=u a*(u i+u j)

/-- The kernel-lifting step of PR 93 needs only a cancellable anchor.
    The other basis vectors may be zero divisors. -/
theorem relation {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    (dim : finrank F A=9) (E : V→ₗ[F] A) (D : A→ₗ[F] V)
    (law : ∀ x y,D (E x*E y)=x*y) (a : Fin 5)
    (cancel : Function.Injective (fun z : A => E (unit a)*z)) :
    Relation (fun i => E (unit i)) a := by
  classical
  let u := fun i => E (unit i)
  have ei : Function.Injective E := by
    intro x y eq
    simpa using (law x 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y 1))
  have ds : Function.Surjective D := fun x => ⟨E x*E 1,by simpa using law x 1⟩
  let bit : V→ₗ[F] F := LinearMap.proj a
  let H := ker bit
  have bs : Function.Surjective bit := by intro z; exact ⟨fun _ => z,rfl⟩
  have dh := bit.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr bs,finrank_top,finrank_self,finrank_fin_fun] at dh
  have dd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ds,finrank_top,finrank_fin_fun,dim] at dd
  let mult := (Algebra.lmul F A (u a)).comp (E.comp H.subtype)
  have mk (x : H) : mult x∈ker D := by
    rw [LinearMap.mem_ker]
    change D (E (unit a)*E x.val)=0
    rw [law]
    funext t
    have zero : x.val a=0 := x.property
    by_cases eq : a=t
    · subst t; simp [unit,zero]
    · simp [unit,eq]
  let into := mult.codRestrict (ker D) mk
  have inject : Function.Injective into := by
    intro x y h
    exact Subtype.ext (ei (cancel (congrArg Subtype.val h)))
  have dims : finrank F H=finrank F (ker D) := by change finrank F (ker bit)=_; omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inject
  have lift (i j : Fin 5) (diff : i≠j) : ∃ w : V,u a*E w=u i*u j := by
    have zero : u i*u j∈ker D := by
      change D (E (unit i)*E (unit j))=0
      rw [law]; funext t
      by_cases eq : i=t
      · subst t; simp [unit,Ne.symm diff]
      · simp [unit,eq]
    obtain ⟨w,h⟩ := onto ⟨_,zero⟩
    exact ⟨w.val,congrArg Subtype.val h⟩
  intro i j diff
  obtain ⟨w,hw⟩ := lift i j diff
  have sparse (t) (ti : t≠i) (tj : t≠j) : w t=0 := by
    obtain ⟨v,hv⟩ := lift j t tj.symm
    have eq : E w*u t=u i*E v := by
      apply cancel
      change u a*(E w*u t)=u a*(u i*E v)
      calc u a*(E w*u t)=(u a*E w)*u t := (mul_assoc ..).symm
        _ = u i*(u j*u t) := by rw [hw,mul_assoc]
        _ = u a*(u i*E v) := by rw [←hv,mul_left_comm]
    have x := congrFun (congrArg D eq) t
    change D (E w*E (unit t)) t=D (E (unit i)*E v) t at x
    simpa [law,unit,Ne.symm ti] using x
  have rep := congrArg E (unit_coords w diff sparse)
  rw [map_add,map_smul,map_smul] at rep
  have bits : ∀ x : F,x=0 ∨ x=1 := by decide
  rw [←hw,rep]
  rcases bits (w i) with hi|hi <;> rcases bits (w j) with hj|hj <;> simp [hi,hj,u]

end
end ProductSupport

namespace ProjectionBound
noncomputable section
open Module LinearMap ProductSupport
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem three (a b c : K) : ∃ S : Submodule F K,
    finrank F S≤3 ∧ a∈S ∧ b∈S ∧ c∈S := by
  let L : (Fin 3→F) →ₗ[F] K := (LinearMap.proj 0).smulRight a+
    (LinearMap.proj 1).smulRight b+(LinearMap.proj 2).smulRight c
  refine ⟨range L,?_,?_,?_,?_⟩
  · simpa only [finrank_fin_fun] using LinearMap.finrank_range_le L
  · exact ⟨![1,0,0],by simp [L]⟩
  · exact ⟨![0,1,0],by simp [L]⟩
  · exact ⟨![0,0,1],by simp [L]⟩

theorem exceptional {p : Fin 5→K} {a i : Fin 5} (rel : Relation p a)
    (nz : p i≠0) (diff : p i≠p a) {t : Fin 5} (ne : i≠t)
    (tz : p t≠0) (ta : p t≠p a) : (p i-p a)*p t=p a*p i := by
  rcases rel i t ne with zero|left|right|both
  · exact ((mul_ne_zero nz tz) zero).elim
  · rw [mul_comm (p a) (p i)] at left
    exact (ta (mul_left_cancel₀ nz left)).elim
  · exact (diff (mul_right_cancel₀ tz right)).elim
  · calc (p i-p a)*p t=p i*p t-p a*p t := sub_mul .. 
      _ = p a*p i := by rw [both,mul_add]; ring

theorem three_values (p : Fin 5→K) (a : Fin 5) (rel : Relation p a) :
    ∃ x y,∀ i,p i=0 ∨ p i=p a ∨ p i=x ∨ p i=y := by
  classical
  by_cases pure : ∀ i,p i=0 ∨ p i=p a
  · exact ⟨0,0,fun i => (pure i).elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  push_neg at pure
  obtain ⟨i,nz,diff⟩ := pure
  by_cases extra : ∃ j,j≠i ∧ p j≠0 ∧ p j≠p a
  · obtain ⟨j,ji,jz,ja⟩ := extra
    refine ⟨p i,p j,?_⟩
    intro t
    by_cases z : p t=0
    · exact Or.inl z
    by_cases eq : p t=p a
    · exact Or.inr (Or.inl eq)
    by_cases same : t=i
    · exact Or.inr (Or.inr (Or.inl (congrArg p same)))
    have left := exceptional rel nz diff (Ne.symm same) z eq
    have right := exceptional rel nz diff (Ne.symm ji) jz ja
    exact Or.inr (Or.inr (Or.inr (mul_left_cancel₀ (sub_ne_zero.mpr diff) (left.trans right.symm))))
  · refine ⟨p i,p i,?_⟩
    intro t
    by_cases z : p t=0
    · exact Or.inl z
    by_cases eq : p t=p a
    · exact Or.inr (Or.inl eq)
    have same : t=i := by by_contra ne; exact extra ⟨t,ne,z,eq⟩
    exact Or.inr (Or.inr (Or.inl (congrArg p same)))

theorem bound (E : V→ₗ[F] K) (a : Fin 5) (rel : Relation (fun i => E (unit i)) a) :
    finrank F (range E)≤3 := by
  obtain ⟨b,c,values⟩ := three_values (fun i => E (unit i)) a rel
  obtain ⟨S,rank,ha,hb,hc⟩ := three (E (unit a)) b c
  have sub : range E≤S := by
    rintro x ⟨v,rfl⟩
    rw [←sum_unit v,map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul]
    apply S.smul_mem
    rcases values i with h|h|h|h
    · exact h ▸ S.zero_mem
    · exact h ▸ ha
    · exact h ▸ hb
    · exact h ▸ hc
  exact (Submodule.finrank_mono sub).trans rank

end
end ProjectionBound

namespace QuadraticPair
noncomputable section
open Module LinearMap ProductSupport
variable {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
  [FiniteDimensional F K] [FiniteDimensional F L]
variable (E : V→ₗ[F] K×L) (D : (K×L)→ₗ[F] V)
variable (law : ∀ x y,D (E x*E y)=x*y)
abbrev right := (LinearMap.snd F K L).comp E
abbrev left := (LinearMap.fst F K L).comp E

include E D law in
theorem left_only (dk : finrank F K=2) : finrank F (ker (right E))≤1 := by
  classical
  let S := ker (right E)
  let e := (left E).comp S.subtype
  have ei : Function.Injective E := by
    intro x y eq
    simpa using (law x 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y 1))
  have second (x : S) : (E x.val).2=0 := x.property
  have inj : Function.Injective e := by
    intro x y eq
    exact Subtype.ext (ei (Prod.ext eq ((second x).trans (second y).symm)))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  change finrank F S≤1
  by_contra! big
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F S=finrank F K)).mp inj
  obtain ⟨x,one⟩ := onto 1
  have nonzero : x.val≠0 := by
    intro z
    have eq : x=0 := Subtype.ext z
    rw [eq,map_zero] at one
    exact zero_ne_one one
  have existsI : ∃ i,x.val i≠0 := by
    by_contra! vanish
    exact nonzero (funext vanish)
  obtain ⟨i,bit⟩ := existsI
  let b : S→ₗ[F] F := (LinearMap.proj i).comp S.subtype
  have binj : Function.Injective b := by
    intro y z eq
    by_contra ne
    let w := y-z
    have bn : b w=0 := by change b (y-z)=0; rw [map_sub,eq,sub_self]
    have nz : e w≠0 := fun ew => sub_ne_zero.mpr ne (inj (ew.trans (map_zero e).symm))
    obtain ⟨v,hv⟩ := onto ((e w)⁻¹)
    have prod : E w.val*E v.val=E x.val*E x.val := by
      apply Prod.ext
      · change e w*e v=e x*e x
        rw [hv,one,mul_inv_cancel₀ nz,one_mul]
      · change (E w.val).2*(E v.val).2=(E x.val).2*(E x.val).2
        rw [second w,second x,zero_mul,zero_mul]
    have h := congrFun (congrArg D prod) i
    rw [law,law] at h
    change b w*b v=x.val i*x.val i at h
    rw [bn,zero_mul] at h
    exact (mul_ne_zero bit bit) h.symm
  have impossible := LinearMap.finrank_le_finrank_of_injective binj
  rw [finrank_self] at impossible
  omega

theorem two_units (S : Submodule F V) {i j : Fin 5} (diff : i≠j)
    (hi : unit i∈S) (hj : unit j∈S) : 2≤finrank F S := by
  let l : (Fin 2→F) →ₗ[F] S := (LinearMap.proj 0).smulRight (⟨unit i,hi⟩ : S)+
    (LinearMap.proj 1).smulRight (⟨unit j,hj⟩ : S)
  have inj : Function.Injective l := by
    intro x y eq
    have xi := congrFun (congrArg Subtype.val eq) i
    have xj := congrFun (congrArg Subtype.val eq) j
    change x 0*unit i i+x 1*unit j i=y 0*unit i i+y 1*unit j i at xi
    change x 0*unit i j+x 1*unit j j=y 0*unit i j+y 1*unit j j at xj
    simp [unit,diff,Ne.symm diff] at xi xj
    funext n; fin_cases n <;> assumption
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

include E D law in
theorem only_one (dk : finrank F K=2) {i j : Fin 5}
    (h : (E (unit i)).2=0) (h' : (E (unit j)).2=0) : i=j := by
  by_contra diff
  have small := left_only E D law dk
  have large := two_units (ker (right E)) diff h h'
  omega

def zeroCons : (Fin 4→F)→ₗ[F] V where
  toFun := Fin.cons (α:=fun _ : Fin 5 => F) 0
  map_add' x y := by funext j; cases j using Fin.cases <;> simp [Fin.cons]
  map_smul' t x := by funext j; cases j using Fin.cases <;> simp [Fin.cons]

def pick {α β : Type} (s : α→β) : (β→F) →ₗ[F] (α→F) := LinearMap.pi fun i => LinearMap.proj (s i)

def ForbidFour (L : Type) [Field L] [Algebra F L] := ∀ (e : (Fin 4→F)→ₗ[F] L)
  (p : L→ₗ[F] (Fin 4→F)), (∀ x y,p (e x*e y)=x*y) → False

include E D law in
theorem separate (dk : finrank F K=2) (obstruction : ForbidFour L)
    (singular : ∀ i,(E (unit i)).1=0 ∨ (E (unit i)).2=0) : False := by
  classical
  have missing : ∃ a,∀ j,j≠a → (E (unit j)).1=0 := by
    by_cases any : ∃ i,(E (unit i)).2=0
    · obtain ⟨i,hi⟩ := any
      exact ⟨i,fun j ne => (singular j).resolve_right (fun h => ne (only_one E D law dk h hi))⟩
    · exact ⟨0,fun j _ => (singular j).resolve_right (fun h => any ⟨j,h⟩)⟩
  obtain ⟨i,away⟩ := missing
  let s := Equiv.swap i 0
  let ins := (pick s).comp zeroCons
  let take := pick (fun j : Fin 4 => s.symm j.succ)
  have zer (v) : ins v i=0 := by change Fin.cons (α:=fun _ : Fin 5 => F) 0 v (s i)=0; simp [s]
  have keep (v) (j : Fin 4) : ins v (s.symm j.succ)=v j := by
    change Fin.cons (α:=fun _ : Fin 5 => F) 0 v (s (s.symm j.succ))=_
    rw [s.apply_symm_apply]; rfl
  have vanish (v) : (left E) (ins v)=0 := by
    rw [←sum_unit (ins v),map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    by_cases eq : j=i
    · subst j; rw [zer,zero_smul]
    · change ins v j • (E (unit j)).1=0
      rw [away j eq,smul_zero]
  let e := (right E).comp ins
  let p := take.comp (D.comp (LinearMap.inr F K L))
  apply obstruction e p
  intro v w
  funext j
  have prod : (0,e v*e w)=E (ins v)*E (ins w) := by
    apply Prod.ext
    · change 0=left E (ins v)*left E (ins w)
      rw [vanish,zero_mul]
    · rfl
  have h := congrFun (law (ins v) (ins w)) (s.symm j.succ)
  change D (0,e v*e w) (s.symm j.succ)=v j*w j
  rw [prod]
  simpa only [Pi.mul_apply,keep] using h

include E D law in
/-- A degree-two factor cannot supplement a seven-dimensional field that excludes four channels. -/
theorem no_five (dk : finrank F K=2) (dl : finrank F L=7) (obstruction : ForbidFour L) : False := by
  classical
  by_cases anchor : ∃ i,(E (unit i)).1≠0 ∧ (E (unit i)).2≠0
  · obtain ⟨i,il,ir⟩ := anchor
    have can : Function.Injective (fun z : K×L => E (unit i)*z) := by
      intro a b eq
      exact Prod.ext (mul_left_cancel₀ il (congrArg Prod.fst eq)) (mul_left_cancel₀ ir (congrArg Prod.snd eq))
    have total : finrank F (K×L)=9 := by rw [finrank_prod,dk,dl]
    have both := relation total E D law i can
    have proj : Relation (fun j => right E (unit j)) i := by
      intro a b ab
      rcases both a b ab with h|h|h|h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (Or.inl (congrArg Prod.snd h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd h)))
    have small := ProjectionBound.bound (right E) i proj
    have bound := left_only E D law dk
    have dims := (right E).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at dims
    omega
  · apply separate E D law dk obstruction
    intro i
    by_cases z : (E (unit i)).1=0
    · exact Or.inl z
    · exact Or.inr (by by_contra nz; exact anchor ⟨i,z,nz⟩)

end
end QuadraticPair

namespace QuadraticSeptic
noncomputable section
open Module LinearMap Polynomial ProductSupport
abbrev P := Polynomial F

theorem mk_remainder (g q : P) (hg : g.Monic) : AdjoinRoot.mk g (q %ₘ g)=AdjoinRoot.mk g q := by
  simpa only [←AdjoinRoot.modByMonicHom_mk hg] using
    AdjoinRoot.mk_leftInverse hg (AdjoinRoot.mk g q)

theorem septic_four (g : P) (hg : g.Monic) (dg : g.natDegree=7)
    [ig : Fact (Irreducible g)] : QuadraticPair.ForbidFour (AdjoinRoot g) := by
  intro E D law
  let e := (AdjoinRoot.modByMonicHom hg).comp E
  let d := D.comp (AdjoinRoot.mkₐ g).toLinearMap
  have size := B_b8be82b2c874352f514578e03c52ec7bc2234bd5538b94117ead6090604a537c.FieldPacking.result.2
    4 (by decide) g hg ig.out e d (fun x y => e.map_add x y)
    (fun x y i => congrFun (d.map_add x y) i) (by
      intro x y i
      change D (AdjoinRoot.mk g ((e x*e y) %ₘ g)) i = _
      rw [mk_remainder _ _ hg,map_mul]
      change D (AdjoinRoot.mk g (AdjoinRoot.modByMonicHom hg (E x)) *
        AdjoinRoot.mk g (AdjoinRoot.modByMonicHom hg (E y))) i=_
      rw [AdjoinRoot.mk_leftInverse hg,AdjoinRoot.mk_leftInverse hg,law]
      rfl)
  omega

def crt (a b : P) (cop : IsCoprime a b) : AdjoinRoot (a*b) ≃+* AdjoinRoot a × AdjoinRoot b :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm).trans
    (Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff a b).2 cop))

theorem reducible_nine (a b : P) (ha : a.Monic) (hb : b.Monic) (ia : Irreducible a)
    (ib : Irreducible b) (da : a.natDegree=2) (db : b.natDegree=7)
    (cop : IsCoprime a b) (E : V→ₗ[F] P) (D : P→ₗ[F] V)
    (law : ∀ x y,D ((E x*E y) %ₘ (a*b))=x*y) : False := by
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  letI : FiniteDimensional F (AdjoinRoot a) := ha.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := hb.finite_adjoinRoot
  let t := crt a b cop
  let forward := t.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let back := t.symm.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let e := forward.comp ((AdjoinRoot.mkₐ (a*b)).toLinearMap.comp E)
  let d := D.comp ((AdjoinRoot.modByMonicHom (ha.mul hb)).comp back)
  have dim (q : P) [Fact (Irreducible q)] [FiniteDimensional F (AdjoinRoot q)] :
      finrank F (AdjoinRoot q)=q.natDegree := finrank_quotient_span_eq_natDegree
  apply QuadraticPair.no_five e d _ ((dim a).trans da) ((dim b).trans db) (septic_four b hb db)
  intro x y
  change D (AdjoinRoot.modByMonicHom (ha.mul hb)
    (t.symm (t (AdjoinRoot.mk (a*b) (E x))*t (AdjoinRoot.mk (a*b) (E y)))))=_
  rw [←map_mul,t.symm_apply_apply,←map_mul,AdjoinRoot.modByMonicHom_mk,law]

end
end QuadraticSeptic

namespace NonicGeometry
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts IndependentFrontier
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52)

def Septic (a : Divisor) := wt a=7 ∧ fee c a=4
def Nonic (a : Divisor) := wt a=9 ∧ fee c a=5

def Bounds (w h : ℕ) := 3*w≤5*h+2 ∧ (w=2 → 2≤h) ∧ (w=4 → 3≤h)
theorem bounds (dim : finrank F U=33) (a : Divisor) (le : wt a≤52) : Bounds (wt a) (fee c a) := by
  have den := density_with_slack c a.p a.nz le
  change 3*wt a + 5*finrank F U ≤ 5*fee c a + 3*53+8 at den
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank F (space c a)=finrank F U at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank F (space c a)) (52-wt a+1) at child
  refine ⟨by omega,?_,?_⟩ <;> intro w <;> by_contra! small <;>
    have bound := IndependentFrontier.rate _ _ (by omega) child <;> omega

theorem modular {a b : Divisor} (small : wt a+wt b≤52) :
    fee c (meet a b)+fee c (join a b) ≤ fee c a+fee c b := by
  have w := weight_sum a b
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have bound := codim_anti incl
  have sum := codim_sum (space c a) (space c b)
  rw [←space_join c (by omega : wt a≤52) (by omega : wt b≤52) (by omega)] at sum
  change fee c (meet a b) ≤ _ at bound
  change _ + fee c (join a b) = fee c a + fee c b at sum
  omega

theorem low {w h : ℕ} (limit : w≤10) (bound : Bounds w h) (neg : 5*h<3*w) :
    (w=7 ∧ h=4) ∨ (w=9 ∧ h=5) := by
  obtain ⟨_,_,_⟩ := bound
  interval_cases w <;> omega

theorem overlap_arith {w v x y a b h j : ℕ} (wx : x≤w) (order : w≤v)
    (sums : x+y=w+v) (fees : h+j≤a+b) (bx : Bounds x h) (by' : Bounds y j)
    (small : w=1 ∨ w=3 ∧ a≤2 ∨ w=5 ∧ a≤3 ∨ w=7 ∧ a=4 ∨ w=9 ∧ a=5)
    (big : (v=9 ∧ b=5) ∨ (v=7 ∧ b=4 ∧ (y=9 → j≠5))) :
    (x=0 ∨ x=w) ∧ ((w=7 ∨ w=9) → v=9 → x=w) := by
  obtain ⟨_,_,_⟩ := bx
  obtain ⟨_,_,_⟩ := by'
  rcases small with w|⟨w,ha⟩|⟨w,ha⟩|⟨w,ha⟩|⟨w,ha⟩ <;> subst w <;>
    rcases big with ⟨v,hb⟩|⟨v,hb,no⟩ <;> subst v <;> interval_cases x <;> omega

def Eligible (a : Divisor) := wt a=1 ∨ Three c a ∨ Five c a ∨ Septic c a ∨ Nonic c a

theorem nesting (dim : finrank F U=33) {a d : Divisor} (eligible : Eligible c a)
    (order : wt a≤wt d) (large : Nonic c d ∨ (Septic c d ∧ ∀ p, ¬Nonic c p)) :
    (Apart a d ∨ factor a d) ∧ ((Septic c a ∨ Nonic c a) → Nonic c d → factor a d) := by
  have small : wt d≤9 := by rcases large with h|⟨h,_⟩ <;> have w := h.1 <;> omega
  have sum := weight_sum a d
  have le := factor_wt (meet_left a d)
  have fees := modular c (a:=a) (b:=d) (by omega)
  have boundsX := bounds c dim (meet a d) (by omega)
  have boundsY := bounds c dim (join a d) (by omega)
  have big : (wt d=9 ∧ fee c d=5) ∨ (wt d=7 ∧ fee c d=4 ∧ (wt (join a d)=9 → fee c (join a d)≠5)) := by
    rcases large with h|⟨⟨w,h⟩,no⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,h,fun eq price => no _ ⟨eq,price⟩⟩
  have ⟨choice,forced⟩ := overlap_arith le order (by omega : wt (meet a d)+wt (join a d)=wt a+wt d) fees boundsX boundsY eligible big
  have included (full : wt (meet a d)=wt a) : factor a d := factor_eq (meet_left a d) full ▸ meet_right a d
  refine ⟨choice.elim (fun h => Or.inl (apart_of_zero h)) (fun h => Or.inr (included h)),?_⟩
  intro ha hd
  exact included (forced (ha.imp And.left And.left) hd.1)

end
end NonicGeometry

namespace NonicRegion
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts NonicGeometry
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52)

theorem mul_right (a b : Divisor) : factor b (mulD a b) :=
  ⟨dvd_mul_left _ _,Nat.le_add_left _ _⟩

theorem product_price {a b : Divisor} (sep : Apart a b) (lo : wt a+wt b≤52) :
    fee c (mulD a b)≤fee c a+fee c b := by
  have jm : factor (join a b) (mulD a b) :=
    ⟨lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _),by change max a.e b.e ≤ a.e+b.e; omega⟩
  have zero := both_zero sep (meet_left a b) (meet_right a b)
  have weight := weight_sum a b
  have eq := factor_eq jm (by rw [wt_mul]; omega)
  rw [←eq]
  have h := NonicGeometry.modular c lo
  omega

theorem septics_apart (dim : finrank F U=33) {a b : Divisor} (h : Septic c a) (j : Septic c b)
    (none : ∀ p, ¬Nonic c p) (ne : a≠b) : Apart a b := by
  have tag : Eligible c a := Or.inr (Or.inr (Or.inr (Or.inl h)))
  have cut := (nesting c dim tag (by rw [h.1,j.1]) (Or.inr ⟨j,none⟩)).1
  exact cut.resolve_right fun f => ne (factor_eq f (h.1.trans j.1.symm))

theorem no_three (dim : finrank F U=33) {a b d : Divisor} (h : Septic c a) (j : Septic c b)
    (k : Septic c d) (ab : Apart a b) (ad : Apart a d) (bd : Apart b d) : False := by
  obtain ⟨wa,fa⟩ := h
  obtain ⟨wb,fb⟩ := j
  obtain ⟨wd,fd⟩ := k
  let p := mulD a (mulD b d)
  have weight : wt p=21 := by simp only [p,wt_mul,wa,wb,wd]
  have wbd := wt_mul b d
  have price1 := product_price c bd (by omega)
  have price2 := product_price c (apart_product ab ad) (by omega)
  change fee c p≤_ at price2
  have dims := (space c p).finrank_quotient_add_finrank
  change fee c p+finrank F (space c p)=finrank F U at dims
  have child := pack_after_cut c p.p p.nz (wt p)
  change Pack (finrank F (space c p)) (52-wt p+1) at child
  have rate := slim_rate _ _ child
  omega

def Small (a : Divisor) := wt a=1 ∨ Three c a ∨ Five c a
def Exceptional (a : Divisor) := Septic c a ∨ Nonic c a
def Zone (a : Divisor) := a=trivialD ∨ Nonic c a ∨ (Septic c a ∧ ∀ p, ¬Nonic c p)

def Shape (a b : Divisor) := (a=trivialD ∧ b=trivialD) ∨
  (Septic c a ∧ b=trivialD) ∨ (Septic c a ∧ Septic c b ∧ Apart a b) ∨
  (Nonic c a ∧ b=trivialD)

structure Parts (a b : Divisor) : Prop where
  shape : Shape c a b
  first : Zone c a
  second : Zone c b
  captured : ∀ p, Exceptional c p → factor p a ∨ factor p b

theorem parts (dim : finrank F U=33) : ∃ a b, Parts c a b := by
  classical
  by_cases nine : ∃ d,Nonic c d
  · obtain ⟨d,hd⟩ := nine
    refine ⟨d,trivialD,⟨Or.inr (Or.inr (Or.inr ⟨hd,rfl⟩)),Or.inr (Or.inl hd),Or.inl rfl,?_⟩⟩
    intro p hp
    have eligible : Eligible c p := Or.inr (Or.inr (Or.inr hp))
    have le : wt p≤wt d := by rcases hp with h|h <;> have w := h.1 <;> have v := hd.1 <;> omega
    exact Or.inl ((nesting c dim eligible le (Or.inl hd)).2 hp hd)
  have none (p) : ¬Nonic c p := fun h => nine ⟨p,h⟩
  by_cases seven : ∃ a,Septic c a
  · obtain ⟨a,ha⟩ := seven
    have za : Zone c a := Or.inr (Or.inr ⟨ha,none⟩)
    by_cases two : ∃ b,Septic c b ∧ b≠a
    · obtain ⟨b,hb,ba⟩ := two
      have ab := septics_apart c dim ha hb none (Ne.symm ba)
      refine ⟨a,b,⟨Or.inr (Or.inr (Or.inl ⟨ha,hb,ab⟩)),za,Or.inr (Or.inr ⟨hb,none⟩),?_⟩⟩
      intro p hp
      have h := hp.resolve_right (none p)
      by_cases pa : p=a
      · exact Or.inl (pa ▸ factor_self _)
      by_cases pb : p=b
      · exact Or.inr (pb ▸ factor_self _)
      exact (no_three c dim ha hb h ab (septics_apart c dim ha h none (Ne.symm pa))
        (septics_apart c dim hb h none (Ne.symm pb))).elim
    · refine ⟨a,trivialD,⟨Or.inr (Or.inl ⟨ha,rfl⟩),za,Or.inl rfl,?_⟩⟩
      intro p hp
      have h := hp.resolve_right (none p)
      have eq : p=a := by by_contra ne; exact two ⟨p,h,ne⟩
      exact Or.inl (eq ▸ factor_self _)
  · exact ⟨trivialD,trivialD,⟨Or.inl ⟨rfl,rfl⟩,Or.inl rfl,Or.inl rfl,fun p h =>
      (seven ⟨p,h.resolve_right (none p)⟩).elim⟩⟩

theorem splits (dim : finrank F U=33) {p a : Divisor} (small : Small c p) (zone : Zone c a) :
    factor p a ∨ Apart p a := by
  rcases zone with rfl|big
  · exact Or.inr ⟨isCoprime_one_right,Or.inr rfl⟩
  have s : Eligible c p := small.elim Or.inl (fun h => Or.inr (h.imp_right Or.inl))
  have low : wt p≤5 := by rcases small with h|h|h <;> first | omega | have w := h.1; omega
  have hi : 7≤wt a := by rcases big with h|⟨h,_⟩ <;> have w := h.1 <;> omega
  exact (nesting c dim s (by omega) big).1.symm

theorem disjoint_dense (dim : finrank F U=33) {a b p : Divisor} (area : Parts c a b)
    (lo : wt p≤10) (away : Apart p (mulD a b)) : 3*wt p≤5*fee c p := by
  by_contra! fail
  have e := low lo (bounds c dim p (by omega)) fail
  have cap := (area.captured p e).elim (fun h => factor_trans h (left_mul a b))
    (fun h => factor_trans h (mul_right a b))
  have zero := both_zero away (factor_self _) cap
  rcases e with ⟨_,_⟩|⟨_,_⟩ <;> omega

end
end NonicRegion

namespace NonicBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts NonicGeometry NonicRegion
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52) {d : Divisor}

abbrev Away (c : Code U m 52) (d : Divisor) := {b : Block c // Apart b.val d}
abbrev form (b : Away c d) := b.val.val


def Area (d : Divisor) := ∃ a b, Parts c a b ∧ d=mulD a b

theorem region (dim : finrank F U=33) : ∃ d, Area c d := by
  obtain ⟨a,b,t⟩ := parts c dim
  exact ⟨_,a,b,t,rfl⟩

theorem small_area (area : Area c d) : wt d≤14 := by
  obtain ⟨a,b,t,rfl⟩ := area
  rw [wt_mul]
  rcases t.shape with ⟨rfl,rfl⟩|⟨h,rfl⟩|⟨h,j,_⟩|⟨h,rfl⟩
  · simp
  · rw [h.1,wunit]; decide
  · rw [h.1,j.1]
  · rw [h.1,wunit]; decide

theorem dense (dim : finrank F U=33) (area : Area c d) {p : Divisor} (lo : wt p≤10) (away : Apart p d) :
    3*wt p≤5*fee c p := by
  obtain ⟨a,b,t,rfl⟩ := area
  exact disjoint_dense c dim t lo away

theorem budget (dim : finrank F U=33) (area : Area c d) (a b : Away c d) : PairBudget c (form c a) (form c b) := by
  have wa := small_block c a.val; have wb := small_block c b.val
  let x := form c a; let y := form c b
  have sum : wt x+wt y≤10 := Nat.add_le_add wa wb
  change PairBudget c x y
  have w := weight_sum x y
  exact ⟨dense c dim area (by omega) (apart_sub (meet_left x y) a.property),
    dense c dim area (by omega) (join_away a.property b.property),NonicGeometry.modular c (by omega)⟩

def slot (b : Away c d) := assign c b.val

theorem slot_inj (dim : finrank F U=33) (area : Area c d) : Function.Injective (slot c (d:=d)) := by
  intro a b eq
  have ha : factor (place (slot c a)) (form c a) := Classical.choose_spec (has_slot c a.val.property)
  have hb : factor (place (slot c b)) (form c b) := Classical.choose_spec (has_slot c b.val.property)
  rw [←eq] at hb
  exact Subtype.ext (Subtype.ext (same_block_at c (budget c dim area a b) (budget c dim area b a)
    a.val.property b.val.property (place_positive _) ha hb))

theorem apart_of_ne (dim : finrank F U=33) (area : Area c d) {a b : Away c d} (ne : a≠b) : Apart (form c a) (form c b) := by
  apply apart_of_zero
  by_contra! pos
  apply ne
  exact Subtype.ext (Subtype.ext (same_block_at c (budget c dim area a b) (budget c dim area b a)
    a.val.property b.val.property (by omega : 0<wt (meet (form c a) (form c b)))
    (meet_left _ _) (meet_right _ _)))

def Highs [Fintype (Away c d)] : Finset (Away c d) := by
  classical
  exact Finset.univ.filter (fun b => Five c (form c b))

def Cubes [Fintype (Away c d)] : Finset (Away c d) := by
  classical
  exact Finset.univ.filter (fun b => CubicBlock c (form c b))

def Singles [Fintype (Away c d)] : Finset (Away c d) := by
  classical
  exact Finset.univ.filter (fun b => Single c (form c b))


theorem locate (dim : finrank F U=33) {a b : Divisor} (t : Parts c a b) (i : Fin m) :
    ∃ (r : ℕ) (g : P) (s : Support c i g r), factor (lift g r s.nonzero) a ∨
      factor (lift g r s.nonzero) b ∨ ∃ j : Away c (mulD a b), factor (lift g r s.nonzero) (form c j) := by
  let r := width (c.read i) 52 52
  have rank := rank_cap c i
  change r+2*finrank F U≤2*53+1 at rank
  have rn : r≤52 := by omega
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl rn
  let p := lift g r s.nonzero
  have w : wt p=r := wt_lift _ s.degree
  have price : 2*fee c p≤r+1 := by change 2*cost c g (wt p)≤r+1; rw [w]; exact s.price
  obtain ⟨lo,no2,no4⟩ := bounds c dim p (by omega)
  have opts : r=0 ∨ r=1 ∨ r=3 ∨ r=5 ∨ (r=7 ∧ fee c p=4) ∨ (r=9 ∧ fee c p=5) := by
    have bound : r≤9 := by omega
    have choices : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
    rcases choices with h|h|h|h|h|h|h|h|h|h <;> omega
  refine ⟨r,g,s,?_⟩
  change factor p a ∨ factor p b ∨ _
  by_cases zero : r=0
  · have eq := factor_eq (unit_divides p) (by rw [wunit,w,zero]); rw [←eq]; exact Or.inl (unit_divides _)
  by_cases ex : Exceptional c p
  · exact (t.captured p ex).imp_right Or.inl
  have kind : (∃ i,p=R i) ∨ Three c p ∨ Five c p := by
    rcases opts with h|h|h|h|⟨h,pr⟩|⟨h,pr⟩
    · exact (zero h).elim
    · exact Or.inl (is_rational p (w.trans h))
    · exact Or.inr (Or.inl ⟨w.trans h,by omega⟩)
    · exact Or.inr (Or.inr ⟨w.trans h,by omega⟩)
    · exact (ex (Or.inl ⟨w.trans h,pr⟩)).elim
    · exact (ex (Or.inr ⟨w.trans h,pr⟩)).elim
  obtain ⟨j,pj⟩ := embeds c kind
  have tag : Small c j.val := by
    rcases j.property with hi|cu|si
    · exact Or.inr (Or.inr hi)
    · exact Or.inr (Or.inl cu.1)
    · obtain ⟨i,eq⟩ := si.1; exact Or.inl (eq ▸ wR i)
  rcases splits c dim tag t.first with inside|apartA
  · exact Or.inl (factor_trans pj inside)
  rcases splits c dim tag t.second with inside|apartB
  · exact Or.inr (Or.inl (factor_trans pj inside))
  exact Or.inr (Or.inr ⟨⟨j,apart_product apartA apartB⟩,pj⟩)

theorem actual (dim : finrank F U=33) (area : Area c d) (i : Fin m) :
    ∃ (r : ℕ) (g : P) (s : Support c i g r), (factor (lift g r s.nonzero) d ∨
      ∃ b : Away c d, factor (lift g r s.nonzero) (form c b)) := by
  obtain ⟨a,b,t,rfl⟩ := area
  obtain ⟨r,g,s,h|h|outside⟩ := locate c dim t i
  · exact ⟨r,g,s,Or.inl (factor_trans h (left_mul _ _))⟩
  · exact ⟨r,g,s,Or.inl (factor_trans h (NonicRegion.mul_right _ _))⟩
  · exact ⟨r,g,s,Or.inr outside⟩
theorem joint (dim : finrank F U=33) (area : Area c d) (T : Submodule F U)
    (inc : ∀ b : Away c d, T≤space c (form c b)) : 33≤codim T+fee c d := by
  let S := T ⊓ space c d
  have dw : wt d≤52 := (small_area c area).trans (by decide)
  have cap := separated c S (by
    intro x hx nz i
    obtain ⟨r,g,s,z⟩ := actual c dim area i
    apply kills_square c s nz
    apply fun h => factor_trans h (left_mul _ _)
    rcases z with one|⟨b,two⟩
    · exact factor_trans one (member_factor c dw nz hx.2)
    · have low : wt (form c b)≤5 := small_block c b.val
      exact factor_trans two (member_factor c (by omega) nz (inc b hx.1)))
  have cost := inf_cost T (space c d)
  change codim S ≤ codim T+fee c d at cost
  omega

end
end NonicBlocks

namespace NonicCounts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts NonicBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52) {d : Divisor}

theorem weight_price (b : Away c d) :
    (Five c (form c b) → wt (form c b)=5 ∧ fee c (form c b)≤3) ∧
    (CubicBlock c (form c b) → wt (form c b)=3 ∧ fee c (form c b)≤2) ∧
    (Single c (form c b) → wt (form c b)=1 ∧ fee c (form c b)≤1) := by
  refine ⟨fun h => h,fun h => h.1,?_⟩
  intro h
  obtain ⟨i,hi⟩ := h.1
  rw [hi]
  exact ⟨wR i,(ambient c (R i) (by simp)).trans_eq (wR i)⟩

def indicator (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

theorem indicators (b : Away c d) :
    let a := form c b
    letI := Classical.propDecidable
    indicator (Five c a)+indicator (CubicBlock c a)+indicator (Single c a)=1 ∧
    fee c a≤3*indicator (Five c a)+2*indicator (CubicBlock c a)+indicator (Single c a) := by
  classical
  dsimp only
  obtain ⟨f,l,s⟩ := weight_price c b
  have live := b.val.property
  change Five c (form c b) ∨ CubicBlock c (form c b) ∨ Single c (form c b) at live
  unfold indicator
  split_ifs <;> rcases live with h|h|h <;> first | contradiction | (have := f (by assumption); have := l (by assumption); omega) | (have := f (by assumption); have := s (by assumption); omega) | (have := l (by assumption); have := s (by assumption); omega) | (have := f (by assumption); omega) | (have := l (by assumption); omega) | (have := s (by assumption); omega)

theorem totals (dim : finrank F U=33) (area : Area c d) [Fintype (Away c d)] :
    Fintype.card (Away c d)=(Highs c (d:=d)).card+(Cubes c (d:=d)).card+(Singles c (d:=d)).card ∧
    Fintype.card (Away c d)≤11 ∧
    33≤fee c d+3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card := by
  classical
  have card : Fintype.card (Away c d) ≤ 11 := by
    simpa [Slot,Fintype.card_sum] using Fintype.card_le_of_injective (slot c) (slot_inj c dim area)
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) Finset.univ (fun b : Away c d => space c (form c b))
  have enough := joint c dim area S (fun b => inc b (Finset.mem_univ _))
  have a := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (b : Away c d) _ => (indicators c b).1)
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun (b : Away c d) _ => (indicators c b).2)
  simp only [indicator,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,Nat.cast_id] at a p
  change (Highs c (d:=d)).card + (Cubes c (d:=d)).card + (Singles c (d:=d)).card = _ at a
  change (∑ b : Away c d, fee c (form c b)) ≤ 3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card at p
  change codim S ≤ ∑ b : Away c d, fee c (form c b) at cs
  exact ⟨a.symm,card,by omega⟩

theorem aggregate (dim : finrank F U=33) (area : Area c d) (I : Finset (Away c d)) :
    ∃ p : Divisor, wt p=∑ b∈I,wt (form c b) ∧ Apart d p ∧
      (∀ b : Away c d, b∉I → Apart (form c b) p) ∧
      ∀ v, (∀ b∈I, factor (form c b) v) → factor p v := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨trivialD,by simp,⟨isCoprime_one_right,Or.inr rfl⟩,
      fun _ _ => ⟨isCoprime_one_right,Or.inr rfl⟩,fun v _ => unit_divides v⟩
  | @insert b I new ih =>
    obtain ⟨p,wp,dp,dis,div⟩ := ih
    refine ⟨mulD (form c b) p,by rw [wt_mul,wp,Finset.sum_insert new],apart_product (apart_flip b.property) dp,?_,?_⟩
    · intro a outside
      have neq : a≠b := fun h => outside (Finset.mem_insert.mpr (Or.inl h))
      exact apart_product (apart_of_ne c dim area neq) (dis a (fun h => outside (Finset.mem_insert_of_mem h)))
    · intro v hit
      exact combine (dis b new) (hit _ (Finset.mem_insert_self _ _))
        (div v (fun j hj => hit _ (Finset.mem_insert_of_mem hj)))

theorem degree_test (dim : finrank F U=33) (area : Area c d) (I : Finset (Away c d)) :
    let w := wt d + ∑ b∈I,wt (form c b)
    let h := fee c d + ∑ b∈I,fee c (form c b)
    (w≤52 → 99 ≤ 2*(53-w)+3+3*h) ∧ (52<w → 33≤h) := by
  classical
  dsimp only
  obtain ⟨p,wp,dp,_,div⟩ := aggregate c dim area I
  obtain ⟨T,ct,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c (form c b))
  let S := space c d ⊓ T
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have ci := inf_cost (space c d) T
  change codim S ≤ fee c d+codim T at ci
  change codim T ≤ ∑ b∈I,fee c (form c b) at ct
  have wd : wt d≤52 := (small_area c area).trans (by decide)
  have force (x) (hx : x∈S) (nz : (c.enc x:P)≠0) :
      factor (mulD d p) (lift (c.enc x:P) 52 nz) := by
    exact combine dp (member_factor c wd nz hx.1) (div _ (fun b hb =>
      member_factor c (by have h : wt (form c b)≤5 := small_block c b.val; omega) nz (inc b hb hx.2)))
  have w := wt_mul d p
  constructor
  · intro lo
    have wl : wt (mulD d p)≤52 := by omega
    have embed : S≤space c (mulD d p) := by
      intro x hx
      by_cases z : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext z
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx z
      apply (mem_space c _ wl x).2
      have ep := f.2
      change (mulD d p).e ≤ 52-(c.enc x:P).natDegree at ep
      exact ⟨f.1,by have nd := memD.mp (c.enc x).property; omega⟩
    have child := first _ _ (pack_after_cut c (mulD d p).p (mulD d p).nz (wt (mulD d p)))
    change 3*finrank F (space c (mulD d p)) ≤ 2*(52-wt (mulD d p)+1)+3 at child
    have le := Submodule.finrank_mono embed
    omega
  · intro large
    have impossible := separated c S (by
      intro x hx nz i
      have h := factor_wt (force x hx nz)
      rw [wt_lift nz (c.enc x).property] at h
      omega)
    omega

theorem selection [Fintype (Away c d)] (u v : ℕ) (hu : u≤(Highs c (d:=d)).card)
    (hv : v≤(Cubes c (d:=d)).card) : ∃ I : Finset (Away c d),
    (∑ b∈I,wt (form c b))=5*u+3*v ∧ (∑ b∈I,fee c (form c b))≤3*u+2*v := by
  classical
  obtain ⟨A,subA,cardA⟩ := Finset.exists_subset_card_eq hu
  obtain ⟨B,subB,cardB⟩ := Finset.exists_subset_card_eq hv
  have high (b) (h : b∈A) : Five c (form c b) := (Finset.mem_filter.mp (subA h)).2
  have cube (b) (h : b∈B) : Three c (form c b) := (Finset.mem_filter.mp (subB h)).2.1
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro b ha hb
    have w := (high b ha).1; have w' := (cube b hb).1; omega
  have wA := Finset.sum_congr (s₁:=A) rfl (fun b h => (high b h).1)
  have wB := Finset.sum_congr (s₁:=B) rfl (fun b h => (cube b h).1)
  have pA := Finset.sum_le_sum (s:=A) (fun b h => (high b h).2)
  have pB := Finset.sum_le_sum (s:=B) (fun b h => (cube b h).2)
  simp only [Finset.sum_const,smul_eq_mul,cardA,cardB] at wA wB pA pB
  exact ⟨A ∪ B, by rw [Finset.sum_union sep,wA,wB]; omega,
    by rw [Finset.sum_union sep]; omega⟩


theorem slot_count (dim : finrank F U=33) (area : Area c d) {ι : Type} [Fintype ι]
    (I : Finset (Away c d)) (p : ι→Divisor) (pos : ∀ i,0<wt (p i))
    (cover : ∀ b∈I, ∃ i,factor (p i) (form c b)) : I.card≤Fintype.card ι := by
  classical
  let take (x : I) := Classical.choose (cover x.val x.property)
  have f (x : I) : factor (p (take x)) (form c x.val) := Classical.choose_spec (cover x.val x.property)
  have inj : Function.Injective take := by
    intro x y eq
    by_contra ne
    have sep := apart_of_ne c dim area (fun h => ne (Subtype.ext h))
    have fy := f y
    rw [←eq] at fy
    have zero := both_zero sep (f x) fy
    exact (Nat.ne_of_gt (pos _)) zero
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective take inj

theorem slot_limits (dim : finrank F U=33) (area : Area c d) [Fintype (Away c d)] :
    (Highs c (d:=d)).card≤10 ∧ (Cubes c (d:=d)).card+(Singles c (d:=d)).card≤5 := by
  classical
  let Hs := Highs c (d:=d)
  let hi : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have hp (s) : 0<wt (hi s) := by
    rcases s with s|s
    · change 0<wt (R s); simp
    · rcases s with s|s
      · change 0<wt Q; simp
      · change 0<wt (H s); simp
  have high := slot_count c dim area Hs hi hp (by
    intro b mem
    have h : Five c (form c b) := (Finset.mem_filter.mp mem).2
    rcases high_cover _ h.1 with ⟨i,f⟩|⟨i,f,_⟩|⟨i,e⟩
    · exact ⟨.inl i,f⟩
    · exact ⟨.inr (.inl ()),f⟩
    · exact ⟨.inr (.inr i), e ▸ factor_self _⟩)
  let L := Finset.univ \ Hs
  let lo : Fin 3 ⊕ Fin 2 → Divisor := Sum.elim R Cb
  have lp (s) : 0<wt (lo s) := by
    rcases s with s|s
    · change 0<wt (R s); simp
    · change 0<wt (Cb s); simp
  have low := slot_count c dim area L lo lp (by
    intro b mem
    have nh := (Finset.mem_sdiff.mp mem).2
    rcases b.val.property with h|h|h
    · exact (nh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
    · rcases rational_or_cubic (form c b) h.1.1 with ⟨i,f⟩|⟨i,e⟩
      · exact ⟨.inl i,f⟩
      · exact ⟨.inr i,e ▸ factor_self _⟩
    · obtain ⟨i,e⟩ := h.1
      change form c b=R i at e
      exact ⟨.inl i,by change factor (R i) (form c b); rw [e]; exact factor_self _⟩)
  have counts := (totals c dim area).1
  change (Finset.univ \ Hs).card≤_ at low
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at low
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at high low
  change (Highs c (d:=d)).card≤_ at high
  change Fintype.card (Away c d)-(Highs c (d:=d)).card≤_ at low
  exact ⟨high,by omega⟩

end
end NonicCounts

namespace NonicCensus
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts NonicRegion NonicGeometry NonicBlocks NonicCounts
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52) {a b d : Divisor}

theorem unit_price : fee c trivialD=0 := by
  have bound := ambient c trivialD (by rw [wunit]; decide)
  change fee c trivialD≤_ at bound
  rw [wunit] at bound; omega

theorem units_right (a : Divisor) : mulD a trivialD=a := by
  apply factor_eq (by exact ⟨by change a.p*1 ∣ a.p; simp,by change a.e+0≤a.e; omega⟩)
  rw [wt_mul,wunit,Nat.add_zero]

theorem chosen (dim : finrank F U=33) (area : Area c d) [Fintype (Away c d)]
    (u v : ℕ) (hu : u≤(Highs c (d:=d)).card) (hv : v≤(Cubes c (d:=d)).card) :
    (wt d+5*u+3*v≤52 → 99≤2*(53-(wt d+5*u+3*v))+3+3*(fee c d+3*u+2*v)) ∧
    (52<wt d+5*u+3*v → 33≤fee c d+3*u+2*v) := by
  obtain ⟨I,wi,ci⟩ := selection c u v hu hv
  obtain ⟨lower,beyond⟩ := degree_test c dim area I
  constructor
  · intro lo
    have h := lower (by omega)
    omega
  · intro hi
    have h := beyond (by omega)
    omega

def Census (a b : Divisor) (n g l s : ℕ) :=
  (Septic c a ∧ b=trivialD ∧ n=11 ∧ g=7 ∧ l=4 ∧ s=0) ∨
  (Septic c a ∧ Septic c b ∧ Apart a b ∧
    ((n=10 ∧ g=5 ∧ l=5 ∧ s=0) ∨ (n=11 ∧ g=6 ∧ l=2 ∧ s=3))) ∨
  (Nonic c a ∧ b=trivialD ∧ n=11 ∧ g=6 ∧ l=5 ∧ s=0)

theorem census (dim : finrank F U=33) (t : Parts c a b) [Fintype (Away c (mulD a b))] :
    Census c a b (Fintype.card (Away c (mulD a b))) (Highs c (d:=mulD a b)).card
      (Cubes c (d:=mulD a b)).card (Singles c (d:=mulD a b)).card := by
  let d := mulD a b
  let g := (Highs c (d:=d)).card
  let l := (Cubes c (d:=d)).card
  let s := (Singles c (d:=d)).card
  let n := Fintype.card (Away c d)
  have area : Area c d := ⟨a,b,t,rfl⟩
  have ⟨nEq,nLim,cap⟩ := totals c dim area
  change n=g+l+s at nEq
  change n≤11 at nLim
  change 33≤fee c d+3*g+2*l+s at cap
  have ⟨gl,ls⟩ := slot_limits c dim area
  change g≤10 at gl
  change l+s≤5 at ls
  have probe (u v : ℕ) (hu : u≤g) (hv : v≤l) := chosen c dim area u v hu hv
  change Census c a b n g l s
  rcases t.shape with ⟨za,zb⟩|⟨h,zb⟩|⟨h,j,sep⟩|⟨h,zb⟩
  · have eq : d=trivialD := by simp only [d,za,zb,units_right]
    rw [eq,unit_price] at cap
    omega
  · have eq : d=a := by simp only [d,zb,units_right]
    have w : wt d=7 := eq ▸ h.1
    have f : fee c d=4 := eq ▸ h.2
    have max8 : g≤8 := by
      by_contra! big
      have cut := (probe 9 0 big (by omega)).1 (by omega)
      omega
    have max7 : g≤7 := by
      by_contra! big
      have cut := (probe 8 2 big (by omega)).2 (by omega)
      omega
    exact Or.inl ⟨h,zb,by omega,by omega,by omega,by omega⟩
  · have w : wt d=14 := by rw [show d=mulD a b from rfl,wt_mul,h.1,j.1]
    have f : fee c d≤8 := by
      have x := product_price c sep (by rw [h.1,j.1]; decide)
      exact x.trans (by rw [h.2,j.2])
    have max6 : g≤6 := by
      by_contra! big
      have cut := (probe 7 0 big (by omega)).1 (by omega)
      omega
    have two : g=6 → l≤2 := by
      intro eg
      by_contra! big
      have cut := (probe 6 3 (by omega) big).2 (by omega)
      omega
    exact Or.inr (Or.inl ⟨h,j,sep,by omega⟩)
  · have eq : d=a := by simp only [d,zb,units_right]
    have w : wt d=9 := eq ▸ h.1
    have f : fee c d=5 := eq ▸ h.2
    have max7 : g≤7 := by
      by_contra! big
      have cut := (probe 8 0 big (by omega)).1 (by omega)
      omega
    have max6 : g≤6 := by
      by_contra! big
      have cut := (probe 7 3 big (by omega)).2 (by omega)
      omega
    exact Or.inr (Or.inr ⟨h,zb,by omega,by omega,by omega,by omega⟩)

end
end NonicCensus

namespace NonicFactors
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts

def Clear (d : Divisor) := ∀ s : Slot, ¬factor (place s) d
def NoOdd (g : P) := ∀ p : P, p ∣ g → ¬(p.natDegree=1 ∨ p.natDegree=3 ∨ p.natDegree=5)

theorem clean {d : Divisor} (no : Clear d) : d.p.natDegree=wt d ∧ NoOdd d.p := by
  have infP : (R 2).p=1 := val_one_bits 1
  have infE : (R 2).e=1 := by have t := wR 2; unfold wt at t; simpa [infP] using t
  have zero : d.e=0 := by
    by_contra! pos
    apply no (.inl 2)
    change factor (R 2) d
    exact ⟨infP ▸ one_dvd _,by rw [infE]; omega⟩
  refine ⟨by simp [wt,zero],?_⟩
  intro p f odd
  have nz : p≠0 := fun z => d.nz (by simpa [z] using f)
  let a : Divisor := ⟨p,0,nz⟩
  have ww : wt a=p.natDegree := Nat.add_zero _
  have fd : factor a d := ⟨f,Nat.zero_le _⟩
  rw [←ww] at odd
  rcases odd with w|w|w
  · obtain ⟨i,hi⟩ := is_rational a w
    exact no (.inl i) (by rw [hi] at fd; exact fd)
  · rcases rational_or_cubic a w with ⟨i,h⟩|⟨i,hi⟩
    · exact no (.inl i) (factor_trans h fd)
    · exact no (.inr (.inl i)) (by rw [hi] at fd; exact fd)
  · rcases high_cover a w with ⟨i,h⟩|⟨i,_,h⟩|⟨i,hi⟩
    · exact no (.inl i) (factor_trans h fd)
    · exact no (.inr (.inl i)) (factor_trans h fd)
    · exact no (.inr (.inr i)) (by rw [hi] at fd; exact fd)

theorem positive {q : P} (nz : q≠0) (nu : ¬IsUnit q) : 0<q.natDegree := by
  by_contra! small
  exact nu ((eq_one_of_monic_natDegree_zero (monic₂ nz) (by omega)) ▸ isUnit_one)

theorem split {g : P} (nz : g≠0) (pos : 0<g.natDegree) (red : ¬Irreducible g) :
    ∃ p q : P,g=p*q ∧ 0<p.natDegree ∧ 0<q.natDegree := by
  by_contra none
  apply red
  refine ⟨fun u => (Nat.ne_of_gt pos) (natDegree_eq_zero_of_isUnit u),?_⟩
  intro p q eq
  by_contra! nonunits
  rw [eq] at nz
  exact none ⟨p,q,eq,positive (left_ne_zero_of_mul nz) nonunits.1,positive (right_ne_zero_of_mul nz) nonunits.2⟩

theorem irr {g : P} (nz : g≠0) (size : g.natDegree=2 ∨ g.natDegree=7) (no : NoOdd g) : Irreducible g := by
  by_contra red
  obtain ⟨p,q,eq,pp,pq⟩ := split nz (by omega) red
  have z := nz; rw [eq] at z
  have sum := congrArg natDegree eq
  rw [natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at sum
  have denyP := no p ⟨q,eq⟩
  have denyQ := no q ⟨p,eq.trans (mul_comm ..)⟩
  have opts : p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=4 ∨ p.natDegree=5 ∨ p.natDegree=6 := by omega
  rcases opts with h|h|h|h|h|h <;> omega

def PairForm (g : P) := ∃ a b : P,g=a*b ∧ a.natDegree=2 ∧ b.natDegree=7 ∧
  Irreducible a ∧ Irreducible b ∧ IsCoprime a b

theorem pair {g a b : P} (nz : g≠0) (no : NoOdd g) (eq : g=a*b) (da : a.natDegree=2) (db : b.natDegree=7) :
    PairForm g := by
  have z := nz; rw [eq] at z
  have az := left_ne_zero_of_mul z
  have bz := right_ne_zero_of_mul z
  have ia := irr az (Or.inl da) (fun t f => no t (f.trans ⟨b,eq⟩))
  have ib := irr bz (Or.inr db) (fun t f => no t (f.trans ⟨a,eq.trans (mul_comm ..)⟩))
  have cop : IsCoprime b a := ib.coprime_iff_not_dvd.mpr (fun h => by
    have le := natDegree_le_of_dvd h az
    omega)
  exact ⟨a,b,eq,da,db,ia,ib,cop.symm⟩

theorem nine {g : P} (nz : g≠0) (size : g.natDegree=9) (no : NoOdd g) : Irreducible g ∨ PairForm g := by
  by_cases ir : Irreducible g
  · exact Or.inl ir
  obtain ⟨p,q,e,pp,pq⟩ := split nz (by omega) ir
  have z := nz; rw [e] at z
  have sum := congrArg natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at sum
  have np := no p ⟨q,e⟩
  have nq := no q ⟨p,e.trans (mul_comm ..)⟩
  have opts : p.natDegree=2 ∨ p.natDegree=7 := by omega
  rcases opts with h|h
  · exact Or.inr (pair nz no e h (by omega))
  · exact Or.inr (pair nz no (e.trans (mul_comm ..)) (by omega) h)

end
end NonicFactors

namespace NonicResidual
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts NonicRegion NonicGeometry NonicBlocks NonicCounts NonicCensus NonicFactors
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 52) {a b d : Divisor}

theorem vacancy (dim : finrank F U=33) (area : Area c d) [Fintype (Away c d)] (I : Finset Slot)
    (used : ∀ s∈I, factor (place s) d) : Fintype.card (Away c d)+I.card≤11 := by
  classical
  let S := Finset.univ.image (slot c (d:=d))
  have card : S.card=Fintype.card (Away c d) := by
    rw [show S=Finset.univ.image (slot c (d:=d)) from rfl,Finset.card_image_of_injective _ (slot_inj c dim area),Finset.card_univ]
  have dis : Disjoint S I := by
    apply Finset.disjoint_left.mpr
    intro s hs hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
    have f : factor (place (slot c v)) (form c v) := Classical.choose_spec (has_slot c v.val.property)
    exact (Nat.ne_of_gt (place_positive _)) (both_zero v.property f (used _ hi))
  have cap := Finset.card_le_univ (S ∪ I)
  rw [Finset.card_union_of_disjoint dis,card] at cap
  simpa [Slot,Fintype.card_sum] using cap

theorem full (dim : finrank F U=33) (area : Area c d) [Fintype (Away c d)]
    (all : Fintype.card (Away c d)=11) {p : Divisor} (inside : factor p d) : Clear p := by
  intro s h
  have bound := vacancy c dim area {s} (by simpa using factor_trans h inside)
  rw [Finset.card_singleton] at bound
  omega

theorem one_clear (dim : finrank F U=33) (area : Area c (mulD a b)) [Fintype (Away c (mulD a b))]
    (many : 10≤Fintype.card (Away c (mulD a b))) (dis : Apart a b) : Clear a ∨ Clear b := by
  classical
  by_contra! none
  obtain ⟨ha,hb⟩ := none
  unfold Clear at ha hb
  push_neg at ha hb
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  have ne : s≠t := by
    rintro rfl
    exact (Nat.ne_of_gt (place_positive s)) (both_zero dis hs ht)
  have bound := vacancy c dim area {s,t} (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact factor_trans hs (left_mul _ _)
    · obtain rfl := Finset.mem_singleton.mp hj
      exact factor_trans ht (NonicRegion.mul_right _ _))
  rw [Finset.card_pair ne] at bound
  omega

theorem kills {z : Divisor} {i : Fin m} {r : ℕ} {g : P} (s : Support c i g r)
    (w : wt z≤52) (inside : factor (lift g r s.nonzero) z) :
    ∀ q∈D (104-wt z),c.read i (z.p*q)=0 := by
  obtain ⟨⟨a,ha⟩,hei⟩ := inside
  change z.p=g*a at ha
  have nz : a≠0 := fun h => z.nz (by rw [ha,h,mul_zero])
  have sum := congrArg natDegree ha
  rw [natDegree_mul s.nonzero nz] at sum
  have hg := memD.mp s.degree
  change r-g.natDegree≤z.e at hei
  intro q hq
  rw [ha,mul_assoc]
  apply s.kills
  apply memD.mpr
  have qdeg := memD.mp hq
  have deg := natDegree_mul_le (p:=a) (q:=q)
  unfold wt at w qdeg
  omega

def Residue (k : ℕ) (g : P) := ∃ (e : V k→ₗ[F] P) (p : P→ₗ[F] V k),
  ∀ x y,p ((e x*e y) %ₘ g)=x*y

theorem from_code {z : Divisor} (eq : z.p.natDegree=wt z) (w : wt z≤52)
    {S : Type} [AddCommGroup S] [Module F S] [FiniteDimensional F S]
    (C : Code S m 52) {k : ℕ} (dim : k≤finrank F S)
    (kill : ∀ i q, q∈D (104-wt z) → C.read i (z.p*q)=0) : Residue k z.p := by
  obtain ⟨e,p,pick,hw,add,rep⟩ := normalize C dim
  let em : V k →+ P := AddMonoidHom.mk' e hw.1
  let dm : P →+ V k := AddMonoidHom.mk' p add
  refine ⟨em.toZModLinearMap 2,dm.toZModLinearMap 2,?_⟩
  intro x y
  funext i
  let v := e x*e y
  have mon := monic₂ z.nz
  have short (x) : (e x).natDegree≤52 := memD.mp (mem_degreeLT.mpr
    ((degree_lt_iff_coeff_zero _ _).mpr (hw.2.1 x)) : e x∈D 52)
  have dx := short x; have dy := short y
  have deg := natDegree_mul_le (p:=e x) (q:=e y)
  have quot : v /ₘ z.p∈D (104-wt z) := by
    apply memD.mpr
    rw [natDegree_divByMonic v mon,eq]
    change (e x*e y).natDegree-wt z≤104-wt z
    omega
  have h := congrFun (add (v %ₘ z.p) (z.p*(v /ₘ z.p))) i
  rw [modByMonic_add_div] at h
  change p v i=p (v %ₘ z.p) i+p (z.p*(v /ₘ z.p)) i at h
  rw [rep (z.p*_) i,kill _ _ quot,add_zero] at h
  exact h.symm.trans (hw.2.2 x y i)

theorem residue (dim : finrank F U=33) (t : Parts c a b) [Fintype (Away c (mulD a b))]
    {z o : Divisor} (order : (z=a ∧ o=b) ∨ (z=b ∧ o=a)) (clear : Clear z) {k : ℕ}
    (enough : k+fee c o+3*(Highs c (d:=mulD a b)).card+
      2*(Cubes c (d:=mulD a b)).card+(Singles c (d:=mulD a b)).card≤33) : Residue k z.p := by
  classical
  let d := mulD a b
  have area : Area c d := ⟨a,b,t,rfl⟩
  have boundW := small_area c area
  change wt (mulD a b)≤14 at boundW
  rw [wt_mul] at boundW
  have wz : wt z≤52 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have wo : wt o≤52 := by rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨T,ct,inc⟩ := AwayCounts.family (U:=U) Finset.univ (fun j : Away c d => space c (form c j))
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Away c d) _ => (indicators c j).2)
  simp only [indicator,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at bound
  change (∑ j : Away c d,fee c (form c j))≤3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card at bound
  change codim T≤∑ j : Away c d,fee c (form c j) at ct
  let S := T ⊓ space c o
  have cs := inf_cost T (space c o)
  change codim S≤codim T+fee c o at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  let K (i : Fin m) := ∀ q∈D (104-wt z),c.read i (z.p*q)=0
  have zero (i : Fin m) (bad : ¬K i) (x : S) : c.bits x.val i=0 := by
    obtain ⟨r,g,s,which⟩ := locate c dim t i
    by_cases ez : (c.enc x.val:P)=0
    · have x0 : x.val=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext ez
      rw [x0,map_zero]; rfl
    have fo := member_factor c wo ez x.property.2
    apply kills_square c s ez
    apply fun h => factor_trans h (left_mul _ _)
    rcases which with h|h|⟨j,f⟩
    · rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (bad (kills c s wz h)).elim
      · exact factor_trans h fo
    · rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact factor_trans h fo
      · exact (bad (kills c s wz h)).elim
    · have wj : wt (form c j)≤5 := small_block c j.val
      exact factor_trans f (member_factor c (by omega : wt (form c j)≤52) ez (inc j (Finset.mem_univ _) x.property.1))
  let C : Code S m 52 := {
    enc := c.enc.comp S.subtype
    enc_inj := c.enc_inj.comp Subtype.val_injective
    bits := c.bits.comp S.subtype
    bits_inj := c.bits_inj.comp Subtype.val_injective
    read := fun i => if K i then c.read i else 0
    exact_prod := by
      intro i x y
      change (if K i then c.read i else 0) ((c.enc x.val:P)*(c.enc y.val:P))=c.bits x.val i*c.bits y.val i
      split_ifs with hi
      · exact c.exact_prod _ _ _
      · rw [zero i hi x,zero_mul]; rfl }
  apply from_code (clean clear).1 wz C (by omega)
  intro i q hq
  change (if K i then c.read i else 0) (z.p*q)=0
  split_ifs with hi
  · exact hi q hq
  · rfl

end
end NonicResidual

namespace Width53
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts NonicRegion NonicGeometry NonicBlocks NonicCounts NonicCensus NonicFactors NonicResidual

theorem field {k : ℕ} {g : P} (lo : 4≤k) (ir : Irreducible g) (pack : Residue k g) : 2*k≤g.natDegree := by
  obtain ⟨e,p,law⟩ := pack
  exact B_b8be82b2c874352f514578e03c52ec7bc2234bd5538b94117ead6090604a537c.FieldPacking.result.2
    k lo g (monic₂ ir.ne_zero) ir e p (fun x y => e.map_add x y)
    (fun x y i => congrFun (p.map_add x y) i) (fun x y i => congrFun (law x y) i)

theorem no_seven {z : Divisor} (w : wt z=7) (clear : Clear z) (pack : Residue 4 z.p) : False := by
  obtain ⟨degree,no⟩ := clean clear
  have ir := irr z.nz (Or.inr (degree.trans w)) no
  have bound := field (by decide) ir pack
  omega

theorem no_nine {z : Divisor} (w : wt z=9) (clear : Clear z) (pack : Residue 5 z.p) : False := by
  obtain ⟨degree,no⟩ := clean clear
  rcases nine z.nz (degree.trans w) no with ir|⟨a,b,e,da,db,ia,ib,cp⟩
  · have bound := field (by decide) ir pack
    omega
  · obtain ⟨enc,dec,law⟩ := pack
    rw [e] at law
    exact QuadraticSeptic.reducible_nine a b (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) ia ib da db cp enc dec law

variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}

theorem eliminate (c : Code U m 52) (dim : finrank F U=33) : False := by
  classical
  obtain ⟨a,b,t⟩ := parts c dim
  let d := mulD a b
  have area : Area c d := ⟨a,b,t,rfl⟩
  letI := Fintype.ofInjective (slot c (d:=d)) (slot_inj c dim area)
  have count := census c dim t
  rcases count with ⟨sa,ub,num,h,l,s⟩|⟨sa,sb,sep,counts⟩|⟨na,ub,num,h,l,s⟩
  · have clr := full c dim area num (left_mul a b)
    have price : fee c b=0 := ub ▸ unit_price c
    exact no_seven sa.1 clr (residue c dim t (Or.inl ⟨rfl,rfl⟩) clr (by omega))
  · have many : 10≤Fintype.card (Away c d) := by rcases counts with x|x <;> change 10≤Fintype.card (Away c (mulD a b)) <;> have n := x.1 <;> omega
    have budget : 3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card≤25 := by
      rcases counts with ⟨_,g,l,s⟩|⟨_,g,l,s⟩ <;> omega
    rcases one_clear c dim area many sep with ac|bc
    · exact no_seven sa.1 ac (residue c dim t (Or.inl ⟨rfl,rfl⟩) ac (by have p := sb.2; omega))
    · exact no_seven sb.1 bc (residue c dim t (Or.inr ⟨rfl,rfl⟩) bc (by have p := sa.2; omega))
  · have clr := full c dim area num (left_mul a b)
    have price : fee c b=0 := ub ▸ unit_price c
    exact no_nine na.1 clr (residue c dim t (Or.inl ⟨rfl,rfl⟩) clr (by omega))

theorem absent33 : ¬Pack 33 53 := by
  intro h
  obtain ⟨c⟩ := code_of_pack (n:=52) h
  exact eliminate c (by rw [finrank_fin_fun])

theorem exact33 (d : ℕ) : Pack 33 d ↔ 54≤d := by
  constructor
  · intro h
    by_contra! small
    exact absent33 (IndependentFrontier.widen h (by omega))
  · intro bound
    exact IndependentFrontier.witness (by decide) (by decide) bound

end
end Width53

namespace StrictSeven
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts IndependentFrontier LocalCeiling

theorem dense_cut {w h : ℕ} (limit : w≤10) (strict : 4*w+1≤7*h) : 3*w≤5*h := by
  interval_cases w <;> omega

theorem bound (d : ℕ) : ∀ k,30≤k → Pack k d → 7*k≤4*d+18 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have original := rate d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+19 := by omega
    by_cases early : k<37
    · have only : (k=33 ∧ d=53) := by
        have cases : k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 := by omega
        rcases cases with h|h|h|h|h|h|h <;> omega
      obtain ⟨rfl,rfl⟩ := only
      exact Width53.absent33 p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have dim : finrank F (V k)=k := by rw [finrank_fin_fun]
    have noBig (i) : width (c.read i) n n≤5 := by
      by_contra! high
      obtain ⟨r,s,hr,rn,loss,child⟩ := step c (by omega) (⟨i,high⟩ : ∃ i,6≤width (c.read i) n n)
      have weak := slim_rate _ _ child
      have strong := ih (n-r+1) (by omega) s (by omega) child
      omega
    have density (a : Divisor) (low : wt a≤10) : 3*wt a≤5*fee c a := by
      by_contra! cheap
      have dimensions := (space c a).finrank_quotient_add_finrank
      change fee c a+finrank F (space c a)=finrank F (V k) at dimensions
      have child := pack_after_cut c a.p a.nz (wt a)
      change Pack (finrank F (space c a)) (n-wt a+1) at child
      have strict := ih (n-wt a+1) (by omega) _ (by omega) child
      have imposs := dense_cut low (by omega : 4*wt a+1≤7*fee c a)
      omega
    have cap := local_ceiling c (by omega) (fun i => (noBig i).trans (by decide)) density
    omega

theorem width37 {d : ℕ} (p : Pack 37 d) : 61≤d := by have h := bound d 37 (by decide) p; omega

theorem sharp : ∃ k d,30≤k ∧ Pack k d ∧ 7*k=4*d+18 := by
  exact ⟨30,48,by decide,witness (by decide) (by decide) (by decide),by decide⟩

end
end StrictSeven

#print axioms QuadraticSeptic.reducible_nine
#print axioms Width53.exact33
#print axioms StrictSeven.bound
#print axioms StrictSeven.width37
#print axioms StrictSeven.sharp

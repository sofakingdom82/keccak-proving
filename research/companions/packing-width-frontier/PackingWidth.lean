/-
Binary polynomial packing widths. sofakingdom82 and Codex, December 2026.

For independent products over F₂, 31 channels require exactly 50 input
coefficients and 32 require exactly 52. Every packing with k ≥ 29 satisfies
7k ≤ 4d + 19. In particular 64 channels require d ≥ 108. The width counts
coefficients of each encoded input to one ordinary binary polynomial product.

The contributor directed the research and authorized publication. Codex developed
the new cut, block census, and septic restriction arguments and formalized them.
The upper witnesses for 31 and 32 channels are the prior PR 34 constructions.
PR 49 established the unrestricted 5k ≤ 3d + 8 inequality; below we reprove it
using the cubic theorem from PR 132. PR 93 supplies the field obstruction.
The final induction uses the rank-five theorem from the PR 102 companion.

To reproduce, place the following five public JSON inputs in one directory and
run replay.py in the pinned Mathlib environment. It verifies the artifact hashes
and rebuilds the geometric prefix of the original PR 102 source. The module
IndependentFrontier contains the endpoint statements and the global inequality.

PR 23 model, PR 34 witnesses, PR 93 field obstruction (research snapshot):
https://github.com/MuncleUscles/keccak-proving/tree/cc5cd01a7f273d54d04f0c853665b5f8023cb1a8/research/artifacts
PR 102 rank-five companion:
https://github.com/kimpers/keccak-proving/blob/b0b8ab5f0a4dcd381e2453a77ee8b115afef8ce1/research/artifacts/mixed-place-reader-bound.json
PR 132 cubic threshold:
https://github.com/sofakingdom82/keccak-proving/blob/da4777486d17dd070288bc89205ac7cb56bab033/research/artifacts/cubic-reader-capacity-eleven.json
Prior width inequality:
https://github.com/MuncleUscles/keccak-proving/pull/49
-/
import CubicPackage
import Field93
import PriorMixed
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain

namespace Packing37
noncomputable section
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open _root_.B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299 CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n : ℕ}
theorem pack_after_cut (c : Code U m n) (g : P) (nonzero : g ≠ 0) (t : ℕ) :
    Pack (finrank F (cut c g t)) ((n-t)+1) := by
  let S := cut c g t
  let old : S →ₗ[F] P := ((D n).subtype.comp c.enc).comp S.subtype
  have sub (x : S) : old x ∈ range (times g (n-t)) := x.property
  have inj : Function.Injective (times g (n-t)) := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ nonzero h)
  let inv := LinearEquiv.ofInjective (times g (n-t)) inj
  let quotient : S →ₗ[F] D (n-t) := inv.symm.toLinearMap.comp (old.codRestrict _ sub)
  have restore (x : S) : g * (quotient x : P) = old x :=
    congrArg Subtype.val (inv.apply_symm_apply ((old.codRestrict _ sub) x))
  have injective : Function.Injective quotient := by
    intro x y h
    apply Subtype.ext
    apply c.enc_inj
    apply Subtype.ext
    exact (restore x).symm.trans ((congrArg (fun a : D (n-t) => g * (a : P)) h).trans (restore y))
  let readers (i : Fin m) := (c.read i).comp (LinearMap.mul F P (g*g))
  have exactRead (i : Fin m) (x y : S) :
      readers i ((quotient x : P)*(quotient y : P)) = c.bits x i * c.bits y i := by
    change c.read i ((g*g)*((quotient x : P)*(quotient y : P))) = _
    rw [show (g*g)*((quotient x : P)*(quotient y : P)) =
      (g*(quotient x : P))*(g*(quotient y : P)) by ring, restore, restore]
    exact c.exact_prod i x y
  let child : Code S m (n-t) :=
    ⟨quotient, injective, c.bits.comp S.subtype, c.bits_inj.comp S.subtype_injective, readers, exactRead⟩
  obtain ⟨e,p,_,works,add,_⟩ := normalize child (k := finrank F S) (le_refl _)
  exact ⟨e,p,works,add⟩

def meet (a b : Divisor) : Divisor :=
  ⟨gcd a.p b.p, min a.e b.e, gcd_ne_zero_of_left a.nz⟩

def join (a b : Divisor) : Divisor :=
  ⟨lcm a.p b.p, max a.e b.e, fun h => ((lcm_eq_zero_iff _ _).1 h).elim a.nz b.nz⟩

theorem meet_left (a b : Divisor) : factor (meet a b) a :=
  ⟨gcd_dvd_left a.p b.p, min_le_left a.e b.e⟩

theorem meet_right (a b : Divisor) : factor (meet a b) b :=
  ⟨gcd_dvd_right a.p b.p, min_le_right a.e b.e⟩

theorem factor_meet {z a b : Divisor} (ha : factor z a) (hb : factor z b) :
    factor z (meet a b) := ⟨dvd_gcd ha.1 hb.1, le_min ha.2 hb.2⟩

theorem monic₂ {p : P} (h : p ≠ 0) : p.Monic := by
  have two : ∀ a : F, a=0 ∨ a=1 := by decide
  exact (two p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr h)

theorem factor_eq {a b : Divisor} (h : factor a b) (hw : wt a = wt b) : a = b := by
  have hd := natDegree_le_of_dvd h.1 b.nz
  have he := h.2
  unfold wt at hw
  apply Divisor.ext
  · exact (eq_of_monic_of_dvd_of_natDegree_le (monic₂ a.nz) (monic₂ b.nz) h.1 (by omega)).symm
  · omega

theorem weight_sum (a b : Divisor) : wt (meet a b) + wt (join a b) = wt a + wt b := by
  have h := gcd_mul_lcm a.p b.p
  have nz := mul_ne_zero (meet a b).nz (join a b).nz
  have deg := le_antisymm (natDegree_le_of_dvd h.dvd (mul_ne_zero a.nz b.nz))
    (natDegree_le_of_dvd h.dvd' nz)
  have ng : gcd a.p b.p ≠ 0 := (meet a b).nz
  have nl : lcm a.p b.p ≠ 0 := (join a b).nz
  rw [natDegree_mul ng nl, natDegree_mul a.nz b.nz] at deg
  change (gcd a.p b.p).natDegree+min a.e b.e+((lcm a.p b.p).natDegree+max a.e b.e) = _
  unfold wt
  omega

theorem space_join (c : Code U m n) {a b : Divisor} (ha : wt a ≤ n) (hb : wt b ≤ n)
    (hj : wt (join a b) ≤ n) : space c (join a b) = space c a ⊓ space c b := by
  ext x
  change x ∈ space c (join a b) ↔ x ∈ space c a ∧ x ∈ space c b
  rw [mem_space c _ hj, mem_space c a ha, mem_space c b hb]
  change (lcm a.p b.p ∣ (c.enc x:P) ∧ (c.enc x:P).natDegree + max a.e b.e ≤ n) ↔ _
  rw [lcm_dvd_iff]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    exact ⟨⟨l,by omega⟩,⟨r,by omega⟩⟩
  · rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
    exact ⟨⟨l,r⟩,by omega⟩

theorem collect {k p : ℕ} (f : Fin k → Submodule F U) (bound : ∀ i, codim (f i) ≤ p) :
    ∃ S : Submodule F U, codim S ≤ k*p ∧ ∀ i, S ≤ f i := by
  induction k with
  | zero => exact ⟨⊤, by simp [top_cost], fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨S,b,inc⟩ := ih (fun i => f i.succ) (fun i => bound i.succ)
    refine ⟨f 0 ⊓ S, ?_, Fin.cases inf_le_left (fun i => inf_le_right.trans (inc i))⟩
    have h := inf_cost (f 0) S
    have b0 := bound 0
    rw [Nat.succ_mul]; omega

theorem optional (T : Submodule F U) (p : ℕ) :
    ∃ S : Submodule F U, codim S ≤ p ∧ (codim T ≤ p → S ≤ T) := by
  by_cases h : codim T ≤ p
  · exact ⟨T,h,fun _ => le_rfl⟩
  · exact ⟨⊤, by simp [top_cost], fun hh => (h hh).elim⟩

theorem input_width {k d : ℕ} (h : Pack k d) : k ≤ d := by
  cases d with
  | zero =>
    by_contra! hk
    let i : Fin k := ⟨0,by omega⟩
    obtain ⟨e,p,⟨_,bound,dec⟩,_⟩ := h
    have zero (x : V k) : e x = 0 := by
      ext j; rw [Polynomial.coeff_zero]; exact bound x j (Nat.zero_le _)
    have a := dec 1 1 i; have b := dec 0 1 i
    simp only [zero,zero_mul,Pi.one_apply,Pi.zero_apply,one_mul] at a b
    exact zero_ne_one (b.symm.trans a)
  | succ n =>
    obtain ⟨c⟩ := code_of_pack h
    simpa only [finrank_fin_fun] using upper c

theorem linear_readers (c : Code U m n) (small : ∀ i, width (c.read i) n n ≤ 1) : finrank F U ≤ 3 := by
  by_cases wide : 3 ≤ n
  · have b := ambient c base (wbase.le.trans wide)
    rw [wbase] at b
    apply le_trans _ b
    apply separated c (space c base)
    intro x hx nz i
    let r := width (c.read i) n n
    have sr : r ≤ 1 := small i
    obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl (by omega)
    let a := lift g r s.nonzero
    have w : wt a = r := wt_lift _ s.degree
    apply kills_square c s nz
    have member := member_factor c (wbase.le.trans wide) nz hx
    rcases classify a (by omega) with h | ⟨i,eq⟩ | eq | ⟨i,eq⟩ | ⟨i,eq⟩
    · exact factor_trans h (mul_factor member member)
    · rw [eq,wtri] at w; omega
    · rw [eq,wQ] at w; omega
    · rw [eq,wmix] at w; omega
    · rw [eq,wC] at w; omega
  · have b := upper c; omega

theorem step {k n L : ℕ} (c : Code (V k) k n) (near : n+3 ≤ 2*k)
    (high : ∃ i, L ≤ width (c.read i) n n) :
    ∃ r s, L ≤ r ∧ r ≤ n ∧ 2*k ≤ 2*s+r+1 ∧ Pack s (n-r+1) := by
  obtain ⟨i,hi⟩ := high
  let r := width (c.read i) n n
  have cap := rank_cap c i
  change r+2*finrank F (V k) ≤ 2*(n+1)+1 at cap
  rw [finrank_fin_fun] at cap
  have rn : r ≤ n := by omega
  obtain ⟨S,sub,loss⟩ := shrink c i r rfl rn
  rw [finrank_fin_fun] at loss
  obtain ⟨e,p,_,works,add,_⟩ := normalize sub (k:=finrank F S) le_rfl
  exact ⟨r,finrank F S,hi,rn,loss,e,p,works,add⟩

theorem first (d k : ℕ) (p : Pack k d) : 3*k ≤ 2*d+3 := by
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    have kd := input_width p
    by_contra! bad
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨c⟩ := code_of_pack p
    have big : ∃ i, 2 ≤ width (c.read i) n n := by
      by_contra! little
      have cap := linear_readers c (fun i => by have := little i; omega)
      rw [finrank_fin_fun] at cap; omega
    obtain ⟨r,s,lo,hi,loss,child⟩ := step c (by omega) big
    have b := ih _ (by omega) _ child
    omega

theorem first_cut (c : Code U m n) (a : Divisor) (lo : wt a ≤ n) :
    2*wt a + 3*finrank F U ≤ 3*fee c a + 2*(n+1)+3 := by
  have b := first _ _ (pack_after_cut c a.p a.nz (wt a))
  have dims := (space c a).finrank_quotient_add_finrank
  change 3*finrank F (space c a) ≤ _ at b
  change fee c a + finrank F (space c a) = _ at dims
  omega

section
variable (c : Code U m 11)

def splitC (k : Fin 16) : (Fin 3 × ℕ) ⊕ Fin 2 :=
  if k.val<8 then .inl (2,k.val) else
  #[.inl (0,4),.inl (1,7),.inl (0,5),.inr 0,.inl (0,6),.inr 1,.inl (0,7),.inl (1,5)][k.val-8]!

def wordC : (Fin 3 × ℕ) ⊕ Fin 2 → Word
  | .inl (i,q) => prod (rational i) (bits 3 q)
  | .inr i => cubic i

theorem rational_or_cubic (a : Divisor) (w : wt a=3) :
    (∃ i, factor (R i) a) ∨ ∃ i, a=Cb i := by
  have spec : ∀ k : Fin 16, wordC (splitC k) = bits 4 k := by intro k; fin_cases k <;> rfl
  obtain ⟨k,eq⟩ := represent (p:=a.p) (s:=3) (memD.mpr (by unfold wt at w; omega))
  have f := (congrArg val (spec k)).trans eq
  cases kind : splitC k with
  | inl pair =>
    obtain ⟨i,q⟩ := pair
    rw [kind] at f; simp only [wordC,val_prod] at f
    have dq : (val (bits 3 q)).natDegree ≤ 2 := memD.mp (bits_mem 2 q)
    exact Or.inl ⟨i,of_product f (by rw [wR,w]; omega)⟩
  | inr i =>
    rw [kind] at f
    exact Or.inr ⟨i,same f.symm (w.trans (wC i).symm)⟩

theorem to_join {a b v : Divisor} (h : factor a v) (j : factor b v) : factor (join a b) v :=
  ⟨lcm_dvd h.1 j.1,max_le h.2 j.2⟩

theorem maximal (dim : finrank F U=9) :
    ∃ M : Divisor, wt M ≤ 11 ∧ 2*wt M=3*fee c M ∧
      ∀ a, wt a=3 → fee c a≤2 → factor a M := by
  classical
  let good (d : ℕ) := ∃ a : Divisor, wt a+d=11 ∧ 2*wt a=3*fee c a
  let unitD : Divisor := ⟨1,0,one_ne_zero⟩
  have wz : wt unitD=0 := by simp [wt,unitD]
  have cost := ambient c unitD (by omega)
  change fee c unitD ≤ wt unitD at cost
  have ex : ∃ d, good d := ⟨11,unitD,by omega,by omega⟩
  obtain ⟨M,wm,tm⟩ := Nat.find_spec ex
  have maxWt (a : Divisor) (wa : wt a ≤ 11) (ta : 2*wt a=3*fee c a) : wt a ≤ wt M := by
    have gd : good (11-wt a) := ⟨a,by omega,ta⟩
    have minimal := Nat.find_min' ex gd
    omega
  have bound : wt M ≤ 9 := by omega
  have dense (a : Divisor) (ha : wt a ≤ 11) : 2*wt a ≤ 3*fee c a := by
    have h := first_cut c a ha; omega
  refine ⟨M,by omega,tm,?_⟩
  intro a wa ca
  have ma : wt a ≤ 11 := by omega
  have mM : wt M ≤ 11 := by omega
  have wj : wt (join M a) ≤ 11 := by
    by_contra! high
    have limit := separated c (space c M ⊓ space c a) (by
      intro x hx nz i
      have f := to_join (member_factor c mM nz hx.1) (member_factor c ma nz hx.2)
      have w := factor_wt f
      rw [wt_lift nz (c.enc x).property] at w
      omega)
    have ci := inf_cost (space c M) (space c a)
    change codim (space c M ⊓ space c a) ≤ fee c M + fee c a at ci
    omega
  have meetWt := factor_wt (meet_left M a)
  have dj := dense (join M a) wj
  have dg := dense (meet M a) (by omega)
  have dw := weight_sum M a
  have incl : space c M ⊔ space c a ≤ space c (meet M a) :=
    sup_le (space_anti c (meet_left M a) mM) (space_anti c (meet_right M a) ma)
  have cmeet := codim_anti incl
  have sums := codim_sum (space c M) (space c a)
  rw [← space_join c mM ma wj] at sums
  change fee c (meet M a) ≤ codim (space c M ⊔ space c a) at cmeet
  change codim (space c M ⊔ space c a) + fee c (join M a) = fee c M + fee c a at sums
  have tight : 2*wt (join M a)=3*fee c (join M a) := by omega
  have cap := maxWt _ wj tight
  have left : factor M (join M a) := ⟨dvd_lcm_left _ _,le_max_left _ _⟩
  have right : factor a (join M a) := ⟨dvd_lcm_right _ _,le_max_right _ _⟩
  rwa [← factor_eq left (le_antisymm (factor_wt left) cap)] at right

theorem kills (dim : finrank F U=9) (small : ∀ i, width (c.read i) 11 11 ≤ 3)
    (T : Submodule F U) (rs : ∀ i, T ≤ space c (R i))
    (covers : ∀ a, wt a=3 → fee c a≤2 → T ≤ space c a) : 9 ≤ codim T := by
  rw [← dim]
  apply separated c T
  intro x hx nz i
  let r := width (c.read i) 11 11
  have sr : r ≤ 3 := small i
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl (by omega)
  let a := lift g r s.nonzero
  have w : wt a = r := wt_lift _ s.degree
  have price : 2*fee c a ≤ r+1 := by change 2*CubicPacking.cost c g (wt a) ≤ r+1; rw [w]; exact s.price
  have dense := first_cut c a (by omega)
  let v := lift (c.enc x:P) 11 nz
  apply kills_square c s nz
  change factor a (mulD v v)
  by_cases is3 : wt a=3
  · exact factor_trans (member_factor c (by omega) nz (covers a is3 (by omega) hx)) (left_mul v v)
  have low : wt a ≤ 1 := by omega
  have root := base_factors (v:=v) (fun j => member_factor c (by simp) nz (rs j hx))
  rcases classify a (by omega) with h | ⟨j,eq⟩ | eq | ⟨j,eq⟩ | ⟨j,eq⟩
  · exact factor_trans h (mul_factor root root)
  · rw [eq,wtri] at low; omega
  · rw [eq,wQ] at low; omega
  · rw [eq,wmix] at low; omega
  · rw [eq,wC] at low; omega

theorem nine (dim : finrank F U=9) (small : ∀ i, width (c.read i) 11 11 ≤ 3) : False := by
  obtain ⟨M,wM,tm,contains⟩ := maximal c dim
  have cm : fee c M ≤ 6 := by omega
  have rfee (i : Fin 3) : codim (space c (R i)) ≤ 1 := by simpa only [wR] using ambient c (R i) (by simp)
  by_cases share : ∃ i, factor (R i) M
  · obtain ⟨i,fi⟩ := share
    let T := (space c M ⊓ space c (R (i+1))) ⊓ space c (R (i+2))
    have toM : T ≤ space c M := inf_le_left.trans inf_le_left
    have hs (j : Fin 3) : T ≤ space c (R j) := by
      have alts := (by decide : ∀ i j : Fin 3, j=i ∨ j=i+1 ∨ j=i+2) i j
      rcases alts with rfl|rfl|rfl
      · exact toM.trans (space_anti c fi wM)
      · exact inf_le_left.trans inf_le_right
      · exact inf_le_right
    have bound := kills c dim small T hs (fun a wa ca => toM.trans (space_anti c (contains a wa ca) wM))
    have a := inf_cost (space c M) (space c (R (i+1)))
    have b := inf_cost (space c M ⊓ space c (R (i+1))) (space c (R (i+2)))
    have p := rfee (i+1); have q := rfee (i+2)
    change codim (space c M) ≤ 6 at cm
    dsimp only [T] at bound; omega
  · obtain ⟨L,cl,rs⟩ := collect _ rfee
    obtain ⟨C,cc,cs⟩ := cubics c
    have bound := kills c dim small (L ⊓ C) (fun i => inf_le_left.trans (rs i)) (by
      intro a wa ca
      rcases rational_or_cubic a wa with ⟨i,fac⟩|⟨i,rfl⟩
      · exact (share ⟨i,factor_trans fac (contains a wa ca)⟩).elim
      · exact inf_le_right.trans (cs i ca))
    have sum := inf_cost L C
    have cap := cubBound c
    omega
end

theorem slim_rate (d k : ℕ) (p : Pack k d) : 5*k ≤ 3*d+8 := by
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    have kd := input_width p
    have b := first d k p
    by_contra! bad
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨c⟩ := code_of_pack p
    by_cases high : ∃ i, 4 ≤ width (c.read i) n n
    · obtain ⟨r,s,lo,hi,loss,child⟩ := step c (by omega) high
      have smaller := ih _ (by omega) _ child
      omega
    push Not at high
    have small (i) : width (c.read i) n n ≤ 3 := by have h := high i; omega
    have dim : finrank F (V k) = k := by rw [finrank_fin_fun]
    have cap := frontier.1 _ _ (cubic_of_code c dim.ge (by omega) small)
    have notLinear : ∃ i, 2≤width (c.read i) n n := by
      by_contra! allSmall
      have cap1 := linear_readers c (fun i => by have := allSmall i; omega)
      rw [dim] at cap1; omega
    obtain ⟨i,nonline⟩ := notLinear
    let r := width (c.read i) n n
    have lo : 2≤r := nonline
    have hi : r≤3 := small i
    have rn : r≤n := by omega
    obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl rn
    have child := pack_after_cut c g s.nonzero r
    have reduced := ih _ (by omega : n-r+1 < n+1) _ child
    have dims := (cut c g r).finrank_quotient_add_finrank
    change cost c g r + finrank F (cut c g r) = _ at dims
    rw [dim] at dims
    have price := s.price
    have one : 5*k=3*(n+1)+9 := by omega
    have pair : k=9 ∧ n=11 := by omega
    obtain ⟨rfl,rfl⟩ := pair
    exact nine c dim small

theorem density_with_slack (c : Code U m n) (g : P) (nz : g≠0) {t : ℕ} (ht : t≤n) :
    3*t+5*finrank F U ≤ 5*finrank F (U ⧸ cut c g t)+3*(n+1)+8 := by
  have smaller := slim_rate _ _ (pack_after_cut c g nz t)
  have total := (cut c g t).finrank_quotient_add_finrank
  omega

theorem density_at_37 (c : Code U m 58) (dimU : finrank F U = 37) (g : P) (nonzero : g ≠ 0)
    {t : ℕ} (ht : t ≤ 58) : 3*t ≤ 5*finrank F (U ⧸ cut c g t) := by
  have bound := density_with_slack c g nonzero ht
  omega

theorem at_37 (c : Code U m 58) (dimU : finrank F U = 37) (i : Fin m) :
    ∃ r g, Support c i g r ∧ (r=0 ∨ r=1 ∨ r=3 ∨ r=5) := by
  let r := width (c.read i) 58 58
  have cap := rank_cap c i
  change r+2*finrank F U ≤ 2*(58+1)+1 at cap
  have small : r ≤ 58 := by omega
  obtain ⟨g,h⟩ := exists_support c i (r := r) rfl small
  have density := density_at_37 c dimU g h.nonzero small
  change 3*r ≤ 5*cost c g r at density
  have price := h.price
  refine ⟨r,g,h,?_⟩
  have five : r ≤ 5 := by omega
  omega

theorem tight_intersection (c : Code U m 58) (dimU : finrank F U = 37)
    {a b : Divisor} (wa : wt a = 5) (wb : wt b = 5)
    (ca : codim (space c a) ≤ 3) (cb : codim (space c b) ≤ 3)
    {z : Divisor} (positive : 0 < wt z) (za : factor z a) (zb : factor z b) : a = b := by
  have w := weight_sum a b
  have bound := factor_wt (meet_left a b)
  have pos := factor_wt (factor_meet za zb)
  have inter := space_join c (a:=a) (b:=b) (by omega) (by omega) (by omega)
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have dim1 := codim_anti incl
  have dims := codim_sum (space c a) (space c b)
  rw [← inter] at dims
  have lower (v : Divisor) (hv : wt v ≤ 58) : 3*wt v ≤ 5*codim (space c v) :=
    density_at_37 c dimU v.p v.nz hv
  have g := lower (meet a b) (by omega)
  have l := lower (join a b) (by omega)
  have exactCost : 3*wt (meet a b) = 5*codim (space c (meet a b)) := by omega
  have full : wt (meet a b) = 5 := by omega
  exact (factor_eq (meet_left a b) (full.trans wa.symm)).symm.trans
    (factor_eq (meet_right a b) (full.trans wb.symm))

def quintic (i : Fin 6) : Word := bits 6 (#[37,41,47,55,59,61][i.val]!)

inductive High where
  | zero | rat (i : Fin 3) (q : ℕ) | mixed (j : Fin 2) | quint (i : Fin 6)
  deriving Inhabited

def high (k : Fin 64) : High :=
  if k.val=0 then .zero else if k.val<32 then .rat 2 k.val else
  #[.rat 0 16, .rat 1 31, .rat 0 17, .mixed 1,
    .rat 0 18, .quint 0, .rat 0 19, .rat 1 29, .rat 0 20, .quint 1,
    .rat 0 21, .rat 1 25, .rat 0 22, .rat 1 27, .rat 0 23, .quint 2,
    .rat 0 24, .mixed 0, .rat 0 25, .rat 1 17, .rat 0 26, .rat 1 19,
    .rat 0 27, .quint 3, .rat 0 28, .rat 1 23, .rat 0 29, .quint 4,
    .rat 0 30, .quint 5, .rat 0 31, .rat 1 21][k.val-32]!

def highWord : High → Word
  | .zero => bits 6 0
  | .rat i q => prod (rational i) (bits 5 q)
  | .mixed j => prod quadratic (cubic j)
  | .quint i => quintic i

theorem high_ok : ∀ k : Fin 64, highWord (high k) = bits 6 k := by intro k; fin_cases k <;> rfl

def H (i : Fin 6) := lift (val (quintic i)) 5 (val_nz
  (j:=5) ((by decide : ∀ j : Fin 6, digit (quintic j) 5 ≠ 0) i))

@[simp] theorem wH (i : Fin 6) : wt (H i) = 5 := wt_lift _ (bits_mem 5 _)

theorem high_cover (a : Divisor) (wa : wt a = 5) :
    (∃ i, factor (R i) a) ∨ (∃ j, factor Q a ∧ factor (Cb j) a) ∨ (∃ i, a = H i) := by
  have d : a.p ∈ D 5 := memD.mpr (by unfold wt at wa; omega)
  obtain ⟨k,eq⟩ := represent d
  have form := (congrArg val (high_ok k)).trans eq
  cases tag : high k <;> rw [tag] at form <;> simp only [highWord,val_prod] at form
  case zero => exact (a.nz ((val_zero_bits 6).symm.trans form).symm).elim
  case rat i q =>
    have dq : (val (bits 5 q)).natDegree ≤ 4 := memD.mp (bits_mem 4 q)
    exact Or.inl ⟨i,of_product form (by rw [wR,wa]; omega)⟩
  case mixed j =>
    have dc : (val (cubic j)).natDegree ≤ 3 := memD.mp (bits_mem 3 _)
    have dq : (val quadratic).natDegree ≤ 2 := memD.mp (bits_mem 2 _)
    exact Or.inr (Or.inl ⟨j, of_product form (by rw [wQ,wa]; omega),
      of_product ((mul_comm _ _).trans form) (by rw [wC,wa]; omega)⟩)
  case quint i => exact Or.inr (Or.inr ⟨i,same form.symm (wa.trans (wH i).symm)⟩)

theorem low_cover (a v : Divisor) (wa : wt a=0 ∨ wt a=1 ∨ wt a=3)
    (rats : ∀ i, factor (mulD (R i) (R i)) v) (quad : factor Q v) :
    factor a (mulD v v) ∨ ∃ j, a=Cb j := by
  have rat (i : Fin 3) := factor_trans (left_mul _ _) (rats i)
  rcases classify a (by omega) with h | ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ | cub
  · exact Or.inl (factor_trans h (mul_factor (base_factors rat) (base_factors rat)))
  · exact Or.inl (mul_factor (rats i) (rat i))
  · exact Or.inl (factor_trans quad (left_mul _ _))
  · exact Or.inl (mul_factor (rat i) quad)
  · exact Or.inr cub

def eligible (c : Code U m 58) (a : Divisor) := wt a = 5 ∧ codim (space c a) ≤ 3

theorem rational_slot (c : Code U m 58) (dimU : finrank F U = 37) (i : Fin 3) :
    ∃ S : Submodule F U, codim S ≤ 4 ∧ S ≤ space c (mulD (R i) (R i)) ∧
      ∀ d, eligible c d → factor (R i) d → S ≤ space c d := by
  let t := mulD (R i) (R i)
  have wt_t : wt t = 2 := by simp [t,wt_mul]
  have cap : codim (space c t) ≤ 2 := (ambient c t (by omega)).trans_eq wt_t
  by_cases active : ∃ a, eligible c a ∧ factor (R i) a
  · obtain ⟨a,⟨wa,ca⟩,fa⟩ := active
    have incl : space c a ⊔ space c t ≤ space c (R i) :=
      sup_le (space_anti c fa (by omega)) (space_anti c (left_mul _ _) (by omega))
    have positive := density_at_37 c dimU (R i).p (R i).nz (t:=wt (R i)) (by simp)
    change 3*wt (R i) ≤ 5*codim (space c (R i)) at positive
    rw [wR] at positive
    have supCost := codim_anti incl
    have dims := codim_sum (space c a) (space c t)
    refine ⟨space c a ⊓ space c t,by omega,inf_le_right,?_⟩
    intro d hd fd
    have eq := tight_intersection c dimU wa hd.1 ca hd.2 (by simp : 0 < wt (R i)) fa fd
    rw [← eq]; exact inf_le_left
  · exact ⟨space c t,by omega,le_rfl,fun d hd fd => (active ⟨d,hd,fd⟩).elim⟩

theorem field_slot (c : Code U m 58) (dimU : finrank F U = 37) :
    ∃ S : Submodule F U, codim S ≤ 6 ∧ S ≤ space c Q ∧
      (∀ j, codim (space c (Cb j)) ≤ 2 → S ≤ space c (Cb j)) ∧
      ∀ d, eligible c d → (∃ j, factor Q d ∧ factor (Cb j) d) → S ≤ space c d := by
  classical
  choose T budget inc using fun j : Fin 2 => optional (space c (Cb j)) 2
  by_cases active : ∃ a, eligible c a ∧ (∃ j, factor Q a ∧ factor (Cb j) a)
  · obtain ⟨a,⟨wa,ca⟩,j,fq,fc⟩ := active
    let other := 1-j
    have alternatives := (by decide : ∀ j i : Fin 2, i=j ∨ i=1-j) j
    have sum := inf_cost (space c a) (T other)
    have b := budget other
    refine ⟨space c a ⊓ T other, by omega,inf_le_left.trans (space_anti c fq (by omega)),?_,?_⟩
    · intro i hi
      rcases alternatives i with rfl|rfl
      · exact inf_le_left.trans (space_anti c fc (by omega))
      · exact inf_le_right.trans (inc _ hi)
    · rintro d hd ⟨_,qd,_⟩
      have eq := tight_intersection c dimU wa hd.1 ca hd.2 (by simp : 0 < wt Q) fq qd
      rw [← eq]; exact inf_le_left
  · obtain ⟨V,b,hV⟩ := collect T budget
    have q := ambient c Q (by simp)
    rw [wQ] at q
    have sum := inf_cost (space c Q) V
    exact ⟨space c Q ⊓ V,by omega,inf_le_left,fun j h => inf_le_right.trans ((hV j).trans (inc j h)),
      fun d hd mix => (active ⟨d,hd,mix⟩).elim⟩

theorem common (c : Code U m 58) (dimU : finrank F U = 37) :
    ∃ V : Submodule F U, codim V ≤ 36 ∧
      (∀ i, V ≤ space c (mulD (R i) (R i))) ∧ V ≤ space c Q ∧
      (∀ j, codim (space c (Cb j)) ≤ 2 → V ≤ space c (Cb j)) ∧
      ∀ d, eligible c d → V ≤ space c d := by
  classical
  choose T bT ht useT using rational_slot c dimU
  obtain ⟨L,bL,hL⟩ := collect T bT
  choose Fv bF useF using fun i : Fin 6 => optional (space c (H i)) 3
  obtain ⟨P,bP,hP⟩ := collect Fv bF
  obtain ⟨G,bG,qG,cG,mG⟩ := field_slot c dimU
  let V := (P ⊓ L) ⊓ G
  have p : V ≤ P := inf_le_left.trans inf_le_left
  have l : V ≤ L := inf_le_left.trans inf_le_right
  have g : V ≤ G := inf_le_right
  have h₁ := inf_cost P L
  have h₂ := inf_cost (P ⊓ L) G
  refine ⟨V,by dsimp [V]; omega,fun i => l.trans ((hL i).trans (ht i)),g.trans qG,
    fun j h => g.trans (cG j h),?_⟩
  intro d hd
  rcases high_cover d hd.1 with ⟨i,hi⟩ | mix | ⟨i,rfl⟩
  · exact l.trans ((hL i).trans (useT i d hd hi))
  · exact g.trans (mG d hd mix)
  · exact p.trans ((hP i).trans (useF i hd.2))

theorem no_code {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m : ℕ} (c : Code U m 58) (dimU : finrank F U = 37) : False := by
  obtain ⟨V,cap,rs,qs,cs,hs⟩ := common c dimU
  have empty : V = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    by_contra nx
    have nz : (c.enc x:P) ≠ 0 := by
      intro h
      apply nx
      apply c.enc_inj
      rw [map_zero]
      exact Subtype.ext h
    let v := lift (c.enc x:P) 58 nz
    have rats (i : Fin 3) : factor (mulD (R i) (R i)) v :=
      member_factor c (by simp [wt_mul]) nz (rs i hx)
    have quad : factor Q v := member_factor c (by simp) nz (qs hx)
    apply nx
    apply c.bits_inj
    funext i
    rw [map_zero]
    obtain ⟨r,g,s,rank⟩ := at_37 c dimU i
    let a := lift g r s.nonzero
    have w : wt a = r := wt_lift _ s.degree
    have price : 2*codim (space c a) ≤ r+1 := by
      change 2*cost c g (wt a) ≤ r+1
      rw [w]; exact s.price
    apply kills_square c s nz
    change factor a (mulD v v)
    have single (h : factor a v) : factor a (mulD v v) := factor_trans h (left_mul v v)
    by_cases five : r=5
    · exact single (member_factor c (by omega) nz (hs a ⟨w.trans five,by omega⟩ hx))
    · have low : wt a = 0 ∨ wt a = 1 ∨ wt a = 3 := by omega
      rcases low_cover a v low rats quad with b | ⟨j,eq⟩
      · exact b
      · have eqr : r=3 := (w.symm.trans (congrArg wt eq)).trans (wC j)
        have cheap : codim (space c (Cb j)) ≤ 2 := by rw [← eq]; omega
        rw [eq]
        exact factor_trans (member_factor c (by simp) nz (cs j cheap hx)) (left_mul v v)
  have dimensions := V.finrank_quotient_add_finrank
  change codim V+finrank F V = _ at dimensions
  have zero : finrank F V = 0 := by rw [empty]; simp
  omega

theorem no_packing : ¬ Pack 37 59 := by
  intro h
  obtain ⟨c⟩ := code_of_pack (n:=58) h
  exact no_code c (by rw [finrank_fin_fun])

def rate_at (k d : ℕ) := 5*k≤3*d+(if k=37 then 7 else 8)

theorem strict_rate : ∀ k d, Pack k d → rate_at k d := by
  intro k d pack
  have rate := slim_rate d k pack
  unfold rate_at
  split_ifs with eq
  · subst k
    by_contra! bad
    have w : d=59 := by omega
    exact no_packing (w ▸ pack)
  · exact rate

def WidthLaw := (∀ k d, Pack k d → rate_at k d) ∧
  ∀ k n, 11<k → 3≤n → n+3≤2*k → Pack k (n+1) →
    ∃ r s, 4≤r ∧ r≤n ∧ r+2*k≤2*(n+1)+1 ∧ 2*k≤2*s+r+1 ∧ s≤n-r+1 ∧
      rate_at s (n-r+1) ∧ Pack s (n-r+1)

theorem descent_bound (descent : Threshold) (bound : ∀ k d, Pack k d → rate_at k d) : WidthLaw := by
  refine ⟨bound,?_⟩
  intro k n hk hn near packing
  obtain ⟨r,s,lo,hi,cap,loss,dim,child⟩ := descent.2 k n hk hn near packing
  exact ⟨r,s,lo,hi,cap,loss,dim,bound s _ child,child⟩

theorem width_law : WidthLaw := descent_bound frontier strict_rate
end
end Packing37

namespace ExactBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n : ℕ}
variable (c : Code U m n)

structure Exact (c : Code U m n) : Prop where
  wide : 10 ≤ n
  near : n+3 ≤ 2*finrank F U
  line : 5*finrank F U = 3*(n+1)+8

def Five (a : Divisor) := wt a=5 ∧ fee c a ≤ 3
def Three (a : Divisor) := wt a=3 ∧ fee c a ≤ 2
def CubicBlock (a : Divisor) := Three c a ∧ ∀ b, Five c b → ¬factor a b
def Single (a : Divisor) := (∃ i, a=R i) ∧ (∀ b, Five c b → ¬factor a b) ∧
  ∀ b, CubicBlock c b → ¬factor a b
def Live (a : Divisor) := Five c a ∨ CubicBlock c a ∨ Single c a

theorem dense (e : Exact c) (a : Divisor) (lo : wt a ≤ n) : 3*wt a ≤ 5*fee c a := by
  have h := density_with_slack c a.p a.nz lo
  change 3*wt a + 5*finrank F U ≤ 5*fee c a + 3*(n+1)+8 at h
  have t := e.line
  omega

theorem modular (e : Exact c) {a b : Divisor} (small : wt a+wt b≤10) :
    fee c (meet a b) + fee c (join a b) ≤ fee c a + fee c b := by
  have wide := e.wide
  have sizes := weight_sum a b
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have bound := codim_anti incl
  have sum := codim_sum (space c a) (space c b)
  rw [← space_join c (by omega : wt a≤n) (by omega : wt b≤n) (by omega)] at sum
  change fee c (meet a b) ≤ _ at bound
  change _ + fee c (join a b) = fee c a + fee c b at sum
  omega

theorem intersection_budget (e : Exact c) {a b : Divisor} (small : wt a+wt b≤10) :
    3*wt (meet a b) ≤ 5*fee c (meet a b) ∧
    3*wt (join a b) ≤ 5*fee c (join a b) ∧
    fee c (meet a b) + fee c (join a b) ≤ fee c a + fee c b := by
  have w := weight_sum a b
  have wide := e.wide
  exact ⟨dense c e _ (by omega),dense c e _ (by omega),modular c e small⟩

def PairBudget (a b : Divisor) :=
  3*wt (meet a b) ≤ 5*fee c (meet a b) ∧ 3*wt (join a b) ≤ 5*fee c (join a b) ∧
  fee c (meet a b)+fee c (join a b) ≤ fee c a+fee c b

theorem live_weight {a : Divisor} (b : Live c a) : wt a ≤ 5 := by
  rcases b with high|cube|one
  · exact high.1.le
  · have w := cube.1.1; omega
  · obtain ⟨i,h⟩ := one.1; rw [h,wR]; decide

theorem same_five_at {a b : Divisor} (budget : PairBudget c a b) (ha : Five c a) (hb : Five c b)
    (pos : 0<wt (meet a b)) : a=b := by
  obtain ⟨wa,ca⟩ := ha; obtain ⟨wb,cb⟩ := hb
  obtain ⟨g,j,t⟩ := budget
  have sizes := weight_sum a b
  have lm := factor_wt (meet_left a b)
  have full : wt (meet a b)=5 := by omega
  exact (factor_eq (meet_left a b) (by omega)).symm.trans (factor_eq (meet_right a b) (by omega))

theorem five_three_at {a b : Divisor} (budget : PairBudget c a b) (ha : Five c a) (hb : Three c b)
    (pos : 0<wt (meet a b)) : factor b a := by
  obtain ⟨wa,ca⟩ := ha; obtain ⟨wb,cb⟩ := hb
  obtain ⟨g,j,t⟩ := budget
  have sizes := weight_sum a b
  have lm := factor_wt (meet_right a b)
  have full : wt (meet a b)=3 := by
    have options : wt (meet a b)=1 ∨ wt (meet a b)=2 ∨ wt (meet a b)=3 := by omega
    rcases options with first|second|third <;> omega
  have eq := factor_eq (meet_right a b) (full.trans wb.symm)
  exact eq ▸ meet_left a b

theorem same_cubic_at {a b : Divisor} (budget : PairBudget c a b) (ha : CubicBlock c a) (hb : CubicBlock c b)
    (pos : 0<wt (meet a b)) : a=b := by
  obtain ⟨⟨wa,ca⟩,outside⟩ := ha; obtain ⟨⟨wb,cb⟩,_⟩ := hb
  obtain ⟨g,j,t⟩ := budget
  have sizes := weight_sum a b
  have lm := factor_wt (meet_left a b)
  by_cases full : wt (meet a b)=3
  · exact (factor_eq (meet_left a b) (by omega)).symm.trans (factor_eq (meet_right a b) (by omega))
  · have five : Five c (join a b) := ⟨by omega,by omega⟩
    exact (outside _ five ⟨dvd_lcm_left _ _,le_max_left _ _⟩).elim

theorem same_five (e : Exact c) {a b : Divisor} (ha : Five c a) (hb : Five c b)
    (pos : 0<wt (meet a b)) : a=b :=
  same_five_at c (intersection_budget c e (by rw [ha.1,hb.1])) ha hb pos

theorem single_factor {a b z : Divisor} (ha : Single c a) (positive : 0<wt z)
    (za : factor z a) (zb : factor z b) : factor a b := by
  obtain ⟨⟨i,rfl⟩,_,_⟩ := ha
  have h := factor_wt za
  have eq := factor_eq za (by rw [wR] at h ⊢; omega)
  exact eq ▸ zb

theorem same_block_at {a b z : Divisor} (budget : PairBudget c a b) (rev : PairBudget c b a) (ha : Live c a) (hb : Live c b)
    (pos : 0<wt z) (za : factor z a) (zb : factor z b) : a=b := by
  have ab : 0<wt (meet a b) := lt_of_lt_of_le pos (factor_wt (factor_meet za zb))
  have ba : 0<wt (meet b a) := lt_of_lt_of_le pos (factor_wt (factor_meet zb za))
  rcases ha with fa|ca|sa <;> rcases hb with fb|cb|sb
  · exact same_five_at c budget fa fb ab
  · exact (cb.2 _ fa (five_three_at c budget fa cb.1 ab)).elim
  · exact (sb.2.1 _ fa (single_factor c sb pos zb za)).elim
  · exact (ca.2 _ fb (five_three_at c rev fb ca.1 ba)).elim
  · exact same_cubic_at c budget ca cb ab
  · exact (sb.2.2 _ ca (single_factor c sb pos zb za)).elim
  · exact (sa.2.1 _ fb (single_factor c sa pos za zb)).elim
  · exact (sa.2.2 _ cb (single_factor c sa pos za zb)).elim
  · have f := single_factor c sa pos za zb
    obtain ⟨i,hi⟩ := sa.1; obtain ⟨j,hj⟩ := sb.1
    exact factor_eq f (by rw [hi,hj,wR,wR])

theorem same_block (e : Exact c) {a b z : Divisor} (ha : Live c a) (hb : Live c b)
    (pos : 0<wt z) (za : factor z a) (zb : factor z b) : a=b := by
  have wa := live_weight c ha; have wb := live_weight c hb
  exact same_block_at c (intersection_budget c e (by omega)) (intersection_budget c e (by omega)) ha hb pos za zb

abbrev Slot := Fin 3 ⊕ (Fin 2 ⊕ Fin 6)
def place : Slot → Divisor := Sum.elim R (Sum.elim Cb H)

theorem place_positive (s : Slot) : 0<wt (place s) := by
  rcases s with i|i
  · exact (wR i).symm ▸ Nat.zero_lt_one
  · rcases i with j|j
    · change 0<wt (Cb j); rw [wC]; decide
    · change 0<wt (H j); rw [wH]; decide

theorem factor_self (a : Divisor) : factor a a := ⟨dvd_refl _,le_rfl⟩

theorem has_slot {a : Divisor} (ha : Live c a) : ∃ j, factor (place j) a := by
  rcases ha with high|cube|one
  · rcases high_cover a high.1 with ⟨j,h⟩|⟨j,_,h⟩|⟨j,rfl⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl j),h⟩
    · exact ⟨.inr (.inr j),factor_self _⟩
  · rcases rational_or_cubic a cube.1.1 with ⟨j,h⟩|⟨j,rfl⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl j),factor_self _⟩
  · obtain ⟨i,rfl⟩ := one.1
    exact ⟨.inl i,factor_self _⟩

abbrev Block := {a : Divisor // Live c a}

def assign (b : Block c) : Slot := Classical.choose (has_slot c b.property)

theorem inject (e : Exact c) : Function.Injective (assign c) := by
  intro a b eq
  have ha : factor (place (assign c a)) a.val := Classical.choose_spec (has_slot c a.property)
  have hb : factor (place (assign c b)) b.val := Classical.choose_spec (has_slot c b.property)
  rw [←eq] at hb
  exact Subtype.ext (same_block c e a.property b.property (place_positive _) ha hb)

end
end ExactBlocks

namespace BlockCapacity
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n : ℕ}
variable (c : Code U m n)

def trivialD : Divisor := ⟨1,0,one_ne_zero⟩
@[simp] theorem wunit : wt trivialD = 0 := by simp [wt,trivialD]
theorem unit_divides (a : Divisor) : factor trivialD a := ⟨one_dvd _,Nat.zero_le _⟩

theorem is_rational (a : Divisor) (w : wt a=1) : ∃ i, a=R i := by
  obtain ⟨k,h⟩ := represent (p:=a.p) (s:=1) (memD.mpr (by unfold wt at w; omega))
  have all : ∀ j : Fin 4, bits 2 j = bits 2 0 ∨ ∃ i : Fin 3, bits 2 j = rational i := by decide
  rcases all k with z|⟨i,hi⟩
  · exact (a.nz (h.symm.trans ((congrArg val z).trans (val_zero_bits 2)))).elim
  · exact ⟨i,same (h.symm.trans (congrArg val hi)) (w.trans (wR i).symm)⟩

theorem embeds {a : Divisor} (kind : (∃ i,a=R i) ∨ Three c a ∨ Five c a) :
    ∃ b : Block c, factor a b.val := by
  by_cases hi : ∃ b, Five c b ∧ factor a b
  · obtain ⟨b,h,ab⟩ := hi; exact ⟨⟨b,Or.inl h⟩,ab⟩
  have none (b) (hb : Five c b) : ¬factor a b := fun h => hi ⟨b,hb,h⟩
  rcases kind with single|low|high
  · by_cases lo : ∃ b, CubicBlock c b ∧ factor a b
    · obtain ⟨b,h,ab⟩ := lo; exact ⟨⟨b,Or.inr (Or.inl h)⟩,ab⟩
    · exact ⟨⟨a,Or.inr (Or.inr ⟨single,none,fun b h ab => lo ⟨b,h,ab⟩⟩)⟩,factor_self _⟩
  · exact ⟨⟨a,Or.inr (Or.inl ⟨low,none⟩)⟩,factor_self _⟩
  · exact ⟨⟨a,Or.inl high⟩,factor_self _⟩

theorem small_block (b : Block c) : wt b.val ≤ 5 := by
  rcases b.property with high|cube|one
  · exact high.1.le
  · have w := cube.1.1; omega
  · obtain ⟨i,h⟩ := one.1; rw [h,wR]; decide

theorem kills_all (e : Exact c) (T : Submodule F U) (cuts : ∀ b : Block c, T ≤ space c b.val) :
    finrank F U ≤ codim T := by
  apply separated c T
  intro x hx nz i
  let r := width (c.read i) n n
  have rank := rank_cap c i
  change r+2*finrank F U ≤ 2*(n+1)+1 at rank
  have near := e.near; have wide := e.wide
  have rn : r≤n := by omega
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl rn
  let a := lift g r s.nonzero
  have w : wt a=r := wt_lift _ s.degree
  have price : 2*fee c a≤r+1 := by change 2*cost c g (wt a) ≤ r+1; rw [w]; exact s.price
  have lower := dense c e a (by omega)
  have rs : r=0 ∨ r=1 ∨ r=3 ∨ r=5 := by
    have five : r≤5 := by omega
    omega
  let v := lift (c.enc x:P) n nz
  apply kills_square c s nz
  change factor a (mulD v v)
  by_cases zero : r=0
  · have eq := factor_eq (unit_divides a) (by rw [wunit,w,zero])
    rw [←eq]; exact unit_divides _
  have h : (∃ i, a=R i) ∨ Three c a ∨ Five c a := by
    rcases rs with h|h|h|h
    · exact (zero h).elim
    · exact Or.inl (is_rational a (w.trans h))
    · exact Or.inr (Or.inl ⟨w.trans h,by omega⟩)
    · exact Or.inr (Or.inr ⟨w.trans h,by omega⟩)
  obtain ⟨b,ab⟩ := embeds c h
  have wb := small_block c b
  exact factor_trans ab (factor_trans (member_factor c (by omega) nz (cuts b hx)) (left_mul v v))

theorem collect_blocks (I : Finset (Block c)) :
    ∃ S : Submodule F U, codim S ≤ ∑ b ∈ I, fee c b.val ∧ ∀ b ∈ I, S ≤ space c b.val := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⊤,by simp [top_cost],by simp⟩
  | @insert b I fresh ih =>
    obtain ⟨S,cs,inc⟩ := ih
    have sum := inf_cost (space c b.val) S
    refine ⟨space c b.val ⊓ S,?_,?_⟩
    · rw [Finset.sum_insert fresh]; exact sum.trans (Nat.add_le_add_left cs _)
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|rest
      · exact inf_le_left
      · exact inf_le_right.trans (inc a rest)

def high_blocks [Fintype (Block c)] : Finset (Block c) := by
  classical
  exact Finset.univ.filter (fun b => Five c b.val)

theorem price_sum (e : Exact c) [Fintype (Block c)] :
    finrank F U ≤ 2 * Fintype.card (Block c) + (high_blocks c).card := by
  classical
  have price (b : Block c) : fee c b.val ≤ 2+(if Five c b.val then 1 else 0) := by
    by_cases h : Five c b.val
    · simpa [h] using h.2
    · rw [if_neg h,add_zero]
      rcases b.property with bad|cube|single
      · exact (h bad).elim
      · exact cube.1.2
      · obtain ⟨i,eq⟩ := single.1
        have cost := ambient c (R i) (by rw [wR]; have w := e.wide; omega)
        rw [eq]; change codim (space c (R i)) ≤ 2
        rw [wR] at cost; omega
  obtain ⟨S,cs,inc⟩ := collect_blocks c Finset.univ
  have dim := kills_all c e S (fun b => inc b (Finset.mem_univ _))
  calc finrank F U ≤ ∑ b : Block c, fee c b.val := dim.trans cs
    _ ≤ ∑ b : Block c, (2 + if Five c b.val then 1 else 0) := Finset.sum_le_sum (fun b _ => price b)
    _ = _ := by simp [Finset.sum_add_distrib,high_blocks,Nat.mul_comm]

theorem card_bound (e : Exact c) [Fintype (Block c)] : Fintype.card (Block c) ≤ 11 := by
  have b := Fintype.card_le_of_injective (assign c) (inject c e)
  simpa [Slot,Fintype.card_sum] using b

theorem ceiling (e : Exact c) : finrank F U ≤ 33 := by
  classical
  letI := Fintype.ofInjective (assign c) (inject c e)
  have b := card_bound c e
  have h := Finset.card_le_univ (high_blocks c)
  have s := price_sum c e
  omega

end
end BlockCapacity

namespace NineQuintics
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n : ℕ}
variable (c : Code U m n)

def Apart (a b : Divisor) : Prop := IsCoprime a.p b.p ∧ (a.e=0 ∨ b.e=0)

theorem coprime (e : Exact c) {a b : Divisor} (ha : Five c a) (hb : Five c b) (diff : a≠b) :
    Apart a b := by
  have w : wt (meet a b)=0 := by
    by_contra! pos
    exact diff (same_five c e ha hb (by omega))
  have eq := factor_eq (unit_divides (meet a b)) (wunit.trans w.symm)
  have poly : EuclideanDomain.gcd a.p b.p=1 := (congrArg Divisor.p eq).symm
  have ex : min a.e b.e = 0 := (congrArg Divisor.e eq).symm
  constructor
  · refine ⟨EuclideanDomain.gcdA a.p b.p,EuclideanDomain.gcdB a.p b.p,?_⟩
    have id := EuclideanDomain.gcd_eq_gcd_ab a.p b.p
    rw [poly] at id
    simpa only [mul_comm] using id.symm
  · omega

theorem apart_product {a b d : Divisor} (ab : Apart a b) (ad : Apart a d) : Apart a (mulD b d) := by
  refine ⟨ab.1.mul_right ad.1,?_⟩
  change a.e=0 ∨ b.e+d.e=0
  have p := ab.2; have q := ad.2; omega

theorem combine {a b v : Divisor} (sep : Apart a b) (ha : factor a v) (hb : factor b v) :
    factor (mulD a b) v := by
  refine ⟨sep.1.mul_dvd ha.1 hb.1,?_⟩
  change a.e+b.e≤v.e
  have e := sep.2; have x := ha.2; have y := hb.2; omega

theorem product (e : Exact c) (I : Finset (Block c)) (high : ∀ b∈I, Five c b.val) :
    ∃ p : Divisor, wt p=5*I.card ∧
      (∀ b : Block c, Five c b.val → b∉I → Apart b.val p) ∧
      ∀ v, (∀ b∈I, factor b.val v) → factor p v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨trivialD,by simp,fun b _ _ => ?_,fun v _ => unit_divides v⟩
    exact ⟨isCoprime_one_right,Or.inr rfl⟩
  | @insert b I new ih =>
    have hb := high b (Finset.mem_insert_self _ _)
    obtain ⟨p,wp,dis,div⟩ := ih (fun j hj => high j (Finset.mem_insert_of_mem hj))
    refine ⟨mulD b.val p,?_,?_,?_⟩
    · rw [wt_mul,hb.1,wp,Finset.card_insert_of_notMem new,Nat.mul_succ,add_comm]
    · intro a ha outside
      have neq : a.val≠b.val := by rintro h; exact outside (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
      exact apart_product (coprime c e ha hb neq)
        (dis a ha (fun h => outside (Finset.mem_insert_of_mem h)))
    · intro v hit
      exact combine (dis b hb new) (hit _ (Finset.mem_insert_self _ _))
        (div v (fun j hj => hit _ (Finset.mem_insert_of_mem hj)))

theorem no31 (c : Code U m 48) (dim : finrank F U=31) : False := by
  classical
  have e : Exact c := ⟨by decide,by omega,by omega⟩
  letI := Fintype.ofInjective (assign c) (inject c e)
  have charge := price_sum c e
  have cap := card_bound c e
  have many : 9 ≤ (high_blocks c).card := by omega
  obtain ⟨I,subset,size⟩ := Finset.exists_subset_card_eq many
  have high (b) (hb : b∈I) : Five c b.val := (Finset.mem_filter.mp (subset hb)).2
  obtain ⟨p,wp,_,all⟩ := product c e I high
  have weight : wt p=45 := by omega
  obtain ⟨S,cs,inc⟩ := collect_blocks c I
  have price : codim S≤27 := cs.trans (calc
    ∑ b∈I,fee c b.val ≤ ∑ _b∈I,3 := Finset.sum_le_sum (fun b hb => (high b hb).2)
    _ = 27 := by simp [size])
  have embed : S ≤ space c p := by
    intro x hx
    by_cases z : (c.enc x:P)=0
    · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext z
      rw [x0]; exact Submodule.zero_mem _
    have f := all (lift (c.enc x:P) 48 z) (fun b hb =>
      member_factor c (by have h := (high b hb).1; omega) z (inc b hb hx))
    apply (mem_space c p (by omega) x).2
    have ep := f.2
    change p.e ≤ 48-(c.enc x:P).natDegree at ep
    exact ⟨f.1,by have deg := memD.mp (c.enc x).property; omega⟩
  have child := first _ _ (pack_after_cut c p.p p.nz (wt p))
  change 3*finrank F (space c p) ≤ 2*(48-wt p+1)+3 at child
  have le := Submodule.finrank_mono embed
  have ds := S.finrank_quotient_add_finrank
  change codim S + finrank F S = _ at ds
  omega

theorem absent31 : ¬ Pack 31 49 := by
  intro h
  obtain ⟨c⟩ := code_of_pack (n:=48) h
  exact no31 c (by rw [finrank_fin_fun])

theorem exact_line {k d : ℕ} (h : Pack k d) (exactRate : 5*k=3*d+8) : k≤28 := by
  have kd := input_width h
  by_contra! large
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  obtain ⟨c⟩ := code_of_pack h
  have dim : finrank F (V k)=k := by rw [finrank_fin_fun]
  have e : Exact c := ⟨by omega,by omega,by omega⟩
  have cap := ceiling c e
  rw [dim] at cap
  have pair : k=31 ∧ n=48 := by omega
  obtain ⟨rfl,rfl⟩ := pair
  exact no31 c dim

theorem improved {k d : ℕ} (h : Pack k d) (large : 29≤k) : 5*k≤3*d+7 := by
  have b := slim_rate d k h
  by_contra! fail
  exact (Nat.not_succ_le_self 28) ((exact_line h (by omega)) |> fun cap => large.trans cap)

end
end NineQuintics

namespace RelativeCuts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity NineQuintics
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 50)

theorem apart_of_zero {a b : Divisor} (w : wt (meet a b)=0) : Apart a b := by
  have eq := factor_eq (unit_divides (meet a b)) (wunit.trans w.symm)
  have poly : EuclideanDomain.gcd a.p b.p=1 := (congrArg Divisor.p eq).symm
  have ex : min a.e b.e = 0 := (congrArg Divisor.e eq).symm
  refine ⟨⟨EuclideanDomain.gcdA a.p b.p,EuclideanDomain.gcdB a.p b.p,?_⟩,by omega⟩
  have id := EuclideanDomain.gcd_eq_gcd_ab a.p b.p
  rw [poly] at id; simpa only [mul_comm] using id.symm

theorem apart_flip {a b : Divisor} (h : Apart a b) : Apart b a := ⟨h.1.symm,h.2.symm⟩

theorem apart_sub {a b d : Divisor} (ab : factor a b) (sep : Apart b d) : Apart a d := by
  obtain ⟨q,hq⟩ := ab.1
  obtain ⟨s,t,ht⟩ := sep.1
  refine ⟨⟨s*q,t,?_⟩,?_⟩
  · rw [hq] at ht
    calc s*q*a.p+t*d.p = s*(a.p*q)+t*d.p := by ring
      _ = 1 := ht
  · have p := ab.2; have h := sep.2; omega

theorem both_zero {a b z : Divisor} (s : Apart a b) (za : factor z a) (zb : factor z b) : wt z=0 := by
  obtain ⟨p,q,h⟩ := s.1
  have d : z.p ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right za.1 p) (dvd_mul_of_dvd_right zb.1 q)
  have nd := natDegree_le_of_dvd d one_ne_zero
  rw [natDegree_one] at nd
  have e1 := za.2; have e2 := zb.2; have ep := s.2
  unfold wt; omega

theorem join_away {a b d : Divisor} (ha : Apart a d) (hb : Apart b d) : Apart (join a b) d := by
  have ab : factor (join a b) (mulD a b) :=
    ⟨lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _),by change max a.e b.e ≤ a.e+b.e; omega⟩
  exact apart_sub ab (apart_flip (apart_product (apart_flip ha) (apart_flip hb)))

theorem surplus (dim : finrank F U=32) (a : Divisor) (lo : wt a≤50) :
    3*wt a≤5*fee c a+1 := by
  have h := density_with_slack c a.p a.nz lo
  change 3*wt a+5*finrank F U ≤ 5*fee c a+3*(50+1)+8 at h
  omega

theorem no_two (dim : finrank F U=32) (a : Divisor) (w : wt a=2) : 2≤fee c a := by
  by_contra! cheap
  have den := surplus c dim a (by omega)
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a + finrank F (space c a) = _ at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank F (space c a)) (50-wt a+1) at child
  apply absent31
  rwa [show finrank F (space c a)=31 by omega,w] at child

def Defect (a : Divisor) := wt a=7 ∧ fee c a=4

theorem defect (dim : finrank F U=32) {a : Divisor} (lo : wt a≤10) (cheap : 5*fee c a < 3*wt a) :
    Defect c a := by
  have den := surplus c dim a (by omega)
  by_cases two : wt a=2
  · have cut := no_two c dim a two; omega
  · constructor <;> omega

theorem submod {a b : Divisor} (small : wt a+wt b≤50) :
    fee c (meet a b)+fee c (join a b) ≤ fee c a+fee c b := by
  have w := weight_sum a b
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have bound := codim_anti incl
  have sum := codim_sum (space c a) (space c b)
  rw [←space_join c (by omega : wt a≤50) (by omega : wt b≤50) (by omega)] at sum
  change fee c (meet a b) ≤ _ at bound
  change _ + fee c (join a b) = fee c a + fee c b at sum
  omega

theorem unique (dim : finrank F U=32) {a b : Divisor} (ha : Defect c a) (hb : Defect c b) : a=b := by
  obtain ⟨wa,ca⟩ := ha; obtain ⟨wb,cb⟩ := hb
  have w := weight_sum a b; have wm := factor_wt (meet_left a b)
  have j := surplus c dim (join a b) (by omega)
  have sum := submod c (a:=a) (b:=b) (by omega)
  have d := defect c dim (a:=meet a b) (by omega) (by omega)
  exact (factor_eq (meet_left a b) (d.1.trans wa.symm)).symm.trans
    (factor_eq (meet_right a b) (d.1.trans wb.symm))

/-- Empty means the unit divisor. Otherwise use the unique weight-seven defect. -/
structure Region (d : Divisor) : Prop where
  shape : d=trivialD ∨ Defect c d
  dense : ∀ a, wt a≤10 → Apart a d → 3*wt a≤5*fee c a
  captures : ∀ a, Defect c a → a=d

theorem region (dim : finrank F U=32) : ∃ d, Region c d := by
  by_cases existsD : ∃ d, Defect c d
  · obtain ⟨d,hd⟩ := existsD
    refine ⟨d,Or.inr hd,?_,fun a ha => unique c dim ha hd⟩
    intro a lo away
    by_contra! cheap
    have eq := unique c dim (defect c dim lo cheap) hd
    rw [eq] at away
    have z := both_zero away (factor_self d) (factor_self d)
    have w := hd.1; omega
  · refine ⟨trivialD,Or.inl rfl,?_,fun a ha => (existsD ⟨a,ha⟩).elim⟩
    intro a lo _
    by_contra! cheap
    exact existsD ⟨a,defect c dim lo cheap⟩

theorem contained_or_away (dim : finrank F U=32) {d a : Divisor} (area : Region c d)
    (kind : Five c a ∨ Three c a ∨ wt a=1) : factor a d ∨ Apart a d := by
  rcases area.shape with rfl|hd
  · exact Or.inr ⟨isCoprime_one_right,Or.inr rfl⟩
  obtain ⟨wd,cd⟩ := hd
  by_cases zero : wt (meet a d)=0
  · exact Or.inr (apart_of_zero zero)
  have size : wt a≤5 := by rcases kind with h|h|h <;> first | omega | have w := h.1; omega
  have lm := factor_wt (meet_left a d)
  have w := weight_sum a d
  have g := surplus c dim (meet a d) (by omega)
  have j := surplus c dim (join a d) (by omega)
  have sub := submod c (a:=a) (b:=d) (by omega)
  have no2 := no_two c dim (meet a d)
  have iw : wt (meet a d)=wt a := by
    rcases kind with ⟨wa,ca⟩|⟨wa,ca⟩|wa
    · have choices : wt (meet a d)=1 ∨ wt (meet a d)=2 ∨ wt (meet a d)=3 ∨ wt (meet a d)=4 ∨ wt (meet a d)=5 := by omega
      rcases choices with h|h|h|h|h <;> omega
    · have choices : wt (meet a d)=1 ∨ wt (meet a d)=2 ∨ wt (meet a d)=3 := by omega
      rcases choices with h|h|h <;> omega
    · omega
  exact Or.inl (factor_eq (meet_left a d) iw ▸ meet_right a d)

end
end RelativeCuts

namespace AwayBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 50) {d : Divisor}

abbrev Away (c : Code U m 50) (d : Divisor) := {b : Block c // Apart b.val d}
abbrev form (b : Away c d) := b.val.val

theorem budget (area : Region c d) (a b : Away c d) : PairBudget c (form c a) (form c b) := by
  have wa := small_block c a.val; have wb := small_block c b.val
  let x := form c a; let y := form c b
  have sum : wt x+wt y≤10 := Nat.add_le_add wa wb
  change PairBudget c x y
  have w := weight_sum x y
  exact ⟨area.dense _ (by omega) (apart_sub (meet_left x y) a.property),
    area.dense _ (by omega) (join_away a.property b.property),submod c (by omega)⟩

def slot (b : Away c d) := assign c b.val

theorem slot_inj (area : Region c d) : Function.Injective (slot c (d:=d)) := by
  intro a b eq
  have ha : factor (place (slot c a)) (form c a) := Classical.choose_spec (has_slot c a.val.property)
  have hb : factor (place (slot c b)) (form c b) := Classical.choose_spec (has_slot c b.val.property)
  rw [←eq] at hb
  exact Subtype.ext (Subtype.ext (same_block_at c (budget c area a b) (budget c area b a)
    a.val.property b.val.property (place_positive _) ha hb))

theorem apart_of_ne (area : Region c d) {a b : Away c d} (ne : a≠b) : Apart (form c a) (form c b) := by
  apply apart_of_zero
  by_contra! pos
  apply ne
  exact Subtype.ext (Subtype.ext (same_block_at c (budget c area a b) (budget c area b a)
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

theorem actual (dim : finrank F U=32) (area : Region c d) (i : Fin m) :
    ∃ (r : ℕ) (g : P) (s : Support c i g r), (factor (lift g r s.nonzero) d ∨
      ∃ b : Away c d, factor (lift g r s.nonzero) (form c b)) := by
  let r := width (c.read i) 50 50
  have rank := rank_cap c i
  change r+2*finrank F U ≤ 2*(50+1)+1 at rank
  have rn : r≤50 := by omega
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl rn
  let a := lift g r s.nonzero
  have w : wt a=r := wt_lift _ s.degree
  have price : 2*fee c a ≤ r+1 := by change 2*cost c g (wt a) ≤ r+1; rw [w]; exact s.price
  have low := surplus c dim a (by omega)
  have no2 := no_two c dim a
  have ranks : r=0 ∨ r=1 ∨ r=3 ∨ r=5 ∨ r=7 := by
    have limit : r≤7 := by omega
    have opts : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    rcases opts with h|h|h|h|h|h|h|h <;> omega
  refine ⟨r,g,s,?_⟩
  change factor a d ∨ _
  by_cases zero : r=0
  · have eq := factor_eq (unit_divides a) (by rw [wunit,w,zero]); rw [←eq]; exact Or.inl (unit_divides _)
  by_cases seven : r=7
  · have bad : Defect c a := ⟨w.trans seven,by omega⟩
    rw [area.captures a bad]; exact Or.inl (factor_self _)
  have kind : (∃ i,a=R i) ∨ Three c a ∨ Five c a := by
    rcases ranks with h|h|h|h|h
    · exact (zero h).elim
    · exact Or.inl (is_rational a (w.trans h))
    · exact Or.inr (Or.inl ⟨w.trans h,by omega⟩)
    · exact Or.inr (Or.inr ⟨w.trans h,by omega⟩)
    · exact (seven h).elim
  obtain ⟨b,ab⟩ := embeds c kind
  have tag : Five c b.val ∨ Three c b.val ∨ wt b.val=1 := by
    rcases b.property with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · obtain ⟨i,hi⟩ := h.1; exact Or.inr (Or.inr (hi ▸ wR i))
  rcases contained_or_away c dim area tag with inside|away
  · exact Or.inl (factor_trans ab inside)
  · exact Or.inr ⟨⟨b,away⟩,ab⟩

theorem joint (dim : finrank F U=32) (area : Region c d) (T : Submodule F U)
    (inc : ∀ b : Away c d, T≤space c (form c b)) : 32≤codim T+fee c d := by
  let S := T ⊓ space c d
  have dw : wt d≤50 := by rcases area.shape with rfl|h; simp; have w := h.1; omega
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
end AwayBlocks

namespace AwayCounts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts AwayBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 50) {d : Divisor}

theorem family {ι : Type} (I : Finset ι) (f : ι → Submodule F U) :
    ∃ S : Submodule F U, codim S ≤ ∑ b∈I,codim (f b) ∧ ∀ b∈I, S≤f b := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨⊤,by simp [top_cost],by simp⟩
  | @insert b I fresh ih =>
    obtain ⟨S,cs,inc⟩ := ih
    refine ⟨f b ⊓ S,?_,?_⟩
    · rw [Finset.sum_insert fresh]; exact (inf_cost _ _).trans (Nat.add_le_add_left cs _)
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact inf_le_left
      · exact inf_le_right.trans (inc a h)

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

theorem totals (dim : finrank F U=32) (area : Region c d) [Fintype (Away c d)] :
    Fintype.card (Away c d)=(Highs c (d:=d)).card+(Cubes c (d:=d)).card+(Singles c (d:=d)).card ∧
    Fintype.card (Away c d)≤11 ∧
    32≤fee c d+3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card := by
  classical
  have card : Fintype.card (Away c d) ≤ 11 := by
    simpa [Slot,Fintype.card_sum] using Fintype.card_le_of_injective (slot c) (slot_inj c area)
  obtain ⟨S,cs,inc⟩ := family (U:=U) Finset.univ (fun b : Away c d => space c (form c b))
  have enough := joint c dim area S (fun b => inc b (Finset.mem_univ _))
  have a := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (b : Away c d) _ => (indicators c b).1)
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun (b : Away c d) _ => (indicators c b).2)
  simp only [indicator,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,Nat.cast_id] at a p
  change (Highs c (d:=d)).card + (Cubes c (d:=d)).card + (Singles c (d:=d)).card = _ at a
  change (∑ b : Away c d, fee c (form c b)) ≤ 3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card at p
  change codim S ≤ ∑ b : Away c d, fee c (form c b) at cs
  exact ⟨a.symm,card,by omega⟩

theorem aggregate (area : Region c d) (I : Finset (Away c d)) :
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
      exact apart_product (apart_of_ne c area neq) (dis a (fun h => outside (Finset.mem_insert_of_mem h)))
    · intro v hit
      exact combine (dis b new) (hit _ (Finset.mem_insert_self _ _))
        (div v (fun j hj => hit _ (Finset.mem_insert_of_mem hj)))

theorem degree_test (dim : finrank F U=32) (area : Region c d) (I : Finset (Away c d)) :
    let w := wt d + ∑ b∈I,wt (form c b)
    let h := fee c d + ∑ b∈I,fee c (form c b)
    (w≤50 → 96 ≤ 2*(51-w)+3+3*h) ∧ (50<w → 32≤h) := by
  classical
  dsimp only
  obtain ⟨p,wp,dp,_,div⟩ := aggregate c area I
  obtain ⟨T,ct,inc⟩ := family (U:=U) I (fun b => space c (form c b))
  let S := space c d ⊓ T
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have ci := inf_cost (space c d) T
  change codim S ≤ fee c d+codim T at ci
  change codim T ≤ ∑ b∈I,fee c (form c b) at ct
  have wd : wt d≤50 := by rcases area.shape with rfl|h; simp; have w := h.1; omega
  have force (x) (hx : x∈S) (nz : (c.enc x:P)≠0) :
      factor (mulD d p) (lift (c.enc x:P) 50 nz) := by
    exact combine dp (member_factor c wd nz hx.1) (div _ (fun b hb =>
      member_factor c (by have h : wt (form c b)≤5 := small_block c b.val; omega) nz (inc b hb hx.2)))
  have w := wt_mul d p
  constructor
  · intro lo
    have wl : wt (mulD d p)≤50 := by omega
    have embed : S≤space c (mulD d p) := by
      intro x hx
      by_cases z : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext z
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx z
      apply (mem_space c _ wl x).2
      have ep := f.2
      change (mulD d p).e ≤ 50-(c.enc x:P).natDegree at ep
      exact ⟨f.1,by have nd := memD.mp (c.enc x).property; omega⟩
    have child := first _ _ (pack_after_cut c (mulD d p).p (mulD d p).nz (wt (mulD d p)))
    change 3*finrank F (space c (mulD d p)) ≤ 2*(50-wt (mulD d p)+1)+3 at child
    have le := Submodule.finrank_mono embed
    omega
  · intro large
    have impossible := separated c S (by
      intro x hx nz i
      have h := factor_wt (force x hx nz)
      rw [wt_lift nz (c.enc x).property] at h
      omega)
    omega

end
end AwayCounts

namespace SepticCounts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts AwayBlocks AwayCounts
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 50) {d : Divisor}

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

theorem counts (dim : finrank F U=32) (area : Region c d) [Fintype (Away c d)] :
    Defect c d ∧ Fintype.card (Away c d)=11 ∧ (Highs c (d:=d)).card=6 ∧
    (Cubes c (d:=d)).card=5 ∧ (Singles c (d:=d)).card=0 := by
  have ⟨n,small,capacity⟩ := totals c dim area
  have test (u v : ℕ) (hu : u≤(Highs c (d:=d)).card) (hv : v≤(Cubes c (d:=d)).card) :
      (wt d+5*u+3*v≤50 → 96≤2*(51-(wt d+5*u+3*v))+3+3*(fee c d+3*u+2*v)) ∧
      (50<wt d+5*u+3*v → 32≤fee c d+3*u+2*v) := by
    obtain ⟨I,wi,ci⟩ := selection c u v hu hv
    obtain ⟨lower,beyond⟩ := degree_test c dim area I
    constructor
    · intro lo
      have h := lower (by omega)
      omega
    · intro hi
      have h := beyond (by omega)
      omega
  have defect : Defect c d := by
    rcases area.shape with h|h
    · have w : wt d=0 := h ▸ wunit
      have fee0 := ambient c d (by omega : wt d≤50)
      change fee c d≤wt d at fee0
      have t := (test 10 0 (by omega) (by omega)).1 (by omega)
      omega
    · exact h
  have ⟨weight,price⟩ := defect
  have max7 : (Highs c (d:=d)).card≤7 := by
    by_contra! large
    have t := (test 8 0 large (by omega)).1 (by omega)
    omega
  have max6 : (Highs c (d:=d)).card≤6 := by
    by_contra! large
    have t := (test 7 3 large (by omega)).2 (by omega)
    omega
  exact ⟨defect,by omega,by omega,by omega,by omega⟩

theorem avoid (dim : finrank F U=32) (area : Region c d) (s : Slot) : ¬factor (place s) d := by
  classical
  letI := Fintype.ofInjective (slot c (d:=d)) (slot_inj c area)
  have card := (counts c dim area).2.1
  have eq : Fintype.card (Away c d) = Fintype.card Slot := by simpa [Slot,Fintype.card_sum] using card
  have sur := (Fintype.bijective_iff_injective_and_card (slot c (d:=d))).2 ⟨slot_inj c area,eq⟩
  obtain ⟨b,rfl⟩ := sur.2 s
  have hit : factor (place (slot c b)) (form c b) := Classical.choose_spec (has_slot c b.val.property)
  intro bad
  have zero := both_zero b.property hit bad
  have p := place_positive (slot c b)
  omega

end
end SepticCounts

namespace SepticField
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts AwayBlocks AwayCounts SepticCounts
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
variable (c : Code U m 50) {d : Divisor}

theorem septic (dim : finrank F U=32) (area : Region c d) : d.p.natDegree=7 ∧ Irreducible d.p := by
  classical
  letI := Fintype.ofInjective (slot c (d:=d)) (slot_inj c area)
  have wd := (counts c dim area).1.1
  have no := avoid c dim area
  have infP : (R 2).p=1 := val_one_bits 1
  have infE : (R 2).e=1 := by have t := wR 2; unfold wt at t; simpa [infP] using t
  have zero : d.e=0 := by
    by_contra! pos
    apply no (.inl 2)
    change factor (R 2) d
    exact ⟨infP ▸ one_dvd _,by rw [infE]; omega⟩
  have deg : d.p.natDegree=7 := by simpa [wt,zero] using wd
  have exclude (a : Divisor) (f : factor a d)
      (odd : wt a=1 ∨ wt a=3 ∨ wt a=5) : False := by
    rcases odd with w|w|w
    · obtain ⟨i,rfl⟩ := is_rational a w
      exact no (.inl i) f
    · rcases rational_or_cubic a w with ⟨i,h⟩|⟨i,rfl⟩
      · exact no (.inl i) (factor_trans h f)
      · exact no (.inr (.inl i)) f
    · rcases high_cover a w with ⟨i,h⟩|⟨i,_,h⟩|⟨i,rfl⟩
      · exact no (.inl i) (factor_trans h f)
      · exact no (.inr (.inl i)) (factor_trans h f)
      · exact no (.inr (.inr i)) f
  refine ⟨deg,⟨fun h => ?_,?_⟩⟩
  · have h0 := natDegree_eq_zero_of_isUnit h; omega
  · intro a b eq
    by_contra! nonunits
    have nz := d.nz
    rw [eq] at nz
    have az : a≠0 := left_ne_zero_of_mul nz
    have bz : b≠0 := right_ne_zero_of_mul nz
    have pos (q : P) (qn : q≠0) (nu : ¬IsUnit q) : 0<q.natDegree := by
      by_contra! h
      exact nu ((eq_one_of_monic_natDegree_zero (monic₂ qn) (by omega)) ▸ isUnit_one)
    have pa := pos a az nonunits.1
    have pb := pos b bz nonunits.2
    have sum := congrArg natDegree eq
    rw [natDegree_mul az bz] at sum
    let A : Divisor := ⟨a,0,az⟩
    let B : Divisor := ⟨b,0,bz⟩
    have aw : wt A=a.natDegree := Nat.add_zero _
    have bw : wt B=b.natDegree := Nat.add_zero _
    have deniedA := exclude A ⟨⟨b,eq⟩,Nat.zero_le _⟩
    have deniedB := exclude B ⟨⟨a,eq.trans (mul_comm _ _)⟩,Nat.zero_le _⟩
    have odd : (wt A=1 ∨ wt A=3 ∨ wt A=5) ∨ (wt B=1 ∨ wt B=3 ∨ wt B=5) := by
      have opts : a.natDegree=1 ∨ a.natDegree=2 ∨ a.natDegree=3 ∨ a.natDegree=4 ∨ a.natDegree=5 ∨ a.natDegree=6 := by omega
      rcases opts with h|h|h|h|h|h <;> omega
    exact odd.elim deniedA deniedB

theorem kills_septic {i : Fin m} {r : ℕ} {g : P} (s : Support c i g r)
    (wd : wt d=7) (inside : factor (lift g r s.nonzero) d) :
    ∀ q∈D 93,c.read i (d.p*q)=0 := by
  obtain ⟨⟨a,ha⟩,hei⟩ := inside
  change d.p=g*a at ha
  have nz : a≠0 := fun h => d.nz (by rw [ha,h,mul_zero])
  have sum := congrArg natDegree ha
  rw [natDegree_mul s.nonzero nz] at sum
  have hg := memD.mp s.degree
  change r-g.natDegree≤d.e at hei
  unfold wt at wd
  intro q hq
  rw [ha,mul_assoc]
  apply s.kills
  apply memD.mpr
  have qdeg := memD.mp hq
  have deg := natDegree_mul_le (p:=a) (q:=q)
  omega

theorem residual (dim : finrank F U=32) (area : Region c d) :
    ∃ (S : Submodule F U) (C : Code S m 50), 4≤finrank F S ∧
      ∀ i q, q∈D 93 → C.read i (d.p*q)=0 := by
  classical
  letI := Fintype.ofInjective (slot c (d:=d)) (slot_inj c area)
  obtain ⟨defect,card,high,cube,single⟩ := counts c dim area
  obtain ⟨T,ct,inc⟩ := family (U:=U) Finset.univ (fun b : Away c d => space c (form c b))
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (b : Away c d) _ => (indicators c b).2)
  simp only [indicator,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at bound
  change (∑ b : Away c d,fee c (form c b)) ≤ 3*(Highs c (d:=d)).card+2*(Cubes c (d:=d)).card+(Singles c (d:=d)).card at bound
  change codim T ≤ ∑ b : Away c d,fee c (form c b) at ct
  have ds := T.finrank_quotient_add_finrank
  change codim T+finrank F T=finrank F U at ds
  let K (i : Fin m) := ∀ q∈D 93,c.read i (d.p*q)=0
  have zero (i : Fin m) (bad : ¬K i) (x : T) : c.bits x.val i=0 := by
    obtain ⟨r,g,s,inside|⟨b,outside⟩⟩ := actual c dim area i
    · exact (bad (kills_septic c s defect.1 inside)).elim
    by_cases z : (c.enc x.val:P)=0
    · have x0 : x.val=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext z
      rw [x0,map_zero]; rfl
    apply kills_square c s z
    have lo : wt (form c b)≤5 := small_block c b.val
    have f := member_factor c (by omega : wt (form c b)≤50) z (inc b (Finset.mem_univ _) x.property)
    exact factor_trans (factor_trans outside f) (left_mul _ _)
  let C : Code T m 50 := {
    enc := c.enc.comp T.subtype
    enc_inj := c.enc_inj.comp Subtype.val_injective
    bits := c.bits.comp T.subtype
    bits_inj := c.bits_inj.comp Subtype.val_injective
    read := fun i => if K i then c.read i else 0
    exact_prod := by
      intro i x y
      change (if K i then c.read i else 0) ((c.enc x.val:P)*(c.enc y.val:P))=c.bits x.val i*c.bits y.val i
      split_ifs with hi
      · exact c.exact_prod _ _ _
      · rw [zero i hi x,zero_mul]; rfl }
  refine ⟨T,C,by omega,?_⟩
  intro i q hq
  change (if K i then c.read i else 0) (d.p*q)=0
  split_ifs with hi
  · exact hi q hq
  · rfl

include c in
theorem no32 (dim : finrank F U=32) : False := by
  obtain ⟨d,area⟩ := region c dim
  obtain ⟨degree,irr⟩ := septic c dim area
  obtain ⟨S,C,dimS,kills⟩ := residual c dim area
  obtain ⟨e,p,pick,hw,add,rep⟩ := normalize C dimS
  have mon := monic₂ d.nz
  have bound := B_b8be82b2c874352f514578e03c52ec7bc2234bd5538b94117ead6090604a537c.FieldPacking.result.2
    4 (by decide) d.p mon irr e p hw.1 (fun x y i => congrFun (add x y) i)
  have impossible := bound (by
    intro x y i
    let a := e x * e y
    have short (x) : (e x).natDegree≤50 := memD.mp (mem_degreeLT.mpr
      ((degree_lt_iff_coeff_zero _ _).mpr (hw.2.1 x)) : e x∈D 50)
    have w := natDegree_mul_le (p:=e x) (q:=e y)
    have dx := short x; have dy := short y
    have quot : a /ₘ d.p ∈ D 93 := by
      apply memD.mpr
      rw [natDegree_divByMonic a mon,degree]
      change (e x*e y).natDegree-7≤93
      omega
    have hz := kills (pick i) _ quot
    have calcP := congrFun (add (a %ₘ d.p) (d.p*(a /ₘ d.p))) i
    rw [modByMonic_add_div] at calcP
    change p a i=p (a %ₘ d.p) i+p (d.p*(a /ₘ d.p)) i at calcP
    rw [rep (d.p*_) i,hz,add_zero] at calcP
    exact calcP.symm.trans (hw.2.2 x y i))
  omega

theorem absent32 : ¬Pack 32 51 := by
  intro h
  obtain ⟨c⟩ := code_of_pack (n:=50) h
  exact no32 c (by rw [finrank_fin_fun])

end
end SepticField

namespace LocalCeiling
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity NineQuintics
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n : ℕ}
variable (c : Code U m n)

theorem local_ceiling (wide : 10≤n) (ranks : ∀ i,width (c.read i) n n≤10)
    (density : ∀ a, wt a≤10 → 3*wt a≤5*fee c a) : finrank F U≤33 := by
  classical
  have pair (a b : Block c) : PairBudget c a.val b.val := by
    have aw := small_block c a; have bw := small_block c b
    have w := weight_sum a.val b.val
    refine ⟨density _ (by omega),density _ (by omega),?_⟩
    have incl : space c a.val ⊔ space c b.val ≤ space c (meet a.val b.val) :=
      sup_le (space_anti c (meet_left _ _) (by omega)) (space_anti c (meet_right _ _) (by omega))
    have bound := codim_anti incl
    have sum := codim_sum (space c a.val) (space c b.val)
    rw [←space_join c (by omega : wt a.val≤n) (by omega : wt b.val≤n) (by omega)] at sum
    exact (Nat.add_le_add_right bound _).trans_eq sum
  have inj : Function.Injective (assign c) := by
    intro a b eq
    have ha : factor (place (assign c a)) a.val := Classical.choose_spec (has_slot c a.property)
    have hb : factor (place (assign c b)) b.val := Classical.choose_spec (has_slot c b.property)
    rw [←eq] at hb
    exact Subtype.ext (same_block_at c (pair a b) (pair b a) a.property b.property
      (place_positive _) ha hb)
  letI := Fintype.ofInjective (assign c) inj
  have card : Fintype.card (Block c)≤11 := by
    simpa [Slot,Fintype.card_sum] using Fintype.card_le_of_injective (assign c) inj
  obtain ⟨S,cs,inc⟩ := collect_blocks c Finset.univ
  have feeBound (b : Block c) : fee c b.val≤3 := by
    rcases b.property with hi|cu|si
    · exact hi.2
    · exact cu.1.2.trans (by decide)
    · obtain ⟨i,h⟩ := si.1
      rw [h]
      exact (ambient c (R i) (by rw [wR]; omega)).trans (by rw [wR]; decide)
  have totalFee := Finset.sum_le_sum (s:=Finset.univ) (fun (b : Block c) _ => feeBound b)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at totalFee
  have cap := separated c S (by
    intro x hx nz i
    let r := width (c.read i) n n
    have lo : r≤10 := ranks i
    obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl (by omega)
    let a := lift g r s.nonzero
    have w : wt a=r := wt_lift _ s.degree
    have price : 2*fee c a≤r+1 := by change 2*cost c g (wt a)≤r+1; rw [w]; exact s.price
    have den := density a (by omega)
    have opts : r=0 ∨ r=1 ∨ r=3 ∨ r=5 := by
      have limit : r≤5 := by omega
      omega
    let v := lift (c.enc x:P) n nz
    apply kills_square c s nz
    change factor a (mulD v v)
    rcases opts with h|h|h|h
    · have eq := factor_eq (unit_divides a) (by rw [wunit,w,h])
      rw [←eq]; exact unit_divides _
    all_goals
      have kind : (∃ i,a=R i) ∨ Three c a ∨ Five c a := by
        first | exact Or.inl (is_rational a (w.trans h))
              | exact Or.inr (Or.inl ⟨w.trans h,by omega⟩)
              | exact Or.inr (Or.inr ⟨w.trans h,by omega⟩)
      obtain ⟨b,ab⟩ := embeds c kind
      exact factor_trans (factor_trans ab (member_factor c ((small_block c b).trans (by omega))
        nz (inc b (Finset.mem_univ _) hx))) (left_mul v v))
  omega

theorem cheap {k n : ℕ} (h : Pack k (n+1)) (large : 34≤k) (floor : 10≤n)
    (near : n+3≤2*k) (slack : 3*(n+1)+8≤5*k+2) :
    ∃ t z, t≤10 ∧ 5*z<3*t ∧ 3*t+5*k≤5*z+3*(n+1)+7 ∧ Pack (k-z) (n-t+1) := by
  obtain ⟨c⟩ := code_of_pack h
  have dim : finrank F (V k)=k := by rw [finrank_fin_fun]
  have ranks (i) : width (c.read i) n n≤10 := by
    let r := width (c.read i) n n
    have rc := rank_cap c i
    change r+2*finrank F (V k)≤2*(n+1)+1 at rc
    have rn : r≤n := by omega
    obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl rn
    have den := density_with_slack c g s.nonzero rn
    have price := s.price
    change 3*r+5*finrank F (V k) ≤ 5*cost c g r+3*(n+1)+8 at den
    change r≤10; omega
  have bad : ∃ a,wt a≤10 ∧ 5*fee c a<3*wt a := by
    by_contra! good
    have cap := local_ceiling c floor ranks good
    omega
  obtain ⟨a,lo,low⟩ := bad
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+ finrank F (space c a)=finrank F (V k) at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank F (space c a)) (n-wt a+1) at child
  have rate := improved child (by omega)
  exact ⟨_,_,lo,low,by omega,by rwa [show k-fee c a=finrank F (space c a) by omega]⟩

end
end LocalCeiling

namespace IndependentFrontier
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 NineQuintics LocalCeiling
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedRange

theorem tight {k n : ℕ} (large : 34≤k) (floor : 10≤n) (near : n+3≤2*k)
    (line : 5*k=3*(n+1)+7) : ¬Pack k (n+1) := by
  intro p
  obtain ⟨t,z,_,negative,rate,_⟩ := cheap p large floor near (by omega)
  omega

theorem adjacent {k n : ℕ} (large : 34≤k) (floor : 10≤n) (near : n+3≤2*k)
    (line : 5*k+1=3*(n+1)+7) (p : Pack k (n+1)) :
    Pack (k-1) (n-2+1) ∨ Pack (k-4) (n-7+1) := by
  obtain ⟨t,z,small,negative,rate,child⟩ := cheap p large floor near (by omega)
  have opts : (t=2 ∧ z=1) ∨ (t=7 ∧ z=4) := by omega
  rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl child
  · exact Or.inr child

theorem rate (d : ℕ) : ∀ k, 29≤k → Pack k d → 7*k≤4*d+19 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k enough p
    have general := improved p enough
    by_contra! fail
    by_cases high : 40≤k
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
      obtain ⟨c⟩ := code_of_pack p
      have six : ∃ i,6≤width (c.read i) n n := by
        by_contra! small
        have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
        rw [finrank_fin_fun] at cap
        omega
      obtain ⟨r,s,lo,hi,loss,child⟩ := step c (by omega) six
      have weak := slim_rate _ _ child
      have bound := ih _ (by omega : n-r+1<n+1) s (by omega) child
      by_cases six : r=6 <;> omega
    · have pairs : (k=32 ∧ d=51) ∨ (k=35 ∧ d=56) ∨ (k=36 ∧ d=58) ∨
          (k=38 ∧ d=61) ∨ (k=39 ∧ d=63) := by
        have cases : k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 := by omega
        rcases cases with h|h|h|h|h|h|h|h|h|h|h <;> omega
      have no35 : ¬Pack 35 56 := tight (n:=55) (by decide) (by decide) (by decide) (by decide)
      have no38 : ¬Pack 38 61 := tight (n:=60) (by decide) (by decide) (by decide) (by decide)
      rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact SepticField.absent32 p
      · exact no35 p
      · exact (adjacent (n:=57) (by decide) (by decide) (by decide) (by decide) p).elim no35 SepticField.absent32
      · exact no38 p
      · exact (adjacent (n:=62) (by decide) (by decide) (by decide) (by decide) p).elim no38 no35

theorem widen {k a b : ℕ} (h : Pack k a) (le : a≤b) : Pack k b := by
  obtain ⟨e,p,⟨ae,bound,prod⟩,ap⟩ := h
  exact ⟨e,p,⟨ae,fun x i hi => bound x i (le.trans hi),prod⟩,ap⟩

theorem witness {k d : ℕ} (lo : 30≤k) (hi : k≤64) (bound : 2*k-12≤d) : Pack k d := by
  obtain ⟨e,p,ae,ap,degree,prod⟩ := result k lo hi
  exact widen ⟨e,p,⟨ae,degree,prod⟩,ap⟩ bound

theorem exact31 (d : ℕ) : Pack 31 d ↔ 50≤d := by
  constructor
  · intro p; have h := improved p (by decide); omega
  · exact witness (k:=31) (d:=d) (by decide) (by decide)

theorem exact32 (d : ℕ) : Pack 32 d ↔ 52≤d := by
  constructor
  · intro p; have h := rate d 32 (by decide) p; omega
  · exact witness (k:=32) (d:=d) (by decide) (by decide)

theorem width64 {d : ℕ} (p : Pack 64 d) : 108≤d := by
  have h := rate d 64 (by decide) p; omega

end
end IndependentFrontier

#print axioms IndependentFrontier.exact31
#print axioms IndependentFrontier.exact32
#print axioms IndependentFrontier.rate
#print axioms IndependentFrontier.width64

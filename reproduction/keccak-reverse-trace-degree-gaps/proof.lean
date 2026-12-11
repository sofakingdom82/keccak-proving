import Init
import EthLib.Cryptography.Proofs.Hash.Keccak.Linear
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
namespace B_3086878fec277bf80d2fa947c68114f91c2cc82af7b869d33eadc20784438a0c
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- The affine-wire language and degree space reuse ETHPQ PRs 511 and 519.
-- Boolean cube coefficients follow using-system (PR 476) and PR 519.
-- The inverse chi row identity is credited in ETHPQ PR 512 (KeccakTools).
-- The trace degree gaps, their independent gate charges, and the actual
-- EthLib reverse-trace bound from observations are established below.
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace SaturatedDegree
abbrev F := ZMod 2
abbrev Sig (X : Type) := X → F

variable {X : Type} (A : Submodule F (Sig X)) (g : Nat → Sig X)

/-- All affine combinations available after the first m AND gates. -/
def Wire (m : Nat) (f : Sig X) : Prop :=
  ∀ P : Sig X → Prop, (∀ a ∈ A, P a) → (∀ i < m, P (g i)) →
    (∀ a b, P a → P b → P (a+b)) → P f

theorem wireBase {a : Sig X} (ha : a ∈ A) (m : Nat) : Wire A g m a :=
  fun _ base _ _ => base a ha

theorem wireGate {i m : Nat} (h : i < m) : Wire A g m (g i) :=
  fun _ _ gate _ => gate i h

theorem wireAdd {m : Nat} {a b : Sig X} (ha : Wire A g m a) (hb : Wire A g m b) :
    Wire A g m (a+b) := fun P base gate add => add a b (ha P base gate add) (hb P base gate add)

end SaturatedDegree
namespace SaturatedDegree
variable {X : Type} (A : Submodule F (Sig X)) (g : Nat → Sig X)

/-- Linear combinations of products of at most d affine input forms. -/
def Deg (d : Nat) : Submodule F (Sig X) :=
  Submodule.span F {f | ∃ w : List (Sig X), w.length ≤ d ∧ (∀ a ∈ w, a ∈ A) ∧ f=w.prod}

theorem prodMem {d : Nat} (w : List (Sig X)) (len : w.length≤d) (hw : ∀ a ∈ w,a∈A) :
    w.prod ∈ Deg A d := Submodule.subset_span ⟨w,len,hw,rfl⟩

theorem degreeMono {d e : Nat} (h : d≤e) : Deg A d ≤ Deg A e := by
  apply Submodule.span_mono
  rintro f ⟨w,hw,ha,rfl⟩
  exact ⟨w,hw.trans h,ha,rfl⟩

end SaturatedDegree
namespace SaturatedDegree
open Module
open scoped BigOperators
variable {X : Type} [Fintype X] [Nonempty X] (A : Submodule F (Sig X)) (g : Nat → Sig X)

def available (m : Nat) : Submodule F (Sig X) where
  carrier := {f | Wire A g m f}
  zero_mem' := wireBase A g A.zero_mem m
  add_mem' := wireAdd A g
  smul_mem' := by
    intro c f hf
    have cases : ∀ v : F,v=0 ∨ v=1 := by decide
    rcases cases c with rfl|rfl
    · simpa using wireBase A g A.zero_mem m
    · simpa using hf

def component {r : Nat} (Y : Fin r → Sig X) : (Fin r → F) →ₗ[F] Sig X where
  toFun b := ∑ i,b i • Y i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

end SaturatedDegree
namespace SaturatedDegree
namespace BooleanDegree
open Finset Submodule
abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Value (n : ℕ) := Cube n → F
variable {n : ℕ}
def mon (a t : Cube n) : F := if a⊆t then 1 else 0
def low (n d : ℕ) : Submodule F (Value n) := span F (Set.range fun a : {t : Cube n // t.card≤d} => mon a.val)
theorem basis {a : Cube n} {d : ℕ} (size : a.card≤d) : mon a∈low n d := subset_span ⟨⟨a,size⟩,rfl⟩
theorem mono {d e : ℕ} (le : d≤e) : low n d≤low n e := by
  apply span_le.mpr; rintro _ ⟨a,rfl⟩; exact basis (a.property.trans le)
theorem monMul (a b : Cube n) : mon a*mon b=mon (a∪b) := by
  funext t
  by_cases ha : a⊆t <;> by_cases hb : b⊆t <;> simp [mon,Finset.union_subset_iff,ha,hb]
theorem one (n d : ℕ) : (1:Value n)∈low n d := by
  rw [←show mon ∅=(1:Value n) from funext fun x => by simp [mon]]
  exact basis (by simp)
theorem product {f g : Value n} {a b : ℕ} (hf : f∈low n a) (hg : g∈low n b) : f*g∈low n (a+b) := by
  induction hf using span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    induction hg using span_induction with
    | mem y hy =>
      obtain ⟨q,rfl⟩ := hy; rw [monMul]
      exact basis ((Finset.card_union_le ..).trans (Nat.add_le_add p.property q.property))
    | zero => simp
    | add _ _ _ _ hx hy => simpa [mul_add] using (low n _).add_mem hx hy
    | smul _ _ _ hx => simpa [mul_smul_comm] using (low n _).smul_mem _ hx
  | zero => simp
  | add _ _ _ _ hx hy => simpa [add_mul] using (low n _).add_mem hx hy
  | smul _ _ _ hx => simpa [smul_mul_assoc] using (low n _).smul_mem _ hx
end BooleanDegree
end SaturatedDegree
open SaturatedDegree Module Finset BooleanDegree
open scoped BigOperators
namespace MultiplierSlice
variable {n : Nat}
def raw (s : Cube n) : Value n →ₗ[F] F where
  toFun f := ∑ t∈s.powerset,f t
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem raw_insert (s : Cube n) (i : Fin n) (hi : i∉s) (f : Value n) :
    raw (insert i s) f=raw s f+∑ t∈s.powerset, f (insert i t) := by
  change (∑ t∈(insert i s).powerset, f t)=_
  rw [powerset_insert,Finset.sum_union,Finset.sum_image]
  · rfl
  · intro a ha b hb e
    have aa : i∉a := fun h=>hi (mem_powerset.mp ha h)
    have bb : i∉b := fun h=>hi (mem_powerset.mp hb h)
    simpa only [erase_insert aa,erase_insert bb] using congrArg (fun t : Cube n=>t.erase i) e
  · rw [Finset.disjoint_left]
    rintro t ht he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact hi (mem_powerset.mp ht (mem_insert_self _ _))

theorem raw_mon (s u : Cube n) : raw s (mon u)=if u=s then 1 else 0 := by
  by_cases equal:u=s
  · subst u
    change (∑ t∈s.powerset,mon s t)=_
    rw [Finset.sum_eq_single s]
    · simp [mon]
    · intro t ht n
      have ne : ¬s⊆t := fun h=>n (Subset.antisymm (mem_powerset.mp ht) h)
      simp [mon,ne]
    · simp
  rw [if_neg equal]
  by_cases sub:u⊆s
  · obtain ⟨i,hi,hu⟩ : ∃ i∈s,i∉u := by
      by_contra! h;exact equal (Subset.antisymm sub h)
    let a := s.erase i
    have fresh : i∉a := notMem_erase _ _
    have fill : insert i a=s := insert_erase hi
    rw [←fill,raw_insert _ _ fresh]
    have same : (∑ t∈a.powerset,mon u (insert i t)) = raw a (mon u) := by
      apply Finset.sum_congr rfl;intro t _
      have iff : u⊆insert i t ↔ u⊆t := by
        refine ⟨fun h j hj=>?_,fun h=>h.trans (subset_insert ..)⟩
        exact (mem_insert.mp (h hj)).resolve_left (fun e=>hu (e ▸ hj))
      simp only [mon,iff]
    rw [same]
    exact (by decide : ∀ v : F,v+v=0) _
  · change (∑ t∈s.powerset,mon u t)=0
    apply Finset.sum_eq_zero
    intro t ht
    have no : ¬u⊆t := fun h=>sub (h.trans (mem_powerset.mp ht))
    simp [mon,no]


theorem raw_kills {d : Nat} {f : Value n} (hf : f∈low n d) {s : Cube n} (large : d<s.card) :
    raw s f=0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,size⟩,rfl⟩ := hx
    rw [raw_mon,if_neg (show u≠s by rintro rfl;omega)]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy,add_zero]
  | smul c x _ hx => simp only [map_smul,hx,smul_zero]

end MultiplierSlice
open SaturatedDegree
open Module
namespace KeccakTraceGaps
set_option autoImplicit false
variable {X : Type} [Fintype X] [Nonempty X]
variable (A : Submodule F (Sig X)) (g : Nat→Sig X)
variable (D : Nat→Submodule F (Sig X))

omit [Fintype X] [Nonempty X] in
theorem wire_in {m : Nat} {V : Submodule F (Sig X)} (aff : A≤V)
    (old : ∀i<m,g i∈V) {u : Sig X} (hu : Wire A g m u) : u∈V :=
  hu _ (fun _ ha=>aff ha) old (fun _ _ ha hb=>V.add_mem ha hb)

omit [Fintype X] [Nonempty X] in
theorem first_cross {d k : Nat} (aff : A≤D d)
    (mul : ∀u∈D d,∀v∈D d,u*v∈D (2*d))
    (gates : ∀i<k,∃u v,Wire A g i u ∧ Wire A g i v ∧ g i=u*v)
    (go : ¬available A g k≤D d) :
    ∃z∈available A g k,z∈D (2*d) ∧ z∉D d := by
  classical
  have exists_bad : ∃i, i<k ∧ g i∉D d := by
    by_contra! no
    exact go (fun _ h=>wire_in A g aff no h)
  let i := Nat.find exists_bad
  obtain ⟨small,nonmem⟩ := Nat.find_spec exists_bad
  have old (j : Nat) (hj : j < i) : g j∈D d := by
    by_contra no
    exact (Nat.find_min exists_bad hj) ⟨by omega,no⟩
  obtain ⟨u,v,hu,hv,eq⟩ := gates i small
  refine ⟨g i,wireGate _ _ small,?_,nonmem⟩
  rw [eq]
  exact mul _ (wire_in A g aff old hu) _ (wire_in A g aff old hv)

omit [Fintype X] [Nonempty X] in
theorem outside {W U L H : Submodule F (Sig X)} {z : Sig X}
    (uL : U≤L) (lh : L≤H) (gap : W⊓H≤L) (zh : z∈H) (out : z∉L) :
    z∉W⊔U := by
  intro inside
  obtain ⟨w,hw,u,hu,eq⟩ := Submodule.mem_sup.mp inside
  have wh : w∈H := by
    rw [show w=z-u by rw [←eq,add_sub_cancel_right]]
    exact H.sub_mem zh (lh (uL hu))
  exact out (eq ▸ L.add_mem (gap ⟨hw,wh⟩) (uL hu))

omit [Nonempty X] in
/-- Each empty degree interval (3^i, 2·3^i] forces an independent gate
outside the span of all requested trace coordinates and primary inputs. -/
theorem count {k : Nat} (W : Submodule F (Sig X))
    (inside : W≤available A g k) (mono : Monotone D) (aff : A≤D 1)
    (mul : ∀d u, u∈D d → ∀v, v∈D d → u*v∈D (2*d))
    (gates : ∀i<k,∃u v,Wire A g i u ∧ Wire A g i v ∧ g i=u*v)
    (n : Nat) (gaps : ∀i<n, W⊓D (2*3^i) ≤ D (3^i))
    (reach : ∀i<n, ¬ W≤D (3^i)) :
    ∃U : Submodule F (Sig X), U≤available A g k ∧ U≤D (3^n) ∧
      finrank F W+n≤finrank F ↥(W⊔U) := by
  induction n with
  | zero => exact ⟨⊥,bot_le,bot_le,by rw [sup_bot_eq, Nat.add_zero]⟩
  | succ n ih =>
    obtain ⟨U,uS,uD,size⟩ := ih (fun i hi=>gaps i (by omega)) (fun i hi=>reach i (by omega))
    let d:=3^n
    have pos : 0<d := Nat.pow_pos (by decide)
    have rise : d≤2*d := by omega
    obtain ⟨z,zS,zH,out⟩ := first_cross A g D (aff.trans (mono (by omega : 1≤d)))
      (mul d) gates (fun h=>reach n (by omega) (inside.trans h))
    let T := Submodule.span F {z}
    let U' := U⊔T
    have zT : z∈T := Submodule.subset_span (by simp)
    have strict : W⊔U < W⊔U' := by
      refine (sup_le_sup_left (show U≤U' from le_sup_left) W).lt_of_not_ge ?_
      intro back
      exact outside uD (mono rise) (gaps n (by omega)) zH out
        (back (show z∈W⊔U' from (show U'≤W⊔U' from le_sup_right)
          ((show T≤U' from le_sup_right) zT)))
    have larger := Submodule.finrank_lt_finrank_of_lt strict
    have up : 2*d≤3^(n+1) := by rw [pow_succ];change 2*d≤d*3;omega
    refine ⟨U',sup_le uS ((Submodule.span_le).mpr (by simpa using zS)),
      sup_le (uD.trans (mono (rise.trans up))) ((Submodule.span_le).mpr (by simpa using mono up zH)),by omega⟩

omit [Nonempty X] in
theorem space_size (k : Nat) : finrank F (available A g k) ≤ finrank F A+k := by
  let B := Submodule.span F (Set.range fun i : Fin k=>g i.val)
  have lim := finrank_range_le_card (R:=F) (fun i : Fin k=>g i.val)
  change finrank F B≤Fintype.card (Fin k) at lim
  rw [Fintype.card_fin] at lim
  have included : available A g k≤A⊔B := by
    intro u hu
    apply wire_in A g le_sup_left _ hu
    intro i hi
    exact (show B≤A⊔B from le_sup_right)
      (Submodule.subset_span ⟨(⟨i,hi⟩ : Fin k),rfl⟩)
  have h := Submodule.finrank_mono included
  have sum := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

omit [Nonempty X] in
theorem gate_bound {k : Nat} (W : Submodule F (Sig X))
    (inside : W≤available A g k) (mono : Monotone D) (aff : A≤D 1)
    (mul : ∀d u, u∈D d → ∀v, v∈D d → u*v∈D (2*d))
    (gates : ∀i<k,∃u v,Wire A g i u ∧ Wire A g i v ∧ g i=u*v)
    (n : Nat) (gaps : ∀i<n, W⊓D (2*3^i) ≤ D (3^i))
    (reach : ∀i<n, ¬ W≤D (3^i)) : finrank F W+n ≤ finrank F A+k := by
  obtain ⟨U,hU,_,size⟩ := count A g D W inside mono aff mul gates n gaps reach
  exact size.trans ((Submodule.finrank_mono (sup_le inside hU)).trans (space_size A g k))

end KeccakTraceGaps
open SaturatedDegree
open Module
open scoped BigOperators
namespace KeccakTraceGaps
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {X : Type} (A : Submodule F (Sig X))

theorem affine_deg : A≤Deg A 1 := by
  intro f hf
  simpa using prodMem A [f] (by simp : [f].length≤1) (by simpa using hf)

theorem deg_mul {d e : Nat} {f h : Sig X} (hf : f∈Deg A d) (hh : h∈Deg A e) :
    f*h∈Deg A (d+e) := by
  induction hf using Submodule.span_induction with
  | mem f hF =>
    obtain ⟨xs,len,mem,rfl⟩ := hF
    induction hh using Submodule.span_induction with
    | mem h hH =>
      obtain ⟨ys,ln,hy,rfl⟩ := hH
      rw [←List.prod_append]
      exact prodMem A _ (by simp;omega) (by simpa [List.mem_append] using
        (show ∀a, a∈xs ∨ a∈ys → a∈A from fun a ha=>ha.elim (mem a) (hy a)))
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact (Deg A _).add_mem ha hb
    | smul c h _ ih => rw [mul_smul_comm];exact (Deg A _).smul_mem c ih
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul];exact (Deg A _).add_mem ha hb
  | smul c f _ ih => rw [smul_mul_assoc];exact (Deg A _).smul_mem c ih

theorem sum_in {r : Nat} (y : Fin r→Sig X) (b : Fin r→F) (S : Submodule F (Sig X))
    (h : ∀i,b i • y i∈S) : component y b∈S := by
  change (∑ j,b j • y j)∈S
  exact S.sum_mem fun j _=>h j

variable [Fintype X] (Y : Fin 38400→Sig X)
def cut (degree stop : Nat) : Prop :=
  ∀b : Fin 38400→F, component Y b∈Deg A degree → ∀j, j.val<stop → b j=0

theorem sum_tail {d lim : Nat} (b : Fin 38400→F) (zero : ∀j : Fin 38400,j.val<lim→b j=0)
    (later : ∀j : Fin 38400,lim≤j.val→Y j∈Deg A d) : component Y b∈Deg A d := by
  apply sum_in
  intro j
  by_cases early:j.val<lim
  · simp [zero j early]
  · exact (Deg A _).smul_mem _ (later j (by omega))

/-- Numerical rank hypotheses force three degree gaps in the joint trace,
so three separate AND gates must be independent of all trace coordinates. -/
theorem reverse_bound (last : ∀j : Fin 38400,36800≤j.val→Y j∈Deg A 3)
    (pair : ∀j : Fin 38400,35200≤j.val→Y j∈Deg A 9)
    (two : cut A Y 2 38400) (six : cut A Y 6 36800) (eighteen : cut A Y 18 35200)
    {k : Nat} (g : Nat→Sig X)
    (gates : ∀i<k,∃u v, Wire A g i u ∧ Wire A g i v ∧ g i=u*v)
    (out : ∀j, Wire A g k (Y j)) : 38403≤k := by
  classical
  let R := LinearMap.range (component Y)
  let W := A⊔R
  have base (d : Nat) (hd : 1≤d) : A≤Deg A d := (affine_deg A).trans (degreeMono A hd)
  have kill (b : Fin 38400→F) (hb : component Y b∈Deg A 2) : b=0 := by
    funext j; exact two b hb j j.isLt
  have inject : Function.Injective (component Y) := by
    intro b c eq
    apply sub_eq_zero.mp
    apply kill
    rw [map_sub,eq,sub_self]
    exact (Deg A _).zero_mem
  have dimR : finrank F R=38400 := by
    rw [show R=LinearMap.range (component Y) from rfl,LinearMap.finrank_range_of_inj inject,finrank_fin_fun]
  have apart : A⊓R=⊥ := by
    apply le_antisymm _ bot_le
    rintro u ⟨au,⟨b,rfl⟩⟩
    rw [kill b (base 2 (by decide) au),map_zero]
    exact Submodule.zero_mem _
  have dimW : finrank F W=finrank F A+38400 := by
    have eq := Submodule.finrank_sup_add_finrank_inf_eq A R
    rwa [apart,finrank_bot,Nat.add_zero,dimR] at eq
  have trace_in : W≤available A g k := by
    apply sup_le
    · intro a ha; exact wireBase A g ha k
    · rintro u ⟨b,rfl⟩
      exact sum_in Y b (available A g k) fun j=>(available A g k).smul_mem _ (out j)
  have transfer (d e : Nat) (hd : 1≤d) (he : 1≤e)
      (test : ∀b,component Y b∈Deg A d → component Y b∈Deg A e) : W⊓Deg A d≤Deg A e := by
    rintro u ⟨uw,ud⟩
    obtain ⟨a,ha,v,⟨b,rfl⟩,eq⟩ := Submodule.mem_sup.mp uw
    have vD : component Y b∈Deg A d := by
      rw [show component Y b=u-a by rw [←eq,add_sub_cancel_left]]
      exact (Deg A d).sub_mem ud (base d hd ha)
    exact eq ▸ (Deg A e).add_mem (base e he ha) (test b vD)
  have gap (i : Nat) (hi : i<3) : W⊓Deg A (2*3^i)≤Deg A (3^i) := by
    interval_cases i
    · apply transfer 2 1 (by decide) (by decide)
      intro b hb;rw [kill b hb,map_zero];exact (Deg A _).zero_mem
    · exact transfer 6 3 (by decide) (by decide) (fun b h=>sum_tail A Y b (six b h) last)
    · exact transfer 18 9 (by decide) (by decide) (fun b h=>sum_tail A Y b (eighteen b h) pair)
  let b : Fin 38400→F := Pi.single 0 1
  have outW : component Y b∈W := (show R≤W from le_sup_right) ⟨b,rfl⟩
  have beyond : ¬W≤Deg A 18 := by
    intro h
    have zero := eighteen b (h outW) 0 (by decide)
    simp [b] at zero
  have reach (i : Nat) (hi : i<3) : ¬W≤Deg A (3^i) := by
    intro h
    apply beyond
    exact h.trans (degreeMono A (by interval_cases i <;> decide))
  have result := gate_bound A g (Deg A) W trace_in (fun _ _ h=>degreeMono A h) (affine_deg A)
    (fun d _ hu _ hv=>by simpa only [two_mul] using deg_mul A hu hv) gates 3 gap reach
  omega

end KeccakTraceGaps
open SaturatedDegree
open EthLib.Cryptography.Hash.Keccak Module
open scoped BigOperators
namespace KeccakTraceGaps.Actual
set_option autoImplicit false
set_option maxRecDepth 8000
def bit (j : Fin 1600) (s : State) : F := (s.bit j).toNat

def compLeft {X : Type} (s : X→State) : Sig State →ₗ[F] Sig X where
  toFun f := f ∘ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lambda_span :
    (Submodule.span F (Set.range bit)).map (compLeft lambda)=Submodule.span F (Set.range bit) := by
  classical
  let _ := Fintype.ofFinite State
  let S := Submodule.span F (Set.range bit)
  have onto : Function.Surjective lambda := Finite.surjective_of_injective
    (pi_injective.comp (rho_injective.comp theta_injective))
  have inj : Function.Injective (compLeft lambda) := by
    intro f h eq
    funext a
    obtain ⟨x,rfl⟩ := onto a
    exact congrFun eq x
  have sub : S.map (compLeft lambda)≤S := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro u ⟨j,rfl⟩
    change (compLeft lambda) (bit j)∈S
    have eq : compLeft lambda (bit j)=∑ i∈lambdaSupport j, bit i := by
      funext x
      simpa only [compLeft,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,bit,Finset.sum_apply] using
        (toNat_bit_lambda (R:=F) x j)
    rw [eq]
    exact S.sum_mem fun i _=>Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm sub
  by_contra bad
  have smaller := Submodule.finrank_lt_finrank_of_lt (sub.lt_of_not_ge bad)
  have same := (S.equivMapOfInjective (compLeft lambda) inj).finrank_eq
  omega

theorem linear_back {X : Type} (s : X→State) (V : Submodule F (Sig X))
    (known : ∀i, compLeft (lambda ∘ s) (bit i)∈V) (j : Fin 1600) :
    compLeft s (bit j)∈V := by
  let S := Submodule.span F (Set.range bit)
  have mem : bit j ∈ S.map (compLeft lambda) := by
    rw [show S=Submodule.span F (Set.range bit) from rfl,lambda_span]
    exact Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨f,hf,eq⟩ := mem
  rw [←eq]
  have into : S≤V.comap ((compLeft s).comp (compLeft lambda)) := by
    apply Submodule.span_le.mpr
    rintro h ⟨i,rfl⟩
    exact known i
  exact into hf

end KeccakTraceGaps.Actual
open SaturatedDegree
open EthLib.Cryptography.Hash.Keccak
namespace KeccakTraceGaps.Actual
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
abbrev castB (b : Bool) : F := b.toNat

/-- The inverse of a chi row is cubic in the observed row. -/
theorem cubic (p : Fin 5→Bool) (x : Fin 5) :
    let q := fun i : Fin 5=>p i ^^ (!p (i+1) && p (i+2))
    castB (p x)=castB (q x)+(1+castB (q (x+1)))*
      (castB (q (x+2))+(1+castB (q (x+3)))*castB (q (x+4))) := by
  revert p x
  decide +kernel

theorem back_round {X : Type} (A : Submodule F (Sig X)) (one : (1 : Sig X)∈A)
    {d : Nat} (pos : 1≤d) (ir : Fin ROUNDS) (s : X→State)
    (given : ∀j, compLeft (fun x=>round ir (s x)) (bit j)∈Deg A d) (j : Fin 1600) :
    compLeft s (bit j) ∈ Deg A (3*d) := by
  have oneD : (1 : Sig X)∈Deg A d := degreeMono A pos (affine_deg A one)
  let b := fun (j : Fin 1600)=>compLeft (fun x=>chi (lambda (s x))) (bit j)
  have chiD (j : Fin 1600) : b j∈Deg A d := by
    let fl := decide (j.val<64) && (RC[ir]).toBitVec.getLsbD j.val
    have eq : b j = compLeft (fun x=>round ir (s x)) (bit j) + castB fl • (1 : Sig X) := by
      funext x
      change castB ((chi (lambda (s x))).bit j)=castB ((round ir (s x)).bit j) + castB fl * 1
      rw [round_eq_iotaWith,bit_iotaWith,mul_one]
      change castB ((chi (lambda (s x))).bit j)=castB (((chi (lambda (s x))).bit j) ^^ fl)+castB fl
      exact (by decide : ∀a c : Bool,castB a=castB (a ^^ c)+castB c) _ _
    rw [eq]
    exact (Deg A _).add_mem (given j) ((Deg A _).smul_mem _ oneD)
  apply linear_back s (Deg A (3*d)) _ j
  intro i
  let x : Fin 5 := ⟨i.val/64%5,by omega⟩
  let y : Fin 5 := ⟨i.val/320,by omega⟩
  let z : Fin 64 := ⟨i.val%64,by omega⟩
  have idx : bitIndex x y z=i := by
    apply Fin.ext
    simp only [bitIndex,laneIndex_val,x,y,z]
    omega
  let C := fun v : Fin 5=>b (bitIndex v y z)
  have mem (v : Fin 5) : C v∈Deg A d := chiD _
  have eq : compLeft (lambda ∘ s) (bit i) =
      C x+(1+C (x+1))*(C (x+2)+(1+C (x+3))*C (x+4)) := by
    funext a
    change castB ((lambda (s a)).bit i) = _
    rw [←idx]
    have identity := cubic (fun v=> (lambda (s a)).bit (bitIndex v y z)) x
    simpa only [C,b,compLeft,bit,bit_chi,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
      Pi.add_apply,Pi.mul_apply,Pi.one_apply,castB] using identity
  rw [eq]
  have mid := deg_mul A ((Deg A d).add_mem oneD (mem (x+3))) (mem (x+4))
  have left := (Deg A (d+d)).add_mem (degreeMono A (by omega) (mem (x+2))) mid
  have right := deg_mul A ((Deg A d).add_mem oneD (mem (x+1))) left
  exact (Deg A _).add_mem (degreeMono A (by omega) (mem x)) (degreeMono A (by omega) right)

end KeccakTraceGaps.Actual
open SaturatedDegree
open EthLib.Cryptography.Hash.Keccak
namespace KeccakTraceGaps.Actual
set_option autoImplicit false
set_option maxRecDepth 6000
def primary : Submodule F (Sig State) :=
  Submodule.span F {a | a=1 ∨ ∃j : Fin 1600, a=compLeft keccakF (bit j)}
theorem hasOne : (1 : Sig State)∈primary := Submodule.subset_span (Or.inl rfl)
def stage (r : Nat) := rounds 0 r
def past (j : Fin 38400) : Sig State := compLeft (stage (j.val/1600)) (bit ⟨j.val%1600,by omega⟩)

theorem lastDegree (i : Fin 1600) : compLeft (stage 23) (bit i)∈Deg primary 3 := by
  apply back_round primary hasOne (d:=1) (by decide) (⟨23,by decide⟩ : Fin ROUNDS) (stage 23)
  intro j
  have eq : (fun s=>round (⟨23,by decide⟩ : Fin ROUNDS) (stage 23 s))=keccakF := by
    funext s
    rw [keccakF_eq_rounds]
    change _=rounds 0 (23+1) s
    rw [rounds_add]
    exact (rounds_one (by decide) _).symm
  rw [eq]
  exact affine_deg primary (Submodule.subset_span (Or.inr ⟨j,rfl⟩))
theorem pairDegree (i : Fin 1600) : compLeft (stage 22) (bit i)∈Deg primary 9 := by
  apply back_round primary hasOne (d:=3) (by decide) (⟨22,by decide⟩ : Fin ROUNDS) (stage 22)
  intro j
  have eq : (fun s=>round (⟨22,by decide⟩ : Fin ROUNDS) (stage 22 s))=stage 23 := by
    funext s
    change _=rounds 0 (22+1) s
    rw [rounds_add]
    exact (rounds_one (by decide) _).symm
  rw [eq];exact lastDegree _

/-- All 24 previous official round states must be available by affine
readout from one circuit receiving only the final Keccak-f[1600] state. -/
theorem result (two : cut primary past 2 38400) (six : cut primary past 6 36800)
    (eighteen : cut primary past 18 35200) (k : Nat) (g : Nat→Sig State)
    (gates : ∀i<k,∃u v,Wire primary g i u ∧ Wire primary g i v ∧ g i=u*v)
    (out : ∀j,Wire primary g k (past j)) : 38403≤k := by
  let _ := Fintype.ofFinite State
  apply reverse_bound primary past _ _ two six eighteen g gates out
  · intro j hj
    have eq : j.val/1600=23 := by omega
    simpa only [past,eq] using lastDegree ⟨j.val%1600,by omega⟩
  · intro j hj
    rcases (show j.val/1600=22 ∨ j.val/1600=23 by omega) with eq|eq
    · simpa only [past,eq] using pairDegree ⟨j.val%1600,by omega⟩
    · simpa only [past,eq] using degreeMono primary (by decide : 3≤9)
        (lastDegree ⟨j.val%1600,by omega⟩)
end KeccakTraceGaps.Actual
open SaturatedDegree
open EthLib.Cryptography.Hash.Keccak BooleanDegree
open scoped BigOperators
namespace KeccakTraceGaps.Actual
set_option autoImplicit false
set_option maxRecDepth 6000
def affineChart {n : Nat} (p : Cube n→State) := ∀j : Fin 1600,
  (fun t=>bit j (keccakF (p t)))∈low n 1

/-- A coefficient row has a cube in the final input coordinates. The values
at its vertices are the corresponding historical trace values. -/
def vanish (d : Nat) (b : Fin 38400→F) := ∀(n : Nat) (p : Cube n→State),
  affineChart p → ∀s : Cube n, d<s.card →
    MultiplierSlice.raw s (compLeft p (component past b))=0

theorem chart_primary {n : Nat} {p : Cube n→State} (hp : affineChart p)
    {f : Sig State} (hf : f∈primary) : compLeft p f∈low n 1 := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    rcases ha with rfl|⟨j,rfl⟩
    · exact BooleanDegree.one _ _
    · exact hp j
  | zero => simp
  | add a b _ _ ha hb => rw [map_add];exact (low _ _).add_mem ha hb
  | smul c f _ h => rw [map_smul];exact (low _ _).smul_mem c h

theorem chart_prod {n : Nat} {p : Cube n→State} (hp : affineChart p)
    (w : List (Sig State)) (h : ∀a∈w,a∈primary) : compLeft p w.prod∈low n w.length := by
  induction w with
  | nil => exact BooleanDegree.one _ _
  | cons a w ih =>
    change compLeft p a * compLeft p w.prod∈low n (w.length+1)
    simpa only [Nat.add_comm 1] using product (chart_primary hp (h _ List.mem_cons_self))
      (ih (fun u hu=>h u (List.mem_cons_of_mem a hu)))

theorem chart_degree {n d : Nat} {p : Cube n→State} (hp : affineChart p)
    {f : Sig State} (h : f∈Deg primary d) : compLeft p f∈low n d := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,len,mem,rfl⟩ := hv
    exact BooleanDegree.mono len (chart_prod hp w mem)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add];exact (low _ _).add_mem ha hb
  | smul c _ _ h => rw [map_smul];exact (low _ _).smul_mem c h

theorem kills {d : Nat} {b : Fin 38400→F} (h : component past b∈Deg primary d) :
    vanish d b := by
  intro n p hp s hs
  exact MultiplierSlice.raw_kills (f:=compLeft p (component past b)) (chart_degree hp h) hs

/-- Third, seventh-and-higher, and nineteenth-and-higher coefficient rows
on final-coordinate charts give the reverse trace lower bound. -/
theorem observed (last : ∀b, (∀j : Fin 38400,j.val<36800→b j=0) → vanish 2 b → b=0)
    (early : ∀b,vanish 6 b → ∀j : Fin 38400,j.val<36800→b j=0)
    (older : ∀b,vanish 18 b → ∀j : Fin 38400,j.val<35200→b j=0)
    (k : Nat) (g : Nat→Sig State)
    (gates : ∀i<k,∃u v,Wire primary g i u ∧ Wire primary g i v ∧ g i=u*v)
    (out : ∀j,Wire primary g k (past j)) : 38403≤k := by
  apply result _ _ _ k g gates out
  · intro b h j _
    have eq := last b (early b (kills (degreeMono primary (by decide : 2≤6) h))) (kills h)
    simp [eq]
  · exact fun b h=>early b (kills h)
  · exact fun b h=>older b (kills h)
end KeccakTraceGaps.Actual
open SaturatedDegree
open EthLib.Cryptography.Hash.Keccak BooleanDegree
open scoped BigOperators
namespace KeccakTraceGaps.Actual
set_option autoImplicit false
set_option maxRecDepth 8000
def history (j : Fin 38400) (s : State) : F :=
  bit ⟨j.val%1600,by omega⟩ (rounds 0 (j.val/1600) s)
def mix (b : Fin 38400→F) (s : State) : F := ∑j,b j * history j s
def chart {n : Nat} (p : Finset (Fin n)→State) := ∀j : Fin 1600,
  ∃(c : F) (v : Fin n→F),∀t,bit j (keccakF (p t))=c+∑i,if i∈t then v i else 0
def high (d : Nat) (b : Fin 38400→F) := ∀(n : Nat) (p : Finset (Fin n)→State),
  chart p → ∀s : Finset (Fin n), d<s.card → (∑t∈s.powerset,mix b (p t))=0
def readable (g : Nat→State→F) (m : Nat) (u : State→F) := ∀P : (State→F)→Prop,
  P 0 → P 1 → (∀j : Fin 1600,P (fun s=>bit j (keccakF s))) → (∀i<m,P (g i)) →
  (∀a b,P a→P b→P (a+b)) → P u

theorem chart_valid {n : Nat} {p : Finset (Fin n)→State} (hp : chart p) : affineChart p := by
  intro j
  obtain ⟨c,v,eq⟩ := hp j
  have repr : (fun t=>bit j (keccakF (p t))) = c • (1 : Value n) + ∑ i,v i • mon {i} := by
    funext t
    rw [eq]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈t <;> simp [mon,h]
  rw [repr]
  exact (low _ _).add_mem ((low _ _).smul_mem c (BooleanDegree.one _ _))
    ((low _ _).sum_mem fun i _=>(low _ _).smul_mem (v i) (basis (by simp)))

theorem pointwise {r : Nat} (y : Fin r→Sig State) (b : Fin r→F) (s : State) :
    component y b s=∑j,b j*y j s := by
  change (∑j,b j • y j) s=_
  simp [Finset.sum_apply]
theorem display_row {n : Nat} (p : Cube n→State) (s : Cube n) (f : Sig State) :
    MultiplierSlice.raw s (compLeft p f)=∑t∈s.powerset,f (p t) := rfl
theorem high_of_deg {d : Nat} {b : Fin 38400→F} (hb : component past b∈Deg primary d) : high d b := by
  intro n p hp s large
  have h := kills hb n p (chart_valid hp) s large
  rw [display_row] at h
  simpa only [pointwise,mix,show past=history from rfl] using h

theorem wire_read {g : Nat→State→F} {i : Nat} {u : State→F} (h : readable g i u) : Wire primary g i u :=
  h _ (wireBase _ _ primary.zero_mem _) (wireBase _ _ hasOne _)
    (fun j=> wireBase _ _ (Submodule.subset_span (Or.inr ⟨j,rfl⟩)) _)
    (fun _ hj=>wireGate _ _ hj) (fun _ _=>wireAdd _ _)

theorem lower_bound (last : ∀b, (∀j : Fin 38400,j.val<36800→b j=0) → high 2 b → b=0)
    (early : ∀b,high 6 b → ∀j : Fin 38400,j.val<36800→b j=0)
    (older : ∀b,high 18 b → ∀j : Fin 38400,j.val<35200→b j=0)
    (k : Nat) (g : Nat→State→F)
    (gates : ∀i<k,∃u v,readable g i u ∧ readable g i v ∧ g i=u*v)
    (out : ∀j,readable g k (history j)) : 38403≤k := by
  apply result _ _ _ k g _ (fun j=>wire_read (out j))
  · intro b h j _
    have eq := last b (early b (high_of_deg (degreeMono primary (by decide : 2≤6) h))) (high_of_deg h)
    simp [eq]
  · exact fun b h=>early b (high_of_deg h)
  · exact fun b h=>older b (high_of_deg h)
  · intro i hi
    obtain ⟨u,v,hu,hv,eq⟩ := gates i hi
    exact ⟨u,v,wire_read hu,wire_read hv,eq⟩
end KeccakTraceGaps.Actual
end B_3086878fec277bf80d2fa947c68114f91c2cc82af7b869d33eadc20784438a0c
#print axioms B_3086878fec277bf80d2fa947c68114f91c2cc82af7b869d33eadc20784438a0c.KeccakTraceGaps.Actual.lower_bound

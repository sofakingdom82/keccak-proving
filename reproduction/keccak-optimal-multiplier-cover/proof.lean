import Init
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
namespace B_1b9f3158169ecca4710524d5d530e9cec7a708eba98c6b9b019f408cce597d11
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Full-round slice and circuit criterion from ETHPQ PR 519 (sofakingdom82),
-- including the prefix saturation of PR 511 and Boolean definitions from
-- using-system, PR 476. The binary spread and hyperplane counting argument
-- apply classical subspace covering designs (Etzion–Vardy and Blackburn–Etzion).
set_option Elab.async false
set_option linter.all false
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

theorem twice (a : Sig X) : a+a = 0 := by
  funext x
  change a x + a x = 0
  have h : (2:F)=0 := by decide
  rw [←two_mul,h,zero_mul]

/-- A wire either omits the last gate or has coefficient one at it. -/
theorem splitWire {m : Nat} {f : Sig X} (h : Wire A g (m+1) f) :
    Wire A g m f ∨ ∃ a, Wire A g m a ∧ f=g m+a := by
  apply h
  · intro a ha; exact Or.inl (wireBase A g ha m)
  · intro i hi
    by_cases e : i=m
    · subst i
      exact Or.inr ⟨0,wireBase A g A.zero_mem m,(add_zero _).symm⟩
    · exact Or.inl (wireGate A g (by omega))
  · intro a b ha hb
    rcases ha with ha|⟨u,hu,rfl⟩ <;> rcases hb with hb|⟨v,hv,rfl⟩
    · exact Or.inl (wireAdd A g ha hb)
    · exact Or.inr ⟨a+v,wireAdd A g ha hv,by ac_rfl⟩
    · exact Or.inr ⟨u+b,wireAdd A g hu hb,by ac_rfl⟩
    · have e : (g m+u)+(g m+v)=u+v := by
        calc _ = (g m+g m)+(u+v) := by ac_rfl
             _ = _ := by rw [twice,zero_add]
      rw [e]; exact Or.inl (wireAdd A g hu hv)

theorem pivot (z a b : Sig X) : (z+b)*(z+a)=(z+a)*(1+a+b) := by
  funext x
  change (z x+b x)*(z x+a x)=(z x+a x)*(1+a x+b x)
  exact (by decide : ∀ i j k : F,(i+k)*(i+j)=(i+j)*(1+j+k)) _ _ _

theorem normalize (one : (1 : Sig X) ∈ A) (m : Nat) (w : List (Sig X))
    (hw : ∀ f ∈ w, Wire A g (m+1) f) :
    (∀ f ∈ w, Wire A g m f) ∨ ∃ (a : Sig X) (xs : List (Sig X)), Wire A g m a ∧
      (∀ f ∈ xs, Wire A g m f) ∧ xs.length+1=w.length ∧ w.prod=(g m+a)*xs.prod := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons f w ih =>
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    have hf := splitWire A g (hw f List.mem_cons_self)
    rcases hf with hf|⟨b,hb,rfl⟩ <;> rcases ht with ht|⟨a,xs,ha,hxs,hlen,eq⟩
    · exact Or.inl (by simpa using And.intro hf ht)
    · refine Or.inr ⟨a,f::xs,ha,?_,by simp [hlen],?_⟩
      · simpa using And.intro hf hxs
      · simp only [List.prod_cons,eq]; ac_rfl
    · exact Or.inr ⟨b,w,hb,ht,rfl,rfl⟩
    · refine Or.inr ⟨a,(1+a+b)::xs,ha,?_,by simp [hlen],?_⟩
      · simpa using And.intro (wireAdd A g (wireAdd A g (wireBase A g one m) ha) hb) hxs
      · simp only [List.prod_cons,eq,←mul_assoc,pivot]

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

def Leading (d : Nat) (f : Sig X) :=
  ∃ (w : List (Sig X)) (err : Sig X), w.length=d ∧ (∀ a ∈ w,a∈A) ∧
    err∈Deg A (d-1) ∧ f=w.prod+err

theorem leadingMem {d : Nat} {f : Sig X} (h : Leading A d f) : f∈Deg A d := by
  obtain ⟨w,err,len,hw,he,rfl⟩ := h
  exact (Deg A d).add_mem (prodMem A w len.le hw) (degreeMono A (by omega) he)

theorem inactive (one : (1 : Sig X) ∈ A) {d : Nat} {f : Sig X} (hf : f∈Deg A d) :
    Leading A (d+1) f := by
  refine ⟨0::List.replicate d 1,f,by simp,?_,by simpa using hf,by simp⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact A.zero_mem
  · have e := List.eq_of_mem_replicate hm
    simpa [e] using one

/-- In the largest possible degree, a product of r outputs of an m-AND
prefix has the same highest-degree part as a single product of m+r affine
input forms. Reuse of a gate in several operands is allowed. -/
theorem saturated (one : (1 : Sig X)∈A) (m : Nat)
    (gates : ∀ j<m, ∃ a b, Wire A g j a ∧ Wire A g j b ∧ g j=a*b)
    (w : List (Sig X)) (hw : ∀ a∈w,Wire A g m a) :
    Leading A (m+w.length) w.prod := by
  induction m generalizing w with
  | zero =>
    refine ⟨w,0,by simp,?_,(Deg A _).zero_mem,by simp⟩
    intro f hf
    exact hw f hf (fun a=>a∈A) (fun a ha=>ha) (by intro i hi; omega)
      (fun _ _ ha hb=>A.add_mem ha hb)
  | succ m ih =>
    have earlierForms := ih (fun j hj=>gates j (by omega))
    rcases normalize A g one m w hw with old | ⟨a,xs,ha,hxs,hlen,eq⟩
    · have earlier := leadingMem A (earlierForms w old)
      simpa only [Nat.succ_add] using inactive A one earlier
    · obtain ⟨u,v,hu,hv,gate⟩ := gates m (by omega)
      have left := earlierForms (u::v::xs) (by simpa using And.intro hu (And.intro hv hxs))
      have right := leadingMem A (earlierForms (a::xs) (by simpa using And.intro ha hxs))
      obtain ⟨ys,e,len,hy,he,ident⟩ := left
      simp only [List.length_cons,List.prod_cons] at len ident he right
      have deg : m+(xs.length+1+1)=m+1+w.length := by omega
      have small : m+(xs.length+1)=(m+1+w.length)-1 := by omega
      rw [deg] at len he
      rw [small] at right
      refine ⟨ys,e+a*xs.prod,len,hy,(Deg A _).add_mem he right,?_⟩
      calc w.prod = (u*v+a)*xs.prod := by rw [eq,gate]
           _ = u*(v*xs.prod)+a*xs.prod := by rw [add_mul,mul_assoc]
           _ = ys.prod+(e+a*xs.prod) := by rw [ident,add_assoc]
end SaturatedDegree

namespace SaturatedDegree
open Module
variable {X : Type} [Fintype X] [Nonempty X] (A : Submodule F (Sig X))

def forms (w : List (Sig X)) := Submodule.span F {f | f=1 ∨ f∈w}

theorem forms_le {w : List (Sig X)} (one : (1:Sig X)∈A) (hw : ∀ a∈w, a∈A) :
    forms w ≤ A := by
  apply Submodule.span_le.mpr
  rintro a (rfl|h)
  · exact one
  · exact hw a h

theorem idempotent (a : Sig X) : a*a=a := by
  funext x
  exact (by decide : ∀ c : F, c*c=c) (a x)

theorem on_product (w : List (Sig X)) {f : Sig X} (hf : f∈forms w) :
    ∃ c : F, f*w.prod=c • w.prod := by
  classical
  induction hf using Submodule.span_induction with
  | mem u h =>
    rcases h with rfl|hu
    · exact ⟨1,by simp⟩
    · refine ⟨1,?_⟩
      rw [←List.prod_erase hu,one_smul,←mul_assoc,idempotent]
  | zero => exact ⟨0,by simp⟩
  | add u v _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih; obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by rw [add_mul,ha,hb,add_smul]⟩
  | smul c u _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨c*a,by rw [smul_mul_assoc,ha,mul_smul]⟩

theorem mulDeg {d : Nat} {f a : Sig X} (hf : f∈Deg A d) (ha : a∈A) : a*f∈Deg A (d+1) := by
  induction hf using Submodule.span_induction with
  | mem u h =>
    obtain ⟨w,len,hw,rfl⟩ := h
    exact prodMem A (a::w) (by simp;omega) (by simpa using And.intro ha hw)
  | zero => simp
  | add u v _ _ ih jh => rw [mul_add];exact (Deg A _).add_mem ih jh
  | smul c u _ ih => rw [mul_smul_comm];exact (Deg A _).smul_mem c ih

theorem product_dimension (w : List (Sig X)) (hw : ∀ a∈w,a∈A) :
    (∃ d<w.length, w.prod∈Deg A d) ∨ w.length+1 ≤ finrank F (forms w) := by
  classical
  induction w with
  | nil =>
    right
    have e : forms ([] : List (Sig X))=Submodule.span F {(1:Sig X)} := by
      unfold forms;congr 1;ext f;simp
    rw [e,finrank_span_singleton (one_ne_zero : (1:Sig X)≠0)]
    simp
  | cons a w ih =>
    have hw' : ∀ b∈w,b∈A := fun b hb=>hw b (List.mem_cons_of_mem a hb)
    rcases ih hw' with ⟨d,hd,hm⟩|rank
    · left;exact ⟨d+1,by simp;omega,mulDeg A hm (hw _ List.mem_cons_self)⟩
    · by_cases ha : a∈forms w
      · obtain ⟨c,hc⟩ := on_product w ha
        left;refine ⟨w.length,by simp,?_⟩
        rw [List.prod_cons,hc];exact (Deg A _).smul_mem c (prodMem A w (by omega) hw')
      · have sub : forms w ≤ forms (a::w) := by
          apply Submodule.span_mono
          rintro f (e|h)
          · exact Or.inl e
          · exact Or.inr (List.mem_cons_of_mem _ h)
        have mem : a∈forms (a::w) := Submodule.subset_span (Or.inr List.mem_cons_self)
        have lt := Submodule.finrank_lt_finrank_of_lt (sub.lt_of_not_ge (fun he=>ha (he mem)))
        right;simp;omega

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

/-- Killing the suffix of a vector circuit leaves a nonzero scalar output
combination in the first m gates whenever the suffix has fewer gates than outputs. -/
theorem cheap_component {r k m : Nat} (Y : Fin r → Sig X)
    (out : ∀ j, Wire A g k (Y j)) (short : k-m<r) :
    ∃ b : Fin r→F, b≠0 ∧ Wire A g m (component Y b) := by
  classical
  let W := available A g m
  let later (j : Fin (k-m)) := W.mkQ (g (m+j.val))
  let S := Submodule.span F (Set.range later)
  have inS (f : Sig X) (hf : Wire A g k f) : W.mkQ f∈S := by
    apply hf (fun u=>W.mkQ u∈S)
    · intro u hu
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr (wireBase A g hu m)]
      exact S.zero_mem
    · intro i hi
      by_cases small : i<m
      · rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr (wireGate A g small)]
        exact S.zero_mem
      · exact Submodule.subset_span ⟨⟨i-m,by omega⟩,by simp [later,show m+(i-m)=i by omega]⟩
    · intro u v hu hv; rw [map_add];exact S.add_mem hu hv
  let φ := W.mkQ.comp (component Y)
  have bound (b : Fin r→F) : φ b ∈ S := by
    change W.mkQ (∑ j,b j • Y j)∈S
    rw [map_sum]; apply S.sum_mem; intro j _
    rw [map_smul];exact S.smul_mem _ (inS _ (out j))
  let T := φ.codRestrict S bound
  have rank := T.finrank_range_add_finrank_ker
  have cap := finrank_range_le_card (R:=F) later
  change finrank F S≤Fintype.card (Fin (k-m)) at cap
  simp only [Fintype.card_fin] at cap
  have bound' := Submodule.finrank_le (LinearMap.range T)
  simp only [finrank_fin_fun] at rank
  have positive : 0 < finrank F (LinearMap.ker T) := by omega
  by_contra! no
  have eq : LinearMap.ker T=⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    have e : W.mkQ (component Y b)=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    have inside := (Submodule.Quotient.mk_eq_zero W).mp e
    by_contra ne
    exact no b (by simpa using ne) inside
  rw [eq] at positive
  simp at positive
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

section
open SaturatedDegree
open Module
namespace KeccakMultiplierSpace
set_option autoImplicit false

/-- The affine forms in T that fail to raise the degree of f form a subspace. -/
def annihilators {X : Type} (A T : Submodule F (Sig X)) (d : Nat) (f : Sig X) :
    Submodule F (Sig X) where
  carrier := {a | a∈T ∧ a*f∈Deg A d}
  zero_mem' := ⟨T.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨T.add_mem ha hb,by rw [add_mul];exact (Deg A d).add_mem ea eb⟩
  smul_mem' := by
    rintro c a ⟨ha,ea⟩
    exact ⟨T.smul_mem c ha,by rw [smul_mul_assoc];exact (Deg A d).smul_mem c ea⟩

/-- A maximal-degree product forces a whole space of simultaneous multipliers.
The lower bound also covers the case where the product has dropped in degree. -/
theorem many {X : Type} [Fintype X] [Nonempty X] (A T : Submodule F (Sig X))
    (one : (1 : Sig X)∈A) (test : T≤A) {d q : Nat} {f : Sig X}
    (positive : 0<d) (leading : Leading A d f) (fits : q≤finrank F T)
    (room : finrank F A+q≤d+1+finrank F T) :
    q≤finrank F (annihilators A T d f) := by
  classical
  obtain ⟨w,e,len,hw,he,rfl⟩ := leading
  rcases product_dimension A w hw with ⟨k,hk,low⟩|rank
  · apply fits.trans (Submodule.finrank_mono ?_)
    intro a ha
    refine ⟨ha,?_⟩
    rw [mul_add]
    exact (Deg A d).add_mem (degreeMono A (by omega) (mulDeg A low (test ha)))
      (degreeMono A (by omega) (mulDeg A he (test ha)))
  · have sum := Submodule.finrank_sup_add_finrank_inf_eq (forms w) T
    have upper := Submodule.finrank_mono (sup_le (forms_le A one hw) test)
    have lower : q ≤ finrank F ↥(forms w ⊓ T) := by omega
    apply lower.trans (Submodule.finrank_mono ?_)
    rintro a ⟨hm,ht⟩
    obtain ⟨c,hc⟩ := on_product w hm
    refine ⟨ht,?_⟩
    rw [mul_add,hc]
    exact (Deg A d).add_mem ((Deg A d).smul_mem c (prodMem A w len.le hw))
      (degreeMono A (by omega) (mulDeg A he (test ht)))

/-- A short circuit simultaneously bounds the degree of one output combination
and of its products by q independent forms in a prescribed test space. -/
theorem obstruction {X : Type} [Fintype X] [Nonempty X] (A T : Submodule F (Sig X))
    (g : Nat→Sig X) (m : Nat) {r k q : Nat} (Y : Fin r→Sig X)
    (one : (1 : Sig X)∈A) (gates : ∀j<m,∃u v,Wire A g j u ∧ Wire A g j v ∧ g j=u*v)
    (out : ∀j,Wire A g k (Y j)) (short : k-m<r) (test : T≤A)
    (fits : q≤finrank F T) (room : finrank F A+q≤m+2+finrank F T) :
    ∃ b : Fin r→F, b≠0 ∧ component Y b∈Deg A (m+1) ∧
      q≤finrank F (annihilators A T (m+1) (component Y b)) := by
  obtain ⟨b,hb,cheap⟩ := cheap_component A g Y out short
  have lead : Leading A (m+1) (component Y b) := by
    simpa using saturated A g one m gates [component Y b] (by simpa using cheap)
  exact ⟨b,hb,leadingMem A lead,many A T one test (by omega) lead fits (by omega)⟩
end KeccakMultiplierSpace
end

section
open SaturatedDegree
open Module
namespace KeccakMultiplierSpace
theorem choose_plane {t q : Nat} (V : Submodule F (Fin t→F)) (h : q≤finrank F V) :
    ∃ U : Submodule F (Fin t→F), U≤V ∧ finrank F U=q := by
  classical
  let e := Module.finBasis F V
  let index : Fin q ↪ Fin (finrank F V) := Fin.castLEEmb h
  let cols := fun i : Fin q=>(e (index i)).val
  have indep : LinearIndependent F cols := by
    exact ((e.linearIndependent.comp index index.injective).map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  refine ⟨Submodule.span F (Set.range cols),?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e (index i)).property
  · simpa using finrank_span_eq_card indep
end KeccakMultiplierSpace
end

section
open SaturatedDegree
open Module Finset BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice
set_option autoImplicit false
variable {n t : Nat}
abbrev X (n : Nat) := Fin n→F
def coord (i : Fin n) : Sig (X n) := fun x=>x i
def gen (i : Fin (n+1)) : Sig (X n) := if h:i.val<n then coord ⟨i.val,h⟩ else 1
def affine (n : Nat) := Submodule.span F (Set.range (gen (n:=n)))
def testMap (axes : Fin t ↪ Fin n) : (Fin t→F) →ₗ[F] Sig (X n) := component fun i=>coord (axes i)
def tests (axes : Fin t ↪ Fin n) := LinearMap.range (testMap axes)

theorem coord_mem (i : Fin n) : coord i∈affine n := by
  refine Submodule.subset_span ⟨⟨i.val,by omega⟩,?_⟩
  simp [gen,i.isLt]
theorem one_mem : (1 : Sig (X n))∈affine n :=
  Submodule.subset_span ⟨⟨n,Nat.lt_succ_self n⟩,by simp [gen]⟩
theorem affine_size : finrank F (affine n)≤n+1 := by
  have h := finrank_range_le_card (R:=F) (gen (n:=n))
  change finrank F (affine n) ≤ Fintype.card (Fin (n+1)) at h
  simpa only [Fintype.card_fin] using h
theorem test_mem (axes : Fin t ↪ Fin n) : tests axes≤affine n := by
  rintro a ⟨b,rfl⟩
  change (∑ i,b i • coord (axes i))∈affine n
  exact (affine n).sum_mem (fun i _=>(affine n).smul_mem _ (coord_mem _))
theorem test_inj (axes : Fin t ↪ Fin n) : Function.Injective (testMap axes) := by
  intro b c eq
  funext j
  let point : X n := fun i=>if i=axes j then 1 else 0
  have h := congrFun eq point
  change (∑ i,b i • coord (axes i)) point=(∑ i,c i • coord (axes i)) point at h
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coord,point,axes.injective.eq_iff] using h
theorem test_size (axes : Fin t ↪ Fin n) : finrank F (tests axes)=t := by
  rw [tests,LinearMap.finrank_range_of_inj (test_inj axes),finrank_fin_fun]
abbrev Whole := Fin 1600 → F
def slice (x : X n) (j : Fin 1600) : F :=
  if h : j.val<n then x ⟨j.val,h⟩ else if j.val=65 then 1 else 0

def packWord (f : Fin 64 → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem packWord_bit (f : Fin 64→Bool) (z : Fin 64) :
    (packWord f).getLsbD z.val=f z := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD z.val=_
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [z.isLt]
def state (x : X n) : State := State.ofFn fun l =>
  UInt64.ofBitVec (packWord fun z => decide (slice x ⟨64*l.val+z.val,by omega⟩=1))

def encode (s : State) : Whole := fun j => ((s.bit j).toNat : F)
def outputs (j : Fin 1600) : Sig (X n) := fun x=>encode (keccakF (state x)) j

theorem encode_state (x : X n) : encode (state x)=slice x := by
  funext j
  simp only [encode,State.bit,state,State.get_ofFn,UInt64.toBitVec_ofBitVec]
  let z : Fin 64 := ⟨j.val%64,Nat.mod_lt _ (by decide)⟩
  rw [packWord_bit _ z]
  have eq : (⟨64*(j.val/64)+z.val,by dsimp [z];omega⟩ : Fin 1600)=j := by
    apply Fin.ext;exact Nat.div_add_mod _ _
  rw [eq]
  exact (by decide : ∀ u:F, ((decide (u=1)).toNat : F)=u) _

theorem slice_affine (i : Fin 1600) : (fun x => slice x i)∈affine n := by
  unfold slice
  split <;> rename_i h
  · exact coord_mem ⟨i,h⟩
  · split
    · exact one_mem
    · exact (affine n).zero_mem

def InputWire {k : Nat} (g : Fin k→Sig Whole) (j : Nat) (u : Sig Whole) :=
  ∀ P : Sig Whole→Prop, P 0 → P 1 → (∀ i : Fin 1600,P (fun x=>x i)) →
    (∀ i : Fin k,i.val<j→P (g i)) → (∀ a b,P a→P b→P (a+b)) → P u

def restricted {k : Nat} (g : Fin k→Sig Whole) (i : Nat) : Sig (X n) :=
  if h:i<k then (g ⟨i,h⟩) ∘ slice else 0

theorem restrict_wire {k : Nat} (g : Fin k→Sig Whole) {m : Nat} {u : Sig Whole}
    (h : InputWire g m u) : Wire (affine n) (restricted (n:=n) g) m (u ∘ slice) := by
  apply h (fun f=>Wire (affine n) (restricted (n:=n) g) m (f ∘ slice))
  · exact wireBase _ _ (affine n).zero_mem _
  · exact wireBase _ _ one_mem _
  · intro i;exact wireBase _ _ (slice_affine i) _
  · intro i hi
    simpa [restricted,i.isLt] using wireGate (affine n) (restricted g) hi
  · intro a b ha hb;exact wireAdd _ _ ha hb


theorem restricted_gates {k : Nat} (g : Fin k→Sig Whole)
    (gates : ∀i,∃ a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b) (i : Nat) :
    ∃ u v, Wire (affine n) (restricted g) i u ∧ Wire (affine n) (restricted g) i v ∧
      restricted g i=u*v := by
  by_cases fit:i<k
  · obtain ⟨a,b,ha,hb,eq⟩ := gates ⟨i,fit⟩
    exact ⟨a ∘ slice,b ∘ slice,restrict_wire g ha,restrict_wire g hb,
      by simp only [restricted,dif_pos fit,eq];rfl⟩
  · exact ⟨0,0,wireBase _ _ (affine n).zero_mem _,wireBase _ _ (affine n).zero_mem _,
      by simp [restricted,fit]⟩
theorem restricted_outputs {k : Nat} (Y : Whole→Whole) (correct : ∀s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole) (out : ∀i,InputWire g k (fun x=>Y x i)) (i : Fin 1600) :
    Wire (affine n) (restricted g) k (outputs i) := by
  have eq : (fun x=>Y x i) ∘ (slice (n:=n))=outputs i := by
    funext x;change Y (slice x) i=encode (keccakF (state x)) i
    rw [←encode_state,correct]
  rw [←eq]
  exact restrict_wire g (out i)
def boolPoint (t : Cube n) : X n := fun i=>if i∈t then 1 else 0
def pull : Sig (X n) →ₗ[F] Value n where
  toFun f := f ∘ boolPoint
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_coord (i : Fin n) : pull (coord i)=mon {i} := by
  funext x; simp [pull,coord,boolPoint,mon]

theorem pull_affine {f : Sig (X n)} (hf : f∈affine n) : pull f∈low n 1 := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    by_cases small : i.val<n
    · rw [gen,dif_pos small,pull_coord];exact basis (by simp)
    · rw [gen,dif_neg small];exact one _ _
  | zero => simp
  | add u v _ _ hu hv => rw [map_add];exact (low _ _).add_mem hu hv
  | smul c f _ hp => rw [map_smul];exact (low _ _).smul_mem c hp

theorem pull_prod (w : List (Sig (X n))) (hw : ∀ a∈w,a∈affine n) : pull w.prod∈low n w.length := by
  induction w with
  | nil => exact one _ _
  | cons f w ih =>
    have h := product (pull_affine (hw _ List.mem_cons_self))
      (ih (fun a ha=>hw a (List.mem_cons_of_mem _ ha)))
    change pull f * pull w.prod ∈ low n (w.length+1)
    simpa only [Nat.add_comm 1] using h

theorem pull_deg {d : Nat} {f : Sig (X n)} (hf : f∈Deg (affine n) d) : pull f∈low n d := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨w,len,hw,rfl⟩ := h; exact mono len (pull_prod w hw)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add];exact (low _ _).add_mem hu hv
  | smul c f _ hp => rw [map_smul];exact (low _ _).smul_mem c hp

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

theorem space {m k q : Nat} (axes : Fin t ↪ Fin n) (fits : q≤t) (room : n+1+q≤m+2+t)
    (short : k<m+1600) (Y : Whole→Whole) (correct : ∀s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole) (gates : ∀i,∃a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b)
    (out : ∀i,InputWire g k (fun x=>Y x i)) :
    ∃ (b : Fin 1600→F) (U : Submodule F (Fin t→F)), b≠0 ∧ finrank F U=q ∧
      component (outputs (n:=n)) b∈Deg (affine n) (m+1) ∧
      ∀c∈U,testMap axes c * component outputs b∈Deg (affine n) (m+1) := by
  have dim := test_size axes
  have ambient := affine_size (n:=n)
  obtain ⟨b,hn,small,dimH⟩ := KeccakMultiplierSpace.obstruction (affine n) (tests axes)
    (restricted g) m outputs one_mem (fun i _=>restricted_gates g gates i)
    (restricted_outputs Y correct g out) (by omega) (test_mem axes)
    (by omega : q≤finrank F (tests axes)) (by omega)
  let H := KeccakMultiplierSpace.annihilators (affine n) (tests axes) (m+1) (component outputs b)
  let V := H.comap (testMap axes)
  have sub : H≤LinearMap.range (testMap axes) := fun _ h=>h.1
  have eq : V.map (testMap axes)=H := Submodule.map_comap_eq_self sub
  have le := Submodule.finrank_map_le (testMap axes) V
  rw [eq] at le
  obtain ⟨U,hu,d⟩ := KeccakMultiplierSpace.choose_plane V (dimH.trans le)
  exact ⟨b,U,hn,d,small,fun c hc=>(hu hc).2⟩

end MultiplierSlice
end

section
open SaturatedDegree
open Module Finset BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice
set_option autoImplicit false
variable {n t : Nat}

def switched (i : Fin n) (f : Value n) : Value n := fun x=>if i∈x then f x else 0
theorem raw_off (s : Cube n) (i : Fin n) (f : Value n) (absent : i∉s) :
    raw s (switched i f)=0 := by
  change (∑ u∈s.powerset,switched i f u)=0
  apply Finset.sum_eq_zero
  intro u hu
  simp [switched,show i∉u from fun h=>absent (mem_powerset.mp hu h)]
theorem raw_switched (s : Cube n) (i : Fin n) (f : Value n) :
    raw s (switched i f)=if i∈s then raw s f+raw (s.erase i) f else 0 := by
  by_cases found : i∈s
  · rw [if_pos found]
    let a := s.erase i
    have fresh : i∉a := notMem_erase _ _
    have fill : insert i a=s := insert_erase found
    have left := raw_insert a i fresh (switched i f)
    rw [fill,raw_off a i f fresh,zero_add] at left
    have right := raw_insert a i fresh f
    rw [fill] at right
    change raw s (switched i f)=raw s f+raw a f
    rw [left,right]
    simp only [switched,mem_insert_self,ite_true]
    exact (by decide : ∀ x y : F, y=(x+y)+x) _ _
  · rw [if_neg found];exact raw_off _ _ _ found

def weighted (axes : Fin t ↪ Fin n) (c : Fin t→F) (f : Value n) : Value n :=
  ∑ i,c i • switched (axes i) f
theorem weighted_semantic (axes : Fin t ↪ Fin n) (c : Fin t→F) (f : Sig (X n)) :
    weighted axes c (pull f)=pull (testMap axes c*f) := by
  funext u
  change (∑ i,c i • switched (axes i) (pull f)) u =
    ((∑ i,c i • coord (axes i)) (boolPoint u))*f (boolPoint u)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coord,boolPoint,Finset.sum_mul,
    switched,pull,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

/-- At a vanishing moment the weighted row is an XOR of immediate predecessor rows. -/
theorem weighted_row (axes : Fin t ↪ Fin n) (c : Fin t→F) (f : Value n) (s : Cube n)
    (zero : raw s f=0) : raw s (weighted axes c f)=
      ∑ i, if axes i∈s then c i*raw (s.erase (axes i)) f else 0 := by
  simp only [weighted,map_sum,map_smul,smul_eq_mul,raw_switched,zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

def outputValue (b : Fin 1600→F) (u : Cube n) : F :=
  ∑ i,b i * encode (keccakF (state (boolPoint u))) i
theorem outputValue_eq (b : Fin 1600→F) : outputValue (n:=n) b=pull (component outputs b) := by
  funext u
  simp [outputValue,pull,component,outputs,Finset.sum_apply,smul_eq_mul]

/-- For each q-dimensional test subspace, concatenate the high coefficient
rows and the predecessor sums. Injectivity of each resulting output map
excludes circuits with fewer than 1,600 + m AND gates. -/
theorem result (n t m q : Nat) (axes : Fin t ↪ Fin n) (fits : q≤t)
    (room : n+1+q≤m+2+t)
    (cert : ∀ U : Submodule F (Fin t→F), finrank F U=q → ∀ b : Fin 1600→F,
      (∀ s : Cube n,m+1<s.card → raw s (outputValue b)=0) →
      (∀ c∈U,∀ s : Cube n,s.card=m+2 →
        (∑ i, if axes i∈s then c i*raw (s.erase (axes i)) (outputValue b) else 0)=0) → b=0)
    (k : Nat) (Y : Whole→Whole) (correct : ∀ s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole) (gates : ∀i,∃a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b)
    (out : ∀i,InputWire g k (fun x=>Y x i)) : 1600+m≤k := by
  by_contra! short
  obtain ⟨b,U,hb,dim,small,flat⟩ := space axes fits room (by omega : k<m+1600) Y correct g gates out
  have high : ∀s : Cube n,m+1<s.card → raw s (outputValue b)=0 := by
    intro s hs
    rw [outputValue_eq]
    exact raw_kills (pull_deg small) hs
  apply hb (cert U dim b high ?_)
  intro c hc s hs
  rw [←weighted_row axes c _ s (high s (by omega)),outputValue_eq,weighted_semantic]
  exact raw_kills (pull_deg (flat c hc)) (by omega)
end MultiplierSlice
end

open SaturatedDegree
open Module
namespace MultiplierSlice.Spread
set_option autoImplicit false

/-- In a codimension-c subspace, q simultaneous linear membership tests
cost at most q*c dimensions. The tests may be fixed before seeing U. -/
theorem joint {n q : Nat} (U : Submodule F (Fin n→F))
    (L : Fin q→(Fin n→F) →ₗ[F] (Fin n→F))
    (room : q * (n-finrank F U)<n) :
    ∃ v : Fin n→F,v≠0 ∧ ∀j,L j v∈U := by
  classical
  let f := LinearMap.pi fun j=>U.mkQ.comp (L j)
  have dim := U.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  have codim : finrank F ((Fin n→F) ⧸ U)=n-finrank F U := by omega
  have bound := Submodule.finrank_le (LinearMap.range f)
  have cap : finrank F (Fin q→((Fin n→F) ⧸ U))=q*(n-finrank F U) := by
    simp [finrank_pi_fintype,codim]
  rw [cap] at bound
  have rank := f.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rank
  by_contra! no
  have empty : LinearMap.ker f=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v=0
    by_contra nz
    obtain ⟨j,bad⟩ := no v nz
    have eq := congrFun (LinearMap.mem_ker.mp hv) j
    exact bad ((Submodule.Quotient.mk_eq_zero U).mp eq)
  rw [empty] at rank
  simp only [finrank_bot,Nat.add_zero] at rank
  omega

abbrev V := Fin 8→F
abbrev Mask := Fin 256
def partner (i : Fin 8) : Fin 8 := ⟨if i.val%2=0 then i.val+1 else i.val-1,by have := i.isLt;split <;> omega⟩

/-- Multiplication by a root of X^2+X+1 on each adjacent pair of bits. -/
def turn : V →ₗ[F] V where
  toFun v i := if i.val%2=0 then v (partner i) else v (partner i)+v i
  map_add' a b := by funext i; dsimp; split <;> simp [add_add_add_comm]
  map_smul' a b := by funext i; dsimp; split <;> simp [mul_add]

def decode (a : Mask) (i : Fin 8) : F := if a.val.testBit i.val then 1 else 0
theorem decode_zero : decode 0=0 := by decide +kernel

theorem decode_inj : Function.Injective decode := by
  intro a b e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<8
  · have eq := congrFun e ⟨i,h⟩
    change (if a.val.testBit i then (1:F) else 0)=(if b.val.testBit i then 1 else 0) at eq
    cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
  · have ha : a.val<2^i := a.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 8 ≤ i by omega))
    have hb : b.val<2^i := b.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 8 ≤ i by omega))
    rw [Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow hb]

theorem represented : Function.Surjective decode := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨decode_inj,?_⟩).2
  simp [ZMod.card]

def next (a : Mask) : Mask :=
  ⟨(((a.val &&& 85) <<< 1) ^^^ (a.val &&& 170) ^^^ ((a.val &&& 170) >>> 1)) % 256,by omega⟩
def first (a : Mask) := min a (min (next a) (next (next a)))
def kept (a : Mask) := decide (0<a.val ∧ a.val<(next a).val ∧ a.val<(next (next a)).val)
def representatives := (List.finRange 256).filter kept

theorem count : representatives.length=85 := by decide +kernel
theorem turn_decoded : ∀a : Mask, decode (next a)=turn (decode a) := by decide +kernel
theorem orbit_add : ∀a : Mask, decode (next (next a))=decode a+decode (next a) := by decide +kernel
theorem orbit_three : ∀a : Mask,next (next (next a))=a := by decide +kernel
theorem normalize : ∀a : Mask, a≠0 → kept (first a)=true ∧
    (first a=a ∨ first a=next a ∨ first a=next (next a)) := by decide +kernel

theorem contains (U : Submodule F V) (size : finrank F U=5) :
    ∃ a∈representatives,decode a∈U ∧ decode (next a)∈U := by
  let family (j : Fin 2) : V →ₗ[F] V := if j.val=0 then LinearMap.id else turn
  obtain ⟨v,nz,inU⟩ := joint U family (by rw [size];decide)
  obtain ⟨a,ha⟩ := represented v
  have an : a≠0 := by rintro rfl;exact nz (ha.symm.trans decode_zero)
  have u : decode a∈U := by simpa [family,ha] using inU 0
  have w : decode (next a)∈U := by simpa [family,turn_decoded,ha] using inU 1
  have z : decode (next (next a))∈U := by rw [orbit_add];exact U.add_mem u w
  obtain ⟨valid,same|same|same⟩ := normalize a an
  · refine ⟨first a,List.mem_filter.mpr ⟨List.mem_finRange _,valid⟩,?_,?_⟩
    · rw [same];exact u
    · rw [same];exact w
  · refine ⟨first a,List.mem_filter.mpr ⟨List.mem_finRange _,valid⟩,?_,?_⟩
    · rw [same];exact w
    · rw [same];exact z
  · refine ⟨first a,List.mem_filter.mpr ⟨List.mem_finRange _,valid⟩,?_,?_⟩
    · rw [same];exact z
    · rw [same,orbit_three];exact u
end MultiplierSlice.Spread

open SaturatedDegree
open Module Finset
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false
abbrev Space (n : Nat) := Fin n→F
abbrev Form (n : Nat) := Module.Dual F (Space n)

def minimum (q : Nat) : Nat→Nat
  | 0 => 1
  | c+1 => 2^q * minimum q c + 1

theorem positive_minimum (q c : Nat) : 0<minimum q c := by cases c <;> simp [minimum]

/-- The binary q-Schönheim hyperplane count. A family of q-dimensional
multiplier blocks hitting every simultaneous c-equation kernel has at least
1 + 2^q + ... + 2^(q*c) members. -/
theorem cover_min {n q : Nat} (positive : 0<q) (fits : q≤n)
    (c : Nat) (family : Finset (Submodule F (Space n)))
    (sizes : ∀ P∈family,finrank F P=q)
    (hits : ∀ e : Fin c→Form n,∃ P∈family,∀ j,e j∈P.dualAnnihilator) :
    minimum q c ≤ family.card := by
  classical
  induction c generalizing family with
  | zero =>
    obtain ⟨P,hP,_⟩ := hits (fun _=>0)
    exact card_pos.mpr ⟨P,hP⟩
  | succ c ih =>
    letI : Fintype (Form n) := Fintype.ofEquiv _ (Module.finBasis F (Form n)).equivFun.toEquiv.symm
    let tests : Finset (Form n) := univ.erase 0
    let active (e : Form n) := family.filter (fun P=>e∈P.dualAnnihilator)
    have ambient : Fintype.card (Form n)=2^n := by
      simpa only [ZMod.card,Fintype.card_fin,Subspace.dual_finrank_eq,finrank_fin_fun] using
        Module.card_fintype (Module.finBasis F (Form n))
    have test_count : tests.card=2^n-1 := by
      rw [show tests=univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ,ambient]
    have per_plane (P : Submodule F (Space n)) (hP : P∈family) :
        (tests.filter (fun e=>e∈P.dualAnnihilator)).card=2^(n-q)-1 := by
      have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq P
      rw [finrank_fin_fun,sizes P hP] at dim
      have hdim : finrank F P.dualAnnihilator=n-q := by omega
      let A : Submodule F (Form n) := P.dualAnnihilator
      letI : Module.Free F A := Module.Free.of_divisionRing F A
      letI : Fintype ↥A := Fintype.ofInjective _ (Subtype.val_injective : Function.Injective (Subtype.val : A→Form n))
      have count : Fintype.card ↥A = 2^(n-q) := by
        simpa only [A,ZMod.card,Fintype.card_fin,hdim] using
          (show Fintype.card A = Fintype.card F ^ Fintype.card (Fin (finrank F A)) from Module.card_fintype (Module.finBasis F A))
      have filtered : (univ.filter (fun e : Form n=>e∈P.dualAnnihilator)).card=2^(n-q) := by
        rwa [←Fintype.card_subtype]
      unfold tests
      rw [filter_erase,card_erase_of_mem,filtered]
      simp
    have local_bound (e : Form n) : minimum q c ≤ (active e).card := by
      apply ih (active e) (fun P hP=>sizes _ (mem_filter.mp hP).1)
      intro xs
      obtain ⟨P,hP,kill⟩ := hits (Fin.cons e xs)
      exact ⟨P,mem_filter.mpr ⟨hP,by simpa using kill 0⟩,fun j=>by simpa using kill j.succ⟩
    have incidence : ∑ e∈tests,(active e).card=family.card*(2^(n-q)-1) := by
      simp only [active,card_filter]
      rw [sum_comm]
      calc
        _ = ∑ P∈family,(2^(n-q)-1) := by
          apply sum_congr rfl
          intro P hP
          rw [sum_boole]
          exact per_plane P hP
        _ = _ := by simp
    have lower : (2^n-1)*minimum q c ≤ family.card*(2^(n-q)-1) := by
      rw [←incidence,←test_count]
      simpa using (sum_le_sum (s:=tests) (fun e _=>local_bound e))
    have power : 2^q * 2^(n-q) = 2^n := by rw [←Nat.pow_add];congr 1;omega
    have nonzero : 0 < 2^(n-q) := Nat.two_pow_pos _
    have scale : 1<2^q := Nat.one_lt_two_pow (by omega)
    have total : 2^q*(2^(n-q)-1)+2^q=2^n := by
      calc
        _ = 2^q*((2^(n-q)-1)+1) := (Nat.mul_succ _ _).symm
        _ = 2^q*2^(n-q) := by congr 1; omega
        _ = _ := power
    have strict : 2^q*(2^(n-q)-1)<2^n-1 := by omega
    by_contra! short
    have upper : family.card≤2^q*minimum q c := by simpa [minimum] using short
    have chain := lower.trans (Nat.mul_le_mul_right (2^(n-q)-1) upper)
    have bad := Nat.mul_lt_mul_of_pos_left strict (positive_minimum q c)
    rw [Nat.mul_comm (2^n-1),Nat.mul_comm (2^q) (minimum q c),Nat.mul_assoc] at chain
    omega

end MultiplierSlice.Spread

open SaturatedDegree
open Module Finset BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false
def axes : Fin 8 ↪ Fin 34 := Fin.castLEEmb (by decide)
def moment (b : Fin 1600→F) (s : Cube 34) : F := ∑ u∈s.powerset,outputValue b u

/-- The same high coefficients and 85 prescribed pairs of predecessor rows
certify the full-round gate bound. Each scalar moment is shared by both tests. -/
theorem result (rank : ∀ b : Fin 1600→F, let v := moment b
    let flat := fun a : Mask => ∀ s : Cube 34,s.card=32 →
      (∑ i,if axes i∈s then decode a i * v (s.erase (axes i)) else 0)=0
    (∀s : Cube 34,31<s.card → v s=0) →
    ∀ a : Mask, a∈representatives → flat a → flat (next a) → b=0)
    (k : Nat) (Y : Whole→Whole) (correct : ∀s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole)
    (gates : ∀i,∃a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b)
    (out : ∀i,InputWire g k (fun x=>Y x i)) : 1630≤k := by
  apply MultiplierSlice.result 34 8 30 5 axes (by decide) (by decide) _ k Y correct g gates out
  intro U size b hz hw
  obtain ⟨a,hit,one,two⟩ := contains U size
  exact rank b hz a hit (hw _ one) (hw _ two)
end MultiplierSlice.Spread

open SaturatedDegree
open Module Finset BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false

/-- Any list of rank-q blocks meeting every codimension-c multiplier space
has the same lower bound, even if its designer uses more than eight axes. -/
theorem minimum_subspaces {n q c : Nat} (positive : 0<q) (fits : q≤n) (codim : c≤n)
    (family : Finset (Submodule F (Space n))) (sizes : ∀ P∈family,finrank F P=q)
    (hits : ∀ U : Submodule F (Space n),finrank F U=n-c → ∃P∈family,P≤U) :
    minimum q c ≤ family.card := by
  classical
  apply cover_min positive fits c family sizes
  intro e
  let f := LinearMap.pi e
  have rank := f.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_fin_fun] at rank cap
  obtain ⟨U,inside,size⟩ := KeccakMultiplierSpace.choose_plane (LinearMap.ker f) (show n-c≤finrank F (LinearMap.ker f) by omega)
  obtain ⟨P,hP,sub⟩ := hits U size
  refine ⟨P,hP,fun j=> (Submodule.mem_dualAnnihilator _).mpr ?_⟩
  intro p hp
  exact congrFun (LinearMap.mem_ker.mp (inside (sub hp))) j

def plane (a : Mask) := Submodule.span F (Set.range
  (fun j : Fin 2=>if j.val=0 then decode a else decode (next a)))

theorem independent : ∀a : Mask, kept a=true → ∀f : Fin 2→F,
    f 0 • decode a+f 1 • decode (next a)=0 → f=0 := by decide +kernel

theorem plane_size (a : Mask) (ok : kept a=true) : finrank F (plane a)=2 := by
  classical
  let cols := fun j : Fin 2=>if j.val=0 then decode a else decode (next a)
  have ind : LinearIndependent F cols := by
    apply Fintype.linearIndependent_iff.mpr
    intro f zero j
    have z : f 0 • decode a + f 1 • decode (next a)=0 := by simpa [Fin.sum_univ_two,cols] using zero
    rw [independent a ok f z]
    rfl
  have d := finrank_span_eq_card ind
  rw [Fintype.card_fin] at d
  convert d using 2 <;> rfl

noncomputable def blocks : Finset (Submodule F V) := by
  classical
  exact representatives.toFinset.image plane

theorem fits_space (U : Submodule F V) (size : finrank F U=5) :
    ∃P∈blocks,P≤U := by
  classical
  obtain ⟨a,ha,hv,hw⟩ := contains U size
  refine ⟨plane a,mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨j,rfl⟩
  change (if j.val=0 then decode a else decode (next a))∈U
  split <;> assumption

theorem exact_count : blocks.card=85 := by
  classical
  have bound := minimum_subspaces (n:=8) (q:=2) (c:=3) (by decide) (by decide) (by decide) blocks (by
    intro P hP
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
    exact plane_size a (List.mem_filter.mp (List.mem_toFinset.mp ha)).2) fits_space
  have size : minimum 2 3=85 := by decide
  have upper := (card_image_le (f:=plane) (s:=representatives.toFinset)).trans (List.toFinset_card_le representatives)
  change blocks.card≤representatives.length at upper
  rw [size] at bound
  rw [count] at upper
  omega

end MultiplierSlice.Spread

open SaturatedDegree
open Module Finset BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false
/-- The highest nonzero base-four coordinate of a normalized point is one. -/
def index (i : Fin 85) : Nat :=
  i.val + (if i.val<1 then 1 else if i.val<5 then 3 else if i.val<21 then 11 else 43)
def timesX (m : Nat) : Nat :=
  ((m &&& 85) <<< 1) ^^^ (m &&& 170) ^^^ ((m &&& 170) >>> 1)
theorem indexed : ∀a : Mask, kept a=true → ∃j : Fin 85,index j=a.val := by decide +kernel
theorem twist : ∀a : Mask,(next a).val=timesX a.val := by decide +kernel

def boundary (a : Nat) (v : Cube 34→F) := ∀s : Cube 34, s.card=32 →
  (∑ i : Fin 8, if a.testBit i.val && decide (axes i∈s) then v (s.erase (axes i)) else 0)=0

theorem boundary_eq (a : Mask) (v : Cube 34→F) :
    boundary a.val v ↔ ∀s : Cube 34,s.card=32 →
      (∑ i,if axes i∈s then decode a i * v (s.erase (axes i)) else 0)=0 := by
  unfold boundary
  congr! 3 with s h
  apply sum_congr rfl
  intro i _
  by_cases inside : axes i∈s <;> cases eq : a.val.testBit i.val <;> simp [inside,eq,decode]

theorem atMost85 (rank : ∀ b : Fin 1600→F, let v := moment b
    (∀s : Cube 34,31<s.card → v s=0) → ∀j : Fin 85,
      boundary (index j) v → boundary (timesX (index j)) v → b=0)
    (k : Nat) (Y : Whole→Whole) (correct : ∀s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole)
    (gates : ∀i,∃a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b)
    (out : ∀i,InputWire g k (fun x=>Y x i)) : 1630≤k := by
  apply result _ k Y correct g gates out
  intro b
  dsimp only
  intro high a ha left right
  obtain ⟨j,eq⟩ := indexed a (List.mem_filter.mp ha).2
  apply rank b high j
  · rw [eq];exact (boundary_eq _ _).mpr left
  · rw [eq,←twist];exact (boundary_eq _ _).mpr right
end MultiplierSlice.Spread

open SaturatedDegree
open Finset Module
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

def scale {t : Nat} (a : K) : (Fin t→K) →ₗ[F] (Fin t→K) where
  toFun v := a • v
  map_add' := smul_add a
  map_smul' r v := smul_comm a r v

/-- Every binary codimension-c subspace of K^(c+1) contains an entire
extension-field line. One may test only projectively normalized inputs. -/
theorem field_line (c : Nat) (U : Submodule F (Fin (c+1)→K))
    (small : finrank F ((Fin (c+1)→K) ⧸ U) ≤ c) :
    ∃v : Fin (c+1)→K, v≠0 ∧ ∀a : K,a • v∈U := by
  classical
  let b := Module.finBasis F K
  let f := LinearMap.pi fun j=>U.mkQ.comp (scale (b j))
  have bound := Submodule.finrank_le (LinearMap.range f)
  have dom : finrank F (Fin (c+1)→K)=(c+1)*finrank F K := by simp [finrank_pi_fintype]
  have cod : finrank F (Fin (finrank F K)→((Fin (c+1)→K) ⧸ U)) =
      finrank F K * finrank F ((Fin (c+1)→K) ⧸ U) := by simp [finrank_pi_fintype]
  rw [cod] at bound
  have rank := f.finrank_range_add_finrank_ker
  rw [dom,Nat.succ_mul] at rank
  have limit := (bound.trans (Nat.mul_le_mul_left _ small))
  rw [Nat.mul_comm (finrank F K) c] at limit
  have pos : 0<finrank F K := Module.finrank_pos
  by_contra! no
  have zero : LinearMap.ker f=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v=0
    by_contra nz
    obtain ⟨a,bad⟩ := no v nz
    apply bad
    have kept (j : Fin (finrank F K)) : b j • v∈U :=
      (Submodule.Quotient.mk_eq_zero U).mp (congrFun (LinearMap.mem_ker.mp hv) j)
    rw [←b.sum_repr a,Finset.sum_smul]
    apply U.sum_mem
    intro j _
    rw [smul_assoc]
    exact U.smul_mem _ (kept j)
  rw [zero] at rank
  simp only [finrank_bot,Nat.add_zero] at rank
  omega
end MultiplierSlice.Spread

open SaturatedDegree
open Finset Module BooleanDegree EthLib.Cryptography.Hash.Keccak
open scoped BigOperators
namespace MultiplierSlice.Spread
set_option autoImplicit false
def point (s : Cube 34) := State.ofFn fun l=>UInt64.ofBitVec (packWord fun z=>
  decide ((l.val=0 ∧ z.val∈s.image Fin.val) ∨ (l.val=1 ∧ z.val=1)))

theorem point_eq (s : Cube 34) : point s=state (boolPoint s) := by
  apply congrArg State.ofFn
  funext l
  apply congrArg UInt64.ofBitVec
  apply congrArg packWord
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold slice boolPoint
  dsimp only
  split
  · rename_i fit
    have lz := l.isLt
    have zz := z.isLt
    have lane : l.val=0 := by omega
    have eq : 64*l.val+z.val=z.val := by rw [lane];omega
    have h : z.val<34 := by omega
    have mem : z.val∈s.image Fin.val ↔ (⟨64*l.val+z.val,fit⟩ : Fin 34)∈s := by
      constructor
      · intro m
        obtain ⟨i,hi,iv⟩ := mem_image.mp m
        have same : i=⟨64*l.val+z.val,fit⟩ := Fin.ext (iv.trans eq.symm)
        simpa [←same] using hi
      · intro m;exact mem_image.mpr ⟨_,m,eq⟩
    simp [lane,mem]
  · rename_i fit
    have lz := l.isLt
    have zz := z.isLt
    have flag : (64*l.val+z.val=65) ↔ l.val=1 ∧ z.val=1 := by omega
    have no : ¬ (l.val=0 ∧ z.val∈s.image Fin.val) := by
      rintro ⟨zero,mem⟩
      obtain ⟨i,_,iv⟩ := mem_image.mp mem
      have := i.isLt
      omega
    rw [or_iff_right no]
    simp [flag]
def coefficient (b : Fin 1600→F) (s : Cube 34) : F :=
  ∑ u∈s.powerset,∑ j,b j * encode (keccakF (point u)) j

theorem coefficient_eq (b : Fin 1600→F) : coefficient b=moment b := by
  funext s
  simp only [coefficient,moment,outputValue,point_eq]
theorem indexed_bound (rank : ∀ b : Fin 1600→F, let v := coefficient b
    (∀s : Cube 34,31<s.card → v s=0) → ∀j : Fin 85,
      boundary (index j) v → boundary (timesX (index j)) v → b=0)
    (k : Nat) (Y : Whole→Whole) (correct : ∀s : State,Y (encode s)=encode (keccakF s))
    (g : Fin k→Sig Whole)
    (gates : ∀i,∃a b,InputWire g i.val a ∧ InputWire g i.val b ∧ g i=a*b)
    (out : ∀i,InputWire g k (fun x=>Y x i)) : 1630≤k := by
  apply atMost85 _ k Y correct g gates out
  intro b
  simpa only [coefficient_eq] using rank b
end MultiplierSlice.Spread
end B_1b9f3158169ecca4710524d5d530e9cec7a708eba98c6b9b019f408cce597d11
#print axioms B_1b9f3158169ecca4710524d5d530e9cec7a708eba98c6b9b019f408cce597d11.MultiplierSlice.Spread.indexed_bound

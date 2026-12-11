-- The Kq namespace below reproduces the accepted PR #175 artifact by JspIIV.
import Mathlib.Tactic
namespace B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863
open Finset

namespace Kq

/-! leanVM@daa95928 `crates/stable_prover/keccak_gkr/src/layer.rs`, step 4 of a layer, the bit position:
`prove_positions` (L157-175) and `position_round` (L178-199), with `fold` (`primitives/src/multilinear.rs` L15-20)
and `along` (verifier `keccak.rs` L84-87), over any field of characteristic two. -/

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [CharP F 2]

/-- `along(j, k)`: position `j` moved `k` columns along its row. -/
def along (j k : ℕ) : ℕ := 64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64

/-- `prove_positions`' `shift(k)`: `folded[along(j, k)]` on the 1600 positions, `0` on the rest of the cube. -/
def shift (T : ℕ → F) (k j : ℕ) : F := if j < 1600 then T (along j k) else 0

/-- `weights` resized to the cube with zeros. -/
def pad (w : ℕ → F) (j : ℕ) : F := if j < 1600 then w j else 0

/-- The summand of step 4 at one point of the cube: `w (kappa t0 + (kappa + t1) t2)`. -/
def summand (κ w t0 t1 t2 : F) : F := w * (κ * t0 + (κ + t1) * t2)

/-- `fold(v, 1, c)`: the lowest variable bound at `c`, `v[2i] + c (v[2i] + v[2i + 1])`. -/
def fold (v : ℕ → F) (c : F) (i : ℕ) : F := v (2 * i) + c * (v (2 * i) + v (2 * i + 1))

/-- `position_round`: per pair `i`, each factor as `a + b X` (`a = v[2i]`, `b = v[2i] + v[2i + 1]`),
`u = (kappa + t1.a, t1.b)`, `a = [kappa t0.a + u.a t2.a, kappa t0.b + u.a t2.b + u.b t2.a, u.b t2.b]`, and
`h = [w.a a0, w.a a1 + w.b a0, w.a a2 + w.b a1, w.b a2]` summed over the `n` pairs. -/
def round (w t0 t1 t2 : ℕ → F) (κ : F) (n : ℕ) : List F :=
  let b := fun (v : ℕ → F) i => v (2 * i) + v (2 * i + 1)
  let a0 := fun i => κ * t0 (2 * i) + (κ + t1 (2 * i)) * t2 (2 * i)
  let a1 := fun i => κ * b t0 i + (κ + t1 (2 * i)) * b t2 i + b t1 i * t2 (2 * i)
  let a2 := fun i => b t1 i * b t2 i
  [∑ i ∈ range n, w (2 * i) * a0 i, ∑ i ∈ range n, (w (2 * i) * a1 i + b w i * a0 i),
    ∑ i ∈ range n, (w (2 * i) * a2 i + b w i * a1 i), ∑ i ∈ range n, b w i * a2 i]

/-- `poly_eval`: Horner over the coefficients, constant first. -/
def peval (cs : List F) (x : F) : F := cs.foldr (fun c acc => c + x * acc) 0

lemma along_zero (j : ℕ) (hj : j < 1600) : along j 0 = j := by unfold along; omega

lemma round_eval (w t0 t1 t2 : ℕ → F) (κ : F) (n : ℕ) (x : F) :
    peval (round w t0 t1 t2 κ n) x = ∑ i ∈ range n, summand κ (fold w x i) (fold t0 x i) (fold t1 x i) (fold t2 x i) := by
  simp only [round, peval, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [summand, fold]
  ring

lemma at_one (a b : F) : a + 1 * (a + b) = b := by
  rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma sum_pairs (f : ℕ → F) (n : ℕ) : ∑ x ∈ range (2 * n), f x = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- **Selected theorem.** A round of step 4 sends the honest cubic: at every `x`, `position_round`'s polynomial is
the summand summed over the tables folded at `x`; its values at `0` and `1` add up to the summand over the whole
cube, the claim; and the cube that `shift` and the resized weights start from sums to
`S = sum_j weights[j] (kappa T[j] + (kappa + T[along(j,1)]) T[along(j,2)])` over the 1600 positions. -/
theorem position_rounds :
    (∀ (w t0 t1 t2 : ℕ → F) (κ : F) (n : ℕ) (x : F),
      peval (round w t0 t1 t2 κ n) x =
        ∑ i ∈ range n, summand κ (fold w x i) (fold t0 x i) (fold t1 x i) (fold t2 x i)) ∧
    (∀ (w t0 t1 t2 : ℕ → F) (κ : F) (n : ℕ),
      peval (round w t0 t1 t2 κ n) 0 + peval (round w t0 t1 t2 κ n) 1 =
        ∑ x ∈ range (2 * n), summand κ (w x) (t0 x) (t1 x) (t2 x)) ∧
    ∀ (wt T : ℕ → F) (κ : F),
      ∑ j ∈ range 2048, summand κ (pad wt j) (shift T 0 j) (shift T 1 j) (shift T 2 j) =
        ∑ j ∈ range 1600, summand κ (wt j) (T j) (T (along j 1)) (T (along j 2)) := by
  refine ⟨round_eval, fun w t0 t1 t2 κ n => ?_, fun wt T κ => ?_⟩
  · rw [round_eval, round_eval, ← sum_add_distrib, sum_pairs]
    refine sum_congr rfl fun i _ => ?_
    simp only [fold, zero_mul, add_zero, at_one]
  · rw [show (2048 : ℕ) = 1600 + 448 by norm_num, sum_range_add]
    have h0 : ∑ x ∈ range 448, summand κ (pad wt (1600 + x)) (shift T 0 (1600 + x)) (shift T 1 (1600 + x))
        (shift T 2 (1600 + x)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      simp [summand, pad]
    rw [h0, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [pad, shift, hj', ite_true, along_zero j hj']

end Kq

end B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863
namespace B_219145d14312b3925215391e72044e9de94eb592bd552404bc74274cfdce7f49
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Uses the accepted position-round specification from ETHPQ PR 175.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000


namespace PositionLanes
open Finset hiding fold
open B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863.Kq

variable {F : Type*} [Field F] [CharP F 2]

def lane (l k : ℕ) := (l % 5 + k) % 5 + 5 * (l / 5)

/-- At each of the first six rounds, each live lane owns one contiguous slice. -/
def view (b k : ℕ) (a : ℕ → F) (i : ℕ) : F :=
  if i / b < 25 then a (lane (i / b) k * b + i % b) else 0

private lemma digits (i d b : ℕ) (hd : d < 2) :
    (2*i+d)/(2*b) = i/b ∧ (2*i+d)%(2*b) = 2*(i%b)+d := by
  have h : (2*i+d)/2=i := by omega
  have m : (2*i+d)%2=d := by omega
  constructor
  · rw [← Nat.div_div_eq_div_mul, h]
  · rw [Nat.mod_mul, h, m, Nat.add_comm]

theorem fold_view (b k : ℕ) (a : ℕ → F) (c : F) :
    fold (view (2*b) k a) c = view b k (fold a c) := by
  funext i
  have e := digits i 0 b (by decide)
  have o := digits i 1 b (by decide)
  simp only [Nat.add_zero] at e
  simp only [fold, view, e.1, e.2, o.1, o.2]
  have h₀ (u z : ℕ) : u*(2*b)+2*z=2*(u*b+z) := by ring
  have h₁ (u z : ℕ) : u*(2*b)+(2*z+1)=2*(u*b+z)+1 := by ring
  split_ifs
  · simp only [h₀, h₁]
  · simp

theorem initial_view (a : ℕ → F) (k : ℕ) : view 64 k a = shift a k := by
  funext j
  simp only [view, shift, along, lane]
  split_ifs <;> first | congr 1 <;> omega | omega

theorem initial_weights (a : ℕ → F) : view 64 0 a = pad a := by
  rw [initial_view]
  funext j
  simp only [shift, pad]
  split_ifs with hj
  · rw [along_zero _ hj]
  · rfl

end PositionLanes

namespace PositionLanes
open Finset hiding fold
open B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863.Kq
variable {F : Type*} [Field F] [CharP F 2]

private lemma trim {m n : ℕ} (hm : m ≤ n) (f : ℕ → F) (hf : ∀ i, m ≤ i → f i = 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range m, f i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add, sum_eq_zero (fun i _ => hf (m+i) (by omega)), add_zero]

theorem skip_zero_pairs (w t0 t1 t2 : ℕ → F) (κ : F) (m n : ℕ) (hm : m ≤ n)
    (hw : ∀ j, 2*m ≤ j → w j = 0) :
    round w t0 t1 t2 κ n = round w t0 t1 t2 κ m := by
  unfold B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863.Kq.round
  apply congrArg₂ List.cons _ (congrArg₂ List.cons _ (congrArg₂ List.cons _ (congrArg₂ List.cons _ rfl)))
  all_goals apply trim hm
  all_goals intro i hi; simp [hw _ (show 2*m ≤ 2*i by omega), hw _ (show 2*m ≤ 2*i+1 by omega)]

structure Tables (F : Type*) where
  w : ℕ → F
  a : ℕ → F
  b : ℕ → F
  c : ℕ → F

def tables (span : ℕ) (w t : ℕ → F) : Tables F :=
  ⟨view span 0 w, view span 0 t, view span 1 t, view span 2 t⟩

def coefficients (t : Tables F) (κ : F) (pairs : ℕ) :=
  round t.w t.a t.b t.c κ pairs

def bind (t : Tables F) (x : F) : Tables F :=
  ⟨fold t.w x, fold t.a x, fold t.b x, fold t.c x⟩

theorem bind_tables (b : ℕ) (w t : ℕ → F) (x : F) :
    bind (tables (2*b) w t) x = tables b (fold w x) (fold t x) := by
  simp only [bind, tables, fold_view]

theorem same_cubic (b : ℕ) (hb : 0 < b) (w t : ℕ → F) (κ : F) :
    coefficients (tables (2*b) w t) κ (32*b) = coefficients (tables (2*b) w t) κ (25*b) := by
  apply skip_zero_pairs _ _ _ _ _ _ _ (by omega)
  intro j hj
  change view (2*b) 0 w j = 0
  have h : 25 ≤ j / (2*b) := (Nat.le_div_iff_mul_le (by omega : 0 < 2*b)).2 (by omega)
  simp only [view, if_neg (by omega : ¬ j/(2*b)<25)]

/-- Every sparse message is the same honest cubic at every extension-field challenge. -/
theorem sparse_eval (b : ℕ) (hb : 0 < b) (w t : ℕ → F) (κ x : F) :
    peval (coefficients (tables (2*b) w t) κ (25*b)) x =
      let u := tables b (fold w x) (fold t x)
      ∑ i ∈ range (32*b), summand κ (u.w i) (u.a i) (u.b i) (u.c i) := by
  rw [← same_cubic b hb]
  simpa only [coefficients, tables, fold_view] using
    (position_rounds (F := F)).1 (view (2*b) 0 w) (view (2*b) 0 t)
      (view (2*b) 1 t) (view (2*b) 2 t) κ (32*b) x

end PositionLanes

namespace PositionLanes
open B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863.Kq
variable {F S : Type*} [Field F] [CharP F 2]

/-- Each transmitted cubic and the challenge drawn after it, the three field openings and final transcript state. -/
structure Run (F S : Type*) where
  rounds : List (List F × F)
  openings : F × F × F
  finalState : S

def prepend (p : List F) (x : F) (r : Run F S) : Run F S :=
  {r with rounds := (p,x) :: r.rounds}

/-- Dense rounds, binding all four tables after each message. -/
def play (κ : F) (draw : S → List F → F × S) :
    List ℕ → Tables F → S → Run F S
  | [], t, st => ⟨[], (t.a 0, t.b 0, t.c 0), st⟩
  | n :: ns, t, st =>
    let p := coefficients t κ n
    let (x, st') := draw st p
    prepend p x (play κ draw ns (bind t x) st')

def lanePairs : ℕ → List ℕ
  | 0 => []
  | n+1 => (32*2^n) :: lanePairs n

/-- The six low challenges share one physical state across three rotated views. -/
def shared (κ : F) (draw : S → List F → F × S) :
    ℕ → (ℕ → F) → (ℕ → F) → S → Run F S
  | 0, w, t, st => play κ draw [16,8,4,2,1] (tables 1 w t) st
  | n+1, w, t, st =>
    let p := coefficients (tables (2*2^n) w t) κ (25*2^n)
    let (x,st') := draw st p
    prepend p x (shared κ draw n (fold w x) (fold t x) st')

theorem trajectory (κ : F) (draw : S → List F → F × S) (n : ℕ) (w t : ℕ → F) (st : S) :
    play κ draw (lanePairs n ++ [16,8,4,2,1]) (tables (2^n) w t) st =
      shared κ draw n w t st := by
  induction n generalizing w t st with
  | zero => rfl
  | succ n ih =>
    simp only [lanePairs, List.cons_append, play, shared, Nat.pow_succ',
      same_cubic (2^n) (by positivity), bind_tables, ih]

def protocol (w t : ℕ → F) : Tables F :=
  ⟨pad w, shift t 0, shift t 1, shift t 2⟩

theorem transcript (w t : ℕ → F) (κ : F) (draw : S → List F → F × S) (st : S) :
    play κ draw [1024,512,256,128,64,32,16,8,4,2,1] (protocol w t) st =
      shared κ draw 6 w t st := by
  have h : tables 64 w t = protocol w t := by
    unfold tables protocol
    rw [initial_weights w, initial_view t 0, initial_view t 1, initial_view t 2]
  have sizes : lanePairs 6 ++ [16,8,4,2,1] = [1024,512,256,128,64,32,16,8,4,2,1] := by decide
  simpa only [show 2^6 = 64 by decide, h, sizes] using trajectory κ draw 6 w t st

/-- Counts obtained from each live pair range. One cubic visit scores one pair,
and binding a table takes one field interpolation for each pair. -/
def scoreWork (layout : List (ℕ × ℕ)) := (layout.map Prod.fst).sum
def foldWork (layout : List (ℕ × ℕ)) := (layout.map fun (n,t) => n*t).sum
def denseLayout := ((lanePairs 6 ++ [16,8,4,2,1]).map fun n => (n,4))
def sharedSchedule : ℕ → List (ℕ × ℕ)
  | 0 => ([16,8,4,2,1] : List ℕ).map fun n => (n,4)
  | n+1 => (25*2^n,2) :: sharedSchedule n
def sharedLayout := sharedSchedule 6

end PositionLanes

namespace PositionLanes
open Finset hiding fold
open B_950afedd4c75f1277c8e2bc6ce646e985ba94ac6721dd092583a94b2ff033863.Kq
variable {F S : Type*} [Field F] [CharP F 2]

theorem slice_read (a : ℕ → F) (b l z k : ℕ) (hl : l < 25) (hz : z < b) :
    view b k a (l*b+z) = a (lane l k*b+z) := by
  have hb : 0 < b := by omega
  simp [view, Nat.mul_comm l b, Nat.mul_add_div hb, Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz, hl]

theorem group_pairs (f : ℕ → F) (lanes b : ℕ) :
    ∑ i ∈ range (lanes*b), f i = ∑ l ∈ range lanes, ∑ z ∈ range b, f (l*b+z) := by
  induction lanes with
  | zero => simp
  | succ l ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The reference and shared-table eleven-round executions agree for arbitrary adaptive transcripts.
The sparse cubic is honest at every field element. Pair ranges and the number of physical table
binds yield exact per-layer work. The lane slice law also specifies the Rust prover's read order. -/
theorem shared_position_sumcheck (w t : ℕ → F) (κ : F) (draw : S → List F → F × S) (st : S) :
    (play κ draw [1024,512,256,128,64,32,16,8,4,2,1] (protocol w t) st = shared κ draw 6 w t st) ∧
    (∀ b > 0, ∀ x : F, peval (coefficients (tables (2*b) w t) κ (25*b)) x =
      let u := tables b (fold w x) (fold t x)
      ∑ i ∈ range (32*b), summand κ (u.w i) (u.a i) (u.b i) (u.c i)) ∧
    (∀ b l z k, l < 25 → z < b → view b k t (l*b+z) = t (lane l k*b+z)) ∧
    (∀ (f : ℕ → F) b, ∑ i ∈ range (25*b), f i = ∑ l ∈ range 25, ∑ z ∈ range b, f (l*b+z)) ∧
    (scoreWork denseLayout, foldWork denseLayout) = (2047,8188) ∧
    (scoreWork sharedLayout, foldWork sharedLayout) = (1606,3274) := by
  exact ⟨transcript w t κ draw st, fun b hb x => sparse_eval b hb w t κ x, slice_read t,
    fun f b => group_pairs f 25 b, by decide, by decide⟩

end PositionLanes

end B_219145d14312b3925215391e72044e9de94eb592bd552404bc74274cfdce7f49
#print axioms B_219145d14312b3925215391e72044e9de94eb592bd552404bc74274cfdce7f49.PositionLanes.shared_position_sumcheck

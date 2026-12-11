-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Standalone continuation with the accepted PR 529 and PR 543 theorems.
import Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Common

namespace B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Rust reference: leanEthereum/leanVM daa959283d51d0c63bb85b475db02f271df5ba84.
-- Pinned stable_prover/keccak_gkr/src/table.rs supplies the reference summand.
-- ETHPQ #344 gives a sequential alias-safe compaction. Here SIMD row pairs
-- are writable in disjoint parallel tasks which also sum their new scores.
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace ParallelFold
set_option autoImplicit false
set_option maxRecDepth 4000

/-- Reverse the low k row-index bits. -/
def rev : Nat→Nat→Nat
  | 0,_ => 0
  | k+1,i => (i%2)*2^k+rev k (i/2)
theorem bounded (k i : Nat) : rev k i<2^k := by
  induction k generalizing i with
  | zero => simp [rev]
  | succ k ih =>
    have small:=ih (i/2)
    have bit : i%2=0 ∨ i%2=1 := by omega
    rcases bit with e|e <;> simp [rev,e,pow_succ] <;> omega
theorem low_even (k i : Nat) : rev (k+1) (2*i)=rev k i := by simp [rev]
theorem low_odd (k i : Nat) : rev (k+1) (2*i+1)=2^k+rev k i := by
  rw [rev,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega,one_mul]

theorem high_bit (k i : Nat) (small : i<2^k) :
    rev (k+1) i=2*rev k i ∧ rev (k+1) (2^k+i)=2*rev k i+1 := by
  induction k generalizing i with
  | zero => have e : i=0 := by simpa using small
            subst i;decide
  | succ k ih =>
    rw [pow_succ] at small
    obtain ⟨lo,hi⟩:=ih (i/2) (by omega)
    have parity:i%2=0 ∨ i%2=1 := by omega
    have div : (2^(k+1)+i)/2=2^k+i/2 := by rw [pow_succ];omega
    have rem : (2^(k+1)+i)%2=i%2 := by rw [pow_succ];omega
    change (i%2*2^(k+1)+rev (k+1) (i/2)=2*(i%2*2^k+rev k (i/2))) ∧
      ((2^(k+1)+i)%2*2^(k+1)+rev (k+1) ((2^(k+1)+i)/2)=2*(i%2*2^k+rev k (i/2))+1)
    rw [div,rem,lo,hi]
    rcases parity with e|e <;> simp only [e,Nat.zero_mul,Nat.zero_add,Nat.one_mul,pow_succ] <;> (try omega)
    all_goals trivial

theorem involutive {k i : Nat} (fit : i<2^k) : rev k (rev k i)=i := by
  induction k generalizing i with
  | zero => simp [rev] at *;omega
  | succ k ih =>
    have sub : i/2<2^k := by rw [pow_succ] at fit;omega
    have twice:=ih sub
    have hi:=high_bit k (rev k (i/2)) (bounded _ _)
    rcases (show i%2=0 ∨ i%2=1 by omega) with e|e
    · have de : i=2*(i/2) := by omega
      conv_lhs => enter [2];rw [rev,e,Nat.zero_mul,Nat.zero_add]
      omega
    · conv_lhs => enter [2];rw [rev,e,one_mul]
      omega

def perm (k : Nat) : Fin (2^k) ≃ Fin (2^k) where
  toFun i:=⟨rev k i.val,bounded _ _⟩
  invFun i:=⟨rev k i.val,bounded _ _⟩
  left_inv i:=Fin.ext (involutive i.isLt)
  right_inv i:=Fin.ext (involutive i.isLt)
theorem quarters (k j : Nat) :
    rev (k+2) (4*j)=rev k j ∧
    rev (k+2) (4*j+1)=2*2^k+rev k j ∧
    rev (k+2) (4*j+2)=2^k+rev k j ∧
    rev (k+2) (4*j+3)=3*2^k+rev k j := by
  change rev ((k+1)+1) (4*j)=_ ∧ rev ((k+1)+1) (4*j+1)=_ ∧
    rev ((k+1)+1) (4*j+2)=_ ∧ rev ((k+1)+1) (4*j+3)=_
  have a:=low_even (k+1) (2*j)
  have b:=low_odd (k+1) (2*j)
  have c:=low_even (k+1) (2*j+1)
  have d:=low_odd (k+1) (2*j+1)
  rw [low_even k j] at a b
  rw [low_odd k j] at c d
  rw [pow_succ] at b d
  rw [show 4*j=2*(2*j) by omega,show 2*(2*j)+2=2*(2*j+1) by omega,
    show 2*(2*j)+3=2*(2*j+1)+1 by omega]
  exact ⟨a,by omega,c,by omega⟩
end ParallelFold

namespace ParallelFold
set_option autoImplicit false
theorem word_reverse (k : Nat) (x : BitVec k) : x.reverse.toNat=rev k x.toNat := by
  induction k with
  | zero => have small:=x.reverse.isLt;change _=0;simp at small;omega
  | succ k ih =>
    let top:=BitVec.ofNat k (x.toNat/2)
    let low:=BitVec.ofNat 1 (x.toNat%2)
    have lt : x.toNat/2<2^k := by have h:=x.isLt;rw [pow_succ] at h;omega
    have a : top.toNat=x.toNat/2 := by simp [top,Nat.mod_eq_of_lt lt]
    have b : low.toNat=x.toNat%2 := by simp [low]
    have one : ∀v : BitVec 1,v.reverse=v := by decide +kernel
    have decomp : top ++ low=x := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_append_eq_mul_add,a,b]
      simp;omega
    conv_lhs => rw [←decomp,BitVec.reverse_append,BitVec.toNat_cast,BitVec.toNat_append_eq_mul_add,one,ih,a,b]
    rw [rev]

theorem extend_index {k i : Nat} (fit : i<2^k) (extra : Nat) :
    rev (k+extra) i=rev k i*2^extra := by
  induction extra with
  | zero => simp
  | succ t ih =>
    have size : i<2^(k+t) := by
      apply lt_of_lt_of_le fit
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [←Nat.add_assoc, (high_bit (k+t) i size).1,ih,pow_succ]
    ac_rfl

/-- The machine implementation uses word reversal then a left rotation
by the active row width. A one-row table is included. -/
theorem machine_index {k w i : Nat} (kw : k≤w) (fit : i<2^k) :
    (((BitVec.ofNat w i).reverse).rotateLeft k).toNat=rev k i := by
  have fitw : i<2^w := fit.trans_le (Nat.pow_le_pow_right (by decide) kw)
  have read : (BitVec.ofNat w i).toNat=i := by simp [Nat.mod_eq_of_lt fitw]
  have revw : (BitVec.ofNat w i).reverse.toNat=rev k i*2^(w-k) := by
    rw [word_reverse,read]
    simpa only [Nat.add_sub_of_le kw] using extend_index fit (w-k)
  by_cases same:k=w
  · subst w
    rw [BitVec.toNat_rotateLeft_eq_add,Nat.mod_self]
    have size: (BitVec.ofNat k i).reverse.toNat < 2^k := (BitVec.ofNat k i).reverse.isLt
    simpa [Nat.div_eq_of_lt size,Nat.mod_eq_of_lt size] using (show (BitVec.ofNat k i).reverse.toNat=rev k i by simpa using revw)
  · have small:k<w := by omega
    have product : 2^(w-k)*2^k=2^w := by rw [←pow_add,Nat.sub_add_cancel kw]
    have pos : 0<2^(w-k) := Nat.two_pow_pos _
    rw [BitVec.toNat_rotateLeft_eq_add,revw,Nat.mod_eq_of_lt small,Nat.mul_assoc,product,
        Nat.mul_div_cancel _ pos,Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt ((bounded k i).trans_le (Nat.pow_le_pow_right (by decide) kw))
end ParallelFold

namespace ParallelFold
set_option autoImplicit false
variable {X V S C : Type}
abbrev Rows (X : Type) := Nat→X
def represents (k : Nat) (dense bank : Rows X) := ∀j,j<2^k → bank (rev k j)=dense j

def direct (mix : C→X→X→X) (c : C) (a : Rows X) : Rows X :=
  fun j=>mix c (a (2*j)) (a (2*j+1))
def inplace (mix : C→X→X→X) (k : Nat) (c : C) (a : Rows X) : Rows X :=
  fun j=>if j<2^k then mix c (a j) (a (2^k+j)) else a j

theorem leaves (mix : C→X→X→X) {k : Nat} {d a : Rows X} (ok : represents (k+1) d a)
    (c : C) : represents k (direct mix c d) (inplace mix k c a) := by
  intro j hj
  have l:=ok (2*j) (by rw [pow_succ];omega)
  have h:=ok (2*j+1) (by rw [pow_succ];omega)
  rw [low_even] at l
  rw [low_odd] at h
  simp [inplace,direct,bounded,l,h]
theorem frozen (mix : C→X→X→X) (k j : Nat) (outside : 2^k≤j) (c : C) (a : Rows X) :
    inplace mix k c a j=a j := by simp [inplace,Nat.not_lt.mpr outside]

/-- Two distinct tasks cannot share any of their four physical row addresses. -/
theorem unique_quarter {n i j a b : Nat} (hi : i<n) (hj : j<n) (ha : a<4) (hb : b<4) :
    i+a*n=j+b*n ↔ i=j ∧ a=b := by
  constructor
  · rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> simp <;> omega
  · rintro ⟨rfl,rfl⟩;rfl

/-- The score may include a logical-index equality weight or a vector of
round contributions. This also handles the exceptional high-row sum. -/
def adjacent [AddCommMonoid V] (k : Nat) (score : Nat→X→X→V) (rows : Rows X) : V :=
  ∑j : Fin (2^k),score j.val (rows (2*j.val)) (rows (2*j.val+1))
def halves [AddCommMonoid V] (k : Nat) (score : Nat→X→X→V) (bank : Rows X) : V :=
  ∑i : Fin (2^k),score (rev k i.val) (bank i.val) (bank (2^k+i.val))
theorem same_score [AddCommMonoid V] {k : Nat} {d a : Rows X} (ok : represents (k+1) d a)
    (score : Nat→X→X→V) : halves k score a=adjacent k score d := by
  apply Fintype.sum_equiv (perm k)
  intro i
  change score (rev k i.val) (a i.val) (a (2^k+i.val))=
    score (rev k i.val) (d (2*rev k i.val)) (d (2*rev k i.val+1))
  have fit:=bounded k i.val
  have l:=ok (2*rev k i.val) (by rw [pow_succ];omega)
  have h:=ok (2*rev k i.val+1) (by rw [pow_succ];omega)
  rw [low_even,involutive i.isLt] at l
  rw [low_odd,involutive i.isLt] at h
  rw [l,h]

def roundLoop
    (score : Nat→S→Rows X→V) (step : Nat→C→Rows X→Rows X) (respond : S→V→C×S) :
    Nat→S→Rows X→List V×X×S :=
  Nat.rec (fun ctx rows => ([],rows 0,ctx)) (fun k recurse ctx rows =>
    let msg := score k ctx rows
    let next := respond ctx msg
    let tail := recurse next.2 (step k next.1 rows)
    (msg :: tail.1,tail.2))

theorem transcript [AddCommMonoid V] (mix : C→X→X→X) (term : Nat→S→Nat→X→X→V)
    (respond : S→V→C×S) (k : Nat) (ctx : S) (d a : Rows X) (ok : represents k d a) :
    roundLoop (fun k ctx=>halves k (term k ctx)) (inplace mix) respond k ctx a =
      roundLoop (fun k ctx=>adjacent k (term k ctx)) (fun _=>direct mix) respond k ctx d := by
  induction k generalizing ctx d a with
  | zero =>
    have h:=ok 0 (by decide)
    change ([], a 0, ctx) = (([] : List V), d 0, ctx)
    rw [show a 0 = d 0 from h]
  | succ k ih =>
    have score:=same_score ok (term k ctx)
    simp only [roundLoop,score]
    generalize e : respond ctx (adjacent k (term k ctx) d)=answer
    rcases answer with ⟨c,next⟩
    have tail := ih next _ _ (leaves mix ok c)
    unfold roundLoop at tail
    rw [tail]

theorem packed_start (k : Nat) (d : Rows X) : represents k d (fun i=>d (rev k i)) := by
  intro j fit;simp only [involutive fit]

/-- Physical quarters supply the two logical neighboring folded rows to
one weighted pair task. This also determines how to address its weight. -/
theorem task_reads (k i : Nat) (fit : i<2^k) :
    let j:=rev k i
    rev (k+2) (4*j)=i ∧ rev (k+2) (4*j+1)=2*(2^k)+i ∧
      rev (k+2) (4*j+2)=2^k+i ∧ rev (k+2) (4*j+3)=3*(2^k)+i := by
  simpa only [involutive fit] using quarters k (rev k i)

end ParallelFold

namespace ParallelFold
set_option autoImplicit false
variable {X V C : Type}
/-- A worker, indexed by its physical quarter-row offset, owns both new
low rows at that offset and reads the two matching old high rows. -/
def worker (mix : C→X→X→X) (c : C) (n g : Nat) (old : Rows X) : Rows X :=
  fun j=>if j<2*n ∧ j%n=g then mix c (old j) (old (2*n+j)) else old j

def afterTasks (mix : C→X→X→X) (c : C) (n : Nat) (done : List Nat) (a : Rows X) : Rows X :=
  fun j=>if j<2*n ∧ j%n∈done then mix c (a j) (a (2*n+j)) else a j

theorem addresses {n g j : Nat} (glo : g<n) :
    (j<2*n ∧ j%n=g) ↔ (j=g ∨ j=n+g) := by
  constructor
  · rintro ⟨small,eq⟩
    by_cases half:j<n
    · exact Or.inl (by simpa [Nat.mod_eq_of_lt half] using eq)
    · have sub:j-n<n := by omega
      have e:j%n=j-n := by
        calc
          _ = (n+(j-n))%n := by rw [Nat.add_sub_of_le (by omega : n≤j)]
          _ = _ := by simp [Nat.mod_eq_of_lt sub]
      exact Or.inr (by omega)
  · rintro (rfl|rfl) <;> simp [Nat.mod_eq_of_lt glo] <;> omega

theorem worker_step (mix : C→X→X→X) (c : C) (n g : Nat) (done : List Nat)
    (a : Rows X) (fresh : g∉done) :
    worker mix c n g (afterTasks mix c n done a)=afterTasks mix c n (g::done) a := by
  funext j
  by_cases inside:j<2*n
  · by_cases hit:j%n=g
    · have outside : ¬2*n+j<2*n := by omega
      simp [worker,afterTasks,inside,hit,fresh,outside]
    · simp [worker,afterTasks,inside,hit]
  · simp [worker,afterTasks,inside]

/-- Foldl over any permutation of the worker offsets realizes precisely
one simultaneous in-place phase, including the untouched upper half. -/
theorem workers_prefix (mix : C→X→X→X) (c : C) (n : Nat) (a : Rows X) (order done : List Nat)
    (nd : order.Nodup) (disjoint : ∀g∈order,g∉done) :
    order.foldl (fun old g=>worker mix c n g old) (afterTasks mix c n done a)=
      afterTasks mix c n (order.reverse++done) a := by
  induction order generalizing done with
  | nil => rfl
  | cons g tail ih =>
    have facts:=List.nodup_cons.mp nd
    have fresh:=disjoint g List.mem_cons_self
    rw [List.foldl_cons,worker_step _ _ _ _ _ _ fresh]
    rw [ih (g::done) facts.2]
    · simp [List.reverse_cons,List.append_assoc]
    · intro x h mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact facts.1 h
      · exact disjoint x (List.mem_cons_of_mem _ h) mem

theorem worker_phase (mix : C→X→X→X) (c : C) (k : Nat) (a : Rows X) (order : List Nat)
    (permutes : order.Perm (List.range (2^k))) :
    order.foldl (fun old g=>worker mix c (2^k) g old) a=inplace mix (k+1) c a := by
  have nd := permutes.nodup_iff.mpr List.nodup_range
  have h:=workers_prefix mix c (2^k) a order [] nd (by simp)
  have base : afterTasks mix c (2^k) [] a=a := by funext j;simp [afterTasks]
  rw [base] at h
  rw [h]
  funext j
  have has : j%2^k∈order := permutes.mem_iff.mpr (List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  simp only [afterTasks,List.append_nil,List.mem_reverse,has,and_true,inplace,pow_succ]
  rw [Nat.mul_comm 2 (2^k)]

/-- A worker's own values are final immediately after it writes them,
independently of earlier workers. Thus its nonlinear score can be accumulated
inside the same dispatch. -/
theorem ready (mix : C→X→X→X) (c : C) {n g : Nat} (fit : g<n) (done : List Nat)
    (fresh : g∉done) (a : Rows X) (score : Nat→X→X→V) (j : Nat) :
    let rows:=worker mix c n g (afterTasks mix c n done a)
    score j (rows g) (rows (n+g)) =
      score j (mix c (a g) (a (2*n+g))) (mix c (a (n+g)) (a (2*n+(n+g)))) := by
  rw [worker_step _ _ _ _ _ _ fresh]
  dsimp only
  simp [afterTasks,show g<2*n by omega,show n+g<2*n by omega,Nat.mod_eq_of_lt fit]
end ParallelFold


namespace ParallelFold
set_option autoImplicit false
abbrev StateRow (F : Type) := Fin 1600 → F

/-- The field-position permutation used by verifier::keccak::along. -/
def position (j x : Nat) := 64 * (((j / 64 % 5 + x) % 5) + 5 * (j / 64 / 5)) + j % 64
theorem position_lt (j : Fin 1600) (x : Nat) : position j.val x < 1600 := by
  have h := j.isLt
  unfold position
  omega
def along (j : Fin 1600) (x : Nat) : Fin 1600 := ⟨position j.val x, position_lt j x⟩

variable {F S : Type} [AddCommMonoid F] [Mul F]

def bind (c : F) (l h : StateRow F) : StateRow F := fun j => l j + c * (l j + h j)

/-- The zero, infinity, and exceptional one coordinates consumed by the
stable Keccak table rounds, including the logical equality weight. -/
def keccakScore (w : StateRow F) (κ : F) (eq : Nat → F) (one : Bool)
    (p : Nat) (l h : StateRow F) : F × F × F :=
  let atRow (r : StateRow F) := ∑ j : Fin 1600,
    (w j * (κ + r (along j 1)) + κ * w (along j 2)) * r (along j 2)
  (eq p * atRow l,
   eq p * ∑ j : Fin 1600,
     (w j * (l (along j 1) + h (along j 1))) * (l (along j 2) + h (along j 2)),
   if one then eq p * atRow h else 0)

def roundTerm (weights : Nat → S → StateRow F) (κ : Nat → S → F)
    (eq : Nat → S → Nat → F) (one : Nat → S → Bool) (k : Nat) (ctx : S) :=
  keccakScore (weights k ctx) (κ k ctx) (eq k ctx) (one k ctx)

/-- Post-skip Keccak table folding. For arbitrary input rows, public weights,
and challenge transcript, all messages, the final 1600-element row, and
the final transcript state agree. A fused phase tolerates every worker
ordering. The final two conjuncts tie the index to machine operations
and compare the allocated F128 payloads of the two table layouts. -/
theorem keccak_parallel_fold
    (weights : Nat → S → StateRow F) (κ : Nat → S → F)
    (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → (F × F × F) → F × S) (k : Nat) (ctx : S) (d : Rows (StateRow F)) :
    (let term := roundTerm weights κ eq one
     roundLoop (fun t s => halves t (term t s)) (inplace bind) respond k ctx (fun i => d (rev k i)) =
     roundLoop (fun t s => adjacent t (term t s)) (fun _ => direct bind) respond k ctx d) ∧
    (∀ (c : F) (order : List Nat), order.Perm (List.range (2^k)) →
      order.foldl (fun old g => worker bind c (2^k) g old) d = inplace bind (k+1) c d) ∧
    (∀ (width i : Nat), k ≤ width → i < 2^k →
      (((BitVec.ofNat width i).reverse).rotateLeft k).toNat = rev k i) ∧
    (∀ (blocks segLog : Nat),
      let newFields := 2 * 1600 * (blocks * 2^segLog)
      newFields + newFields / 2 = newFields + 1600 * (blocks * 2^segLog)) := by
  refine ⟨transcript bind _ respond k ctx d _ (packed_start k d),
    fun c order permutes => worker_phase bind c k d order permutes,
    fun _ _ kw fit => machine_index kw fit, ?_⟩
  intro blocks segLog
  dsimp only
  omega
end ParallelFold

end B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09
namespace B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Applies the accepted parallel Keccak table transcript theorem from ETHPQ PR 529.
-- The stable prover pads 3, 6, 12 and 24 real segments onto power-of-two cubes.
-- We omit every fourth physical row while preserving all three Keccak round values.
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SegmentRows
open Finset B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold
set_option autoImplicit false
variable {X V C S : Type}
/-- The stable prover has 3, 6, 12 or 24 real segments on a padded cube.
In bit-reversed order, the absent fourth quarter is one row in every four. -/
def live (j : Nat) : Prop := j%4 < 3
instance (j : Nat) : Decidable (live j) := Nat.decLt _ _
def kept (n : Nat) := n-n/4
def physical (p : Nat) := p+p/3
theorem live_physical (p : Nat) : live (physical p) := by
  unfold live physical;omega
theorem round_trip (p : Nat) : kept (physical p)=p := by
  unfold kept physical;omega
theorem unrank {j : Nat} (h:live j) : physical (kept j)=j := by
  unfold kept physical live at *;omega
theorem fits (p n : Nat) : physical p<n ↔ p<kept n := by
  unfold kept physical;omega
theorem slot_lt {p n : Nat} (a:live p) (h:p<n) : kept p<kept n :=
  (fits _ n).mp ((unrank a).symm ▸ h)
def pull (zero : X) (bank : Rows X) (j : Nat) : X :=
  if live j then bank (kept j) else zero
theorem pull_live (zero : X) (bank : Rows X) (i : Nat) :
    pull zero bank (physical i) = bank i := by simp [pull,live_physical,round_trip]
def representsRows (zero : X) (n : Nat) (dense bank : Rows X) :=
  ∀j, j<n → dense j=pull zero bank j
def pack (dense : Rows X) : Rows X := fun i=>dense (physical i)
theorem pack_matches (zero : X) (n : Nat) (d : Rows X) (missing : ∀j,j<n → ¬live j → d j=zero) :
    representsRows zero n d (pack d) := by
  intro j hj
  by_cases h:live j
  · simp [pull,h,pack,unrank h]
  · simp [pull,h,missing j hj h]
theorem skipped_high {k j : Nat} (hj:j<2^k) (h:¬live j) : ¬live (2^k+j) := by
  rcases k with _|k
  · change j<1 at hj;unfold live at *;omega
  rcases k with _|k
  · change j<2 at hj;unfold live at *;omega
  rw [show 2^(k+1+1)=2^k*4 by rw [pow_succ,pow_succ];omega]
  unfold live at *;omega
def writeLow (zero : X) (mix : C→X→X→X) (k : Nat) (c : C) (bank : Rows X) : Rows X :=
  fun i => if i < kept (2^k) then mix c (bank i) (pull zero bank (2^k+physical i)) else bank i
theorem step_matches (zero : X) (mix : C→X→X→X) (clears : ∀c,mix c zero zero=zero)
    (k : Nat) (c : C) {d b : Rows X} (h:representsRows zero (2^(k+1)) d b) :
    representsRows zero (2^k) (inplace mix k c d) (writeLow zero mix k c b) := by
  intro j hj
  have lo:=h j (by rw [pow_succ];omega)
  have hi:=h (2^k+j) (by rw [pow_succ];omega)
  by_cases livej:live j
  · simp only [inplace,ite_eq_left hj,pull,ite_eq_left livej] at lo ⊢
    simp only [writeLow,ite_eq_left (slot_lt livej hj),unrank livej]
    rw [lo,hi]
  · simp only [inplace,ite_eq_left hj,lo,hi,pull,ite_eq_right livej,ite_eq_right (skipped_high hj livej),clears]
end SegmentRows

namespace SegmentRows
open Finset B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold
set_option autoImplicit false
variable {X V C S : Type} [AddCommMonoid V]
def liveFin (n : Nat) := (Finset.univ : Finset (Fin n)).filter (fun j => live j.val)
def keepMap {n : Nat} (j : Fin (kept n)) : Fin n :=
  ⟨physical j.val,(fits _ _).mpr j.isLt⟩
theorem live_sum (n : Nat) (f : Nat→V) (drop : ∀j,j<n → ¬live j → f j=0) :
    (∑ i : Fin (kept n), f (physical i.val)) = ∑j : Fin n,f j.val := by
  calc
    _ = ∑j ∈ liveFin n,f j.val := by
      apply Finset.sum_bij (fun a _=>keepMap a)
      · intro a _;simp [liveFin,keepMap,live_physical]
      · intro a _ b _ e
        have he:=congrArg (fun i:Fin n=>kept i.val) e
        exact Fin.ext (by simpa [keepMap,round_trip] using he)
      · intro b hb
        have on : live b.val := (mem_filter.mp hb).2
        exact ⟨⟨kept b.val,slot_lt on b.isLt⟩,mem_univ _,Fin.ext (unrank on)⟩
      · intro a _;rfl
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro b _ absent
      apply drop _ b.isLt
      intro on;exact absent (mem_filter.mpr ⟨mem_univ _,on⟩)
def compactScore (zero : X) (k : Nat) (term : Nat→X→X→V) (b : Rows X) : V :=
  ∑i : Fin (kept (2^k)), term (rev k (physical i.val)) (b i.val)
    (pull zero b (2^k+physical i.val))
theorem same_score (zero : X) (k : Nat) (term : Nat→X→X→V) (vanish : ∀j,term j zero zero=0)
    {d b : Rows X} (rep:representsRows zero (2^(k+1)) d b) :
    compactScore zero k term b = halves k term d := by
  let f := fun j=>term (rev k j) (d j) (d (2^k+j))
  have small (j : Nat) (hj:j<2^k) := rep j (by rw [pow_succ];omega)
  have high (j : Nat) (hj:j<2^k) := rep (2^k+j) (by rw [pow_succ];omega)
  calc
    _ = ∑i : Fin (kept (2^k)), f (physical i.val) := by
      apply sum_congr rfl
      intro i _
      have h:physical i.val<2^k := (fits _ _).mpr i.isLt
      simp only [f,small _ h,high _ h,pull_live]
    _ = _ := live_sum _ f (by
      intro j hj miss
      simp only [f,small j hj,high j hj,pull,ite_eq_right miss,ite_eq_right (skipped_high hj miss),vanish])
theorem all_rounds (zero : X) (mix : C→X→X→X) (clears : ∀c,mix c zero zero=zero)
    (term : Nat→S→Nat→X→X→V) (vanish : ∀k s j,term k s j zero zero=0)
    (response : S→V→C×S) (k : Nat) (ctx : S) (d b : Rows X)
    (rep:representsRows zero (2^k) d b) :
    roundLoop (fun k ctx=>compactScore zero k (term k ctx)) (writeLow zero mix) response k ctx b =
      roundLoop (fun k ctx=>halves k (term k ctx)) (inplace mix) response k ctx d := by
  induction k generalizing ctx d b with
  | zero =>
    have same:=rep 0 (by decide)
    change ([],b 0,ctx) = (([]:List V),d 0,ctx)
    simp only [pull,show live 0 by decide,ite_true,show kept 0=0 by decide] at same
    rw [same]
  | succ k ih =>
    have eq:=same_score zero k (term k ctx) (vanish k ctx) rep
    simp only [roundLoop,eq]
    generalize h : response ctx (halves k (term k ctx) d)=reply
    obtain ⟨c,next⟩:=reply
    have tail:=ih next _ _ (step_matches zero mix clears k c rep)
    unfold roundLoop at tail
    rw [tail]
end SegmentRows

namespace SegmentRows
open Finset B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold
set_option autoImplicit false
variable {F S : Type} [AddCommMonoid F] [Mul F]
theorem zero_mix (rightZero : ∀ a:F,a*0=0) (c : F) : B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.bind c (0 : StateRow F) 0 = 0 := by
  funext j;simp [rightZero,B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.bind]
theorem zero_message (rightZero : ∀ a:F,a*0=0) (w : StateRow F) (κ : F) (eq : Nat → F) (exceptional : Bool) (j : Nat) :
    keccakScore w κ eq exceptional j 0 0=0 := by
  simp [keccakScore,rightZero]
theorem absent_quarter {j : Nat} (k : Nat) (absent : ¬live j) :
    3*2^k ≤ rev (k+2) j := by
  have e:j=4*(j/4)+3 := by unfold live at absent;omega
  have q:rev (k+2) j=3*2^k+rev k (j/4) := by
    conv_lhs => rw [e]
    exact (quarters k (j/4)).2.2.2
  omega
theorem exact_space (k : Nat) : kept (2^(k+2))=3*2^k := by
  rw [show 2^(k+2)=2^k*4 by rw [pow_add];rfl]
  unfold kept;omega
/-- The compact bank stores exactly the three real segment quarters. Its
equality-weighted Keccak scores, final row, and transcript state coincide with
a dense logical table at every challenge, including an exceptional claim zero. -/
theorem segment_keccak_fold (rightZero : ∀ a:F,a*0=0)
    (weights : Nat → S → StateRow F) (κ : Nat → S → F)
    (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → (F×F×F) → F×S) (k : Nat) (ctx : S) (d : Rows (StateRow F))
    (missing : ∀i,3*2^k ≤ i → i<2^(k+2) → d i=0) :
    (let term := roundTerm weights κ eq one
     let initial := fun i=>d (rev (k+2) (physical i))
     roundLoop (fun t s=>compactScore 0 t (term t s)) (writeLow 0 B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.bind) respond (k+2) ctx initial =
     roundLoop (fun t s=>adjacent t (term t s)) (fun _=>direct B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.bind) respond (k+2) ctx d) ∧
    kept (2^(k+2))=3*2^k := by
  refine ⟨?_,exact_space _⟩
  let term:=roundTerm weights κ eq one
  let bank:=fun i=>d (rev (k+2) i)
  have rep : representsRows 0 (2^(k+2)) bank (pack bank) := by
    apply pack_matches
    intro i _ absent
    exact missing _ (absent_quarter k absent) (bounded _ _)
  have same:=all_rounds (0:StateRow F) B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.bind (zero_mix rightZero) term
    (fun t s j=>zero_message rightZero (weights t s) (κ t s) (eq t s) (one t s) j)
    respond (k+2) ctx bank (pack bank) rep
  exact same.trans (keccak_parallel_fold weights κ eq one respond (k+2) ctx d).1
end SegmentRows

namespace SegmentRows.Spec
open Finset
set_option autoImplicit false
variable {F S X C V : Type}
abbrev Row (F : Type) := Fin 1600 → F
def position (j x : Nat) := 64 * (((j / 64 % 5 + x) % 5) + 5 * (j / 64 / 5)) + j % 64
theorem position_lt (j : Fin 1600) (x : Nat) : position j.val x < 1600 := by
  have h := j.isLt
  unfold position
  omega
def along (j : Fin 1600) (x : Nat) : Fin 1600 := ⟨position j.val x, position_lt j x⟩

variable [AddCommMonoid F] [Mul F]

def bind (c : F) (l h : Row F) : Row F := fun j => l j + c * (l j + h j)

def keccakScore (w : Row F) (κ : F) (eq : Nat → F) (one : Bool)
    (p : Nat) (l h : Row F) : F × F × F :=
  let atRow (r : Row F) := ∑ j : Fin 1600,
    (w j * (κ + r (along j 1)) + κ * w (along j 2)) * r (along j 2)
  (eq p * atRow l,
   eq p * ∑ j : Fin 1600,
     (w j * (l (along j 1) + h (along j 1))) * (l (along j 2) + h (along j 2)),
   if one then eq p * atRow h else 0)

def roundTerm (weights : Nat → S → Row F) (κ : Nat → S → F)
    (eq : Nat → S → Nat → F) (one : Nat → S → Bool) (k : Nat) (ctx : S) :=
  keccakScore (weights k ctx) (κ k ctx) (eq k ctx) (one k ctx)

def roundLoop
    (score : Nat→S→(Nat → X)→V) (step : Nat→C→(Nat → X)→(Nat → X)) (respond : S→V→C×S) :
    Nat→S→(Nat → X)→List V×X×S :=
  Nat.rec (fun ctx rows => ([],rows 0,ctx)) (fun k recurse ctx rows =>
    let msg := score k ctx rows
    let next := respond ctx msg
    let tail := recurse next.2 (step k next.1 rows)
    (msg :: tail.1,tail.2))

def adjacent [AddCommMonoid V] (k : Nat) (score : Nat→X→X→V) (rows : (Nat → X)) : V :=
  ∑j : Fin (2^k),score j.val (rows (2*j.val)) (rows (2*j.val+1))
def direct (mix : C→X→X→X) (c : C) (a : (Nat → X)) : (Nat → X) :=
  fun j=>mix c (a (2*j)) (a (2*j+1))

/-- Bit reversal with a structurally recursive width and no index bounds. -/
def reversed (k : Nat) : Nat → Nat :=
  Nat.rec (fun _=>0) (fun k previous i=>i%2*2^k+previous (i/2)) k
theorem reversed_eq (k i : Nat) : reversed k i = B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.rev k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => change i%2*2^k+reversed k (i/2)=i%2*2^k+B_7e249a8d733d62a9f8d69fad3b49659d12b8d209f94e50919e92efaa77247a09.ParallelFold.rev k (i/2);rw [ih]
def score [AddCommMonoid V] (zero : X) (k : Nat) (term : Nat→X→X→V) (b : Nat→X) : V :=
  ∑i : Fin (kept (2^k)), term (reversed k (physical i.val)) (b i.val)
    (pull zero b (2^k+physical i.val))
theorem score_eq [AddCommMonoid V] (zero : X) (k : Nat) (term : Nat→X→X→V) (b : Nat→X) :
    score zero k term b = compactScore zero k term b := by simp only [score,compactScore,reversed_eq]
theorem compact_keccak (rightZero : ∀a:F,a*0=0)
    (weights : Nat→S→Row F) (κ : Nat→S→F) (eq : Nat→S→Nat→F) (one : Nat→S→Bool)
    (respond : S→(F×F×F)→F×S) (k : Nat) (ctx : S) (d : Nat→Row F)
    (missing : ∀i,3*2^k ≤ i → i<2^(k+2) → d i=0) :
    (let term := roundTerm weights κ eq one
     roundLoop (fun t s=>score 0 t (term t s)) (writeLow 0 Spec.bind) respond (k+2) ctx
       (fun i=>d (reversed (k+2) (physical i))) =
     roundLoop (fun t s=>adjacent t (term t s)) (fun _=>direct Spec.bind) respond (k+2) ctx d) ∧
    kept (2^(k+2))=3*2^k := by
  have compare (t : Nat) (s : S) :
      score (0:Row F) t (roundTerm weights κ eq one t s) =
        compactScore 0 t (roundTerm weights κ eq one t s) :=
    funext (fun b=>score_eq _ _ _ b)
  simp only [compare,reversed_eq]
  exact segment_keccak_fold rightZero weights κ eq one respond k ctx d missing
end SegmentRows.Spec

end B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a

namespace FirstFold
open Finset
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows.Spec
set_option autoImplicit false
variable {F : Type} [CommSemiring F]
abbrev Triple (F : Type) := F × F × F
def scaled (c : F) (v : Triple F) : Triple F := (c*v.1,c*v.2.1,c*v.2.2)
def representative {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (p : Nat) : Row F × Row F :=
  (key p).elim (0,0) rows
def original {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (i : Nat) : Row F :=
  if i%2=0 then (representative key rows (i/2)).1 else (representative key rows (i/2)).2
theorem half_even {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (p : Nat) :
    original key rows (2*p)=(representative key rows p).1 := by simp [original]
theorem half_odd {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (p : Nat) :
    original key rows (2*p+1)=(representative key rows p).2 := by
  simp only [original,show (2*p+1)%2=1 by omega,show (2*p+1)/2=p by omega];rfl
def groupWeight {t : Nat} (size : Nat) (key : Nat → Option (Fin t)) (eq : Nat → F) (task : Fin t) : F :=
  ∑ p : Fin size, if key p.val = some task then eq p.val else 0
theorem regroup {t : Nat} (size : Nat) (key : Nat → Option (Fin t)) (eq : Nat → F) (v : Fin t → F) :
    (∑ a : Fin t, groupWeight size key eq a * v a) = ∑ p : Fin size, eq p.val * (key p.val).elim 0 v := by
  simp only [groupWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  cases h : key p.val with
  | none => simp
  | some a => simp [ite_mul,zero_mul,Finset.sum_ite_eq']
def grouped {t : Nat} (size : Nat) (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F)
    (w : Row F) (κ : F) (eq : Nat → F) (one : Bool) : Triple F :=
  ∑ a : Fin t, scaled (groupWeight size key eq a) (keccakScore w κ (fun _ => 1) one 0 (rows a).1 (rows a).2)
theorem score_factors (w : Row F) (κ : F) (eq : Nat → F) (one : Bool) (p : Nat) (l h : Row F) :
    keccakScore w κ eq one p l h = scaled (eq p) (keccakScore w κ (fun _=>1) one 0 l h) := by
  cases one <;> simp [keccakScore,scaled]
theorem zero_score (w : Row F) (κ : F) (one : Bool) : keccakScore w κ (fun _=>1) one 0 0 0 = (0:Triple F) := by
  simp [keccakScore]
end FirstFold

namespace FirstFold
open Finset
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows.Spec
set_option autoImplicit false
variable {F : Type} [CommSemiring F]
theorem triple_sum {ι : Type} {s : Finset ι} (f : ι → Triple F) :
    ∑ x ∈ s, f x = (∑ x ∈ s,(f x).1, ∑ x ∈ s,(f x).2.1, ∑ x ∈ s,(f x).2.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert x xs h ih => simp only [Finset.sum_insert h,ih];rfl

theorem first_equal {t : Nat} (k : Nat) (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F)
    (w : Row F) (κ : F) (eq : Nat → F) (one : Bool) :
    grouped (2^k) key rows w κ eq one = adjacent k (keccakScore w κ eq one) (original key rows) := by
  let v := fun a : Fin t => keccakScore w κ (fun _=>1) one 0 (rows a).1 (rows a).2
  let wk := groupWeight (2^k) key eq
  let raw := fun p : Fin (2^k) => (key p.val).elim (0:Triple F) v
  have at_p (p : Fin (2^k)) : keccakScore w κ eq one p.val (original key rows (2*p.val)) (original key rows (2*p.val+1)) = scaled (eq p.val) (raw p) := by
    rw [half_even,half_odd,score_factors]
    unfold representative raw
    cases h : key p.val with
    | none => simp [zero_score]
    | some a => rfl
  change (∑ a,scaled (wk a) (v a)) = ∑ p : Fin (2^k), _
  simp_rw [at_p]
  rw [triple_sum, triple_sum (fun p : Fin (2^k) => scaled (eq p.val) (raw p))]
  simp only [scaled,wk,regroup]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals dsimp only
  all_goals apply Finset.sum_congr rfl; intro p _; unfold raw; cases key p.val <;> rfl
end FirstFold

namespace FirstFold
open Finset
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows.Spec
set_option autoImplicit false
variable {F S : Type} [CommSemiring F]
def generate {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F) (c : F) (p : Nat) : Row F :=
  (key p).elim 0 (fun a => bind c (source a).1 (source a).2)
theorem bound_row {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F) (c : F) :
    generate key source c = direct bind c (original key source) := by
  funext p
  change _ = bind c (original key source (2*p)) (original key source (2*p+1))
  rw [half_even,half_odd]
  unfold generate representative
  cases h : key p with
  | none => funext j; simp [Spec.bind]
  | some a => rfl

def streamed {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F)
    (weights : Nat → S → Row F) (κ : Nat → S → F) (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → Triple F → F × S) (k : Nat) (ctx : S) : List (Triple F) × Row F × S :=
  let h := k+2
  let message := grouped (2^h) key source (weights h ctx) (κ h ctx) (eq h ctx) (one h ctx)
  let (c,next) := respond ctx message
  let term := roundTerm weights κ eq one
  let bank := fun i => generate key source c (reversed h (physical i))
  let tail := roundLoop (fun u v=>score 0 u (term u v)) (writeLow 0 bind) respond h next bank
  (message::tail.1,tail.2)

theorem same_transcript {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F)
    (weights : Nat → S → Row F) (κ : Nat → S → F) (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → Triple F → F × S) (k : Nat) (ctx : S)
    (padding : ∀ i, 3*2^k ≤ i → i < 2^(k+2) → key i = none) :
    streamed key source weights κ eq one respond k ctx =
      roundLoop (fun u v=>adjacent u (roundTerm weights κ eq one u v)) (fun _=>direct bind)
        respond (k+2+1) ctx (original key source) := by
  let h := k+2
  let term := roundTerm weights κ eq one
  let message := grouped (2^h) key source (weights h ctx) (κ h ctx) (eq h ctx) (one h ctx)
  have initial : message = adjacent h (term h ctx) (original key source) := first_equal ..
  let answer := respond ctx message
  let c := answer.1
  let next := answer.2
  let d := generate key source c
  have absent (i : Nat) (lo : 3*2^k ≤ i) (hi : i < 2^(k+2)) : d i=0 := by simp [d,generate,padding i lo hi]
  have tail := (compact_keccak (F:=F) mul_zero weights κ eq one respond k next d absent).1
  let suffix := fun (v : Triple F) => roundLoop (fun u st=>adjacent u (term u st)) (fun _=>direct Spec.bind)
    respond h (respond ctx v).2 (direct Spec.bind (respond ctx v).1 (original key source))
  let denseMsg := adjacent h (term h ctx) (original key source)
  change (message :: _,_) = (denseMsg :: (suffix denseMsg).1,(suffix denseMsg).2)
  rw [show denseMsg = message from initial.symm]
  have last : roundLoop (fun u st=>adjacent u (term u st)) (fun _=>direct Spec.bind) respond h next d = suffix message := by
    dsimp only [suffix]
    rw [← bound_row]
  exact congrArg (fun r : List (Triple F) × Row F × S => (message::r.1,r.2)) (tail.trans last)
end FirstFold

namespace FirstFold
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows
open B_7d0a9b0c4dfc4218c4f6b82cd7fb00f1d19717551a5620d4d80a91d46feb546a.SegmentRows.Spec
set_option autoImplicit false
variable {F S : Type} [CommSemiring F]
def low {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (p : Nat) : Row F :=
  (representative key rows p).1
def regenerate {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) (c : F) (p : Nat) : Row F :=
  bind c (low key rows p) ((key p).elim 0 (fun a=>(rows a).2))
theorem regenerate_eq {t : Nat} (key : Nat → Option (Fin t)) (rows : Fin t → Row F × Row F) :
    regenerate key rows=generate key rows := by
  funext c p
  unfold regenerate low representative generate
  cases key p with
  | none => funext j;simp [Spec.bind]
  | some a => rfl
def cachedTranscript {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F)
    (weights : Nat → S → Row F) (κ : Nat → S → F) (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → Triple F → F × S) (k : Nat) (ctx : S) : List (Triple F) × Row F × S :=
  let h := k+2
  let msg := grouped (2^h) key source (weights h ctx) (κ h ctx) (eq h ctx) (one h ctx)
  let (c,next) := respond ctx msg
  let term := roundTerm weights κ eq one
  let bank := fun i => regenerate key source c (reversed h (physical i))
  let suffix := roundLoop (fun u v=>score 0 u (term u v)) (writeLow 0 bind) respond h next bank
  (msg::suffix.1,suffix.2)
theorem complete {t : Nat} (key : Nat → Option (Fin t)) (source : Fin t → Row F × Row F)
    (weights : Nat → S → Row F) (κ : Nat → S → F) (eq : Nat → S → Nat → F) (one : Nat → S → Bool)
    (respond : S → Triple F → F × S) (k : Nat) (ctx : S)
    (padding : ∀ i, 3*2^k ≤ i → i < 2^(k+2) → key i = none) :
    cachedTranscript key source weights κ eq one respond k ctx =
      roundLoop (fun u v => adjacent u (roundTerm weights κ eq one u v)) (fun _ => direct Spec.bind)
        respond (k+2+1) ctx (original key source) := by
  unfold cachedTranscript
  rw [regenerate_eq]
  exact same_transcript key source weights κ eq one respond k ctx padding
end FirstFold
#print axioms FirstFold.complete

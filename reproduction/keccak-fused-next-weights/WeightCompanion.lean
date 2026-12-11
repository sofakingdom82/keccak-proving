import Mathlib.Tactic
namespace B_aecdd16cf2d754f09df7e6991a2d473fc8568d12314abf241291effdcd8098a3
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Sharp mixed-product count and fused prover and verifier next-layer weights for the pinned Keccak transcript.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000


namespace TransitionWeights
open Finset
variable {F : Type*} [Field F] [CharP F 2]

abbrev Col (F : Type*) := ZMod 5 → ZMod 64 → F
abbrev State (F : Type*) := ZMod 5 → ZMod 5 → ZMod 64 → F

def Jump (C : Col F) (u : ZMod 5) (v : ZMod 64) :=
  ∀ x z, C x z = C (x+u) z + C (x-u) (z+v)

private theorem cancel_pair (a b c : F) : (a+b)+(b+c)=a+c := by
  rw [← add_assoc, add_assoc a, CharTwo.add_self_eq_zero, add_zero]

private theorem twice {C : Col F} {u : ZMod 5} {v : ZMod 64} (h : Jump C u v) :
    Jump C (u+u) (v+v) := by
  intro x z
  calc
    C x z = C (x+u) z + C (x-u) (z+v) := h x z
    _ = (C ((x+u)+u) z + C x (z+v)) + (C x (z+v) + C ((x-u)-u) ((z+v)+v)) := by
      conv_lhs => rw [h (x+u) z, h (x-u) (z+v)]
      simp only [add_sub_cancel_right,sub_add_cancel]
    _ = _ := by rw [cancel_pair]; congr 2 <;> ring

/-- The column-parity map in the transposed theta has trivial kernel over every
characteristic-two field. Six doublings remove the 64-cycle slice coordinate. -/
theorem column_injective (C : Col F)
    (h : ∀ x z, C x z + C (x+1) z + C (x-1) (z+1) = 0) : C = 0 := by
  have jump : Jump C 1 1 := by
    intro x z
    have a := h x z
    have b := CharTwo.add_self_eq_zero (C (x+1) z + C (x-1) (z+1))
    linear_combination a - b
  have last := twice (twice (twice (twice (twice (twice jump)))))
  have J : Jump C (-1) 0 := by convert last using 1 <;> decide
  have adjacent (x : ZMod 5) (z : ZMod 64) : C (x+1) z = C x z + C (x+2) z := by
    have e := J (x+1) z
    simpa only [add_zero,sub_neg_eq_add,show x+1+(-1)=x by ring,show x+1+1=x+2 by ring] using e
  have per (x : ZMod 5) (z : ZMod 64) : C (x+3) z = C x z := by
    have e := adjacent x z
    have f := adjacent (x+1) z
    rw [show x+1+1=x+2 by ring, show x+1+2=x+3 by ring] at f
    have b := CharTwo.add_self_eq_zero (C x z)
    linear_combination -e -f -b
  have step (x : ZMod 5) (z : ZMod 64) : C (x+1) z = C x z := by
    rw [show x+1=(x+3)+3 by rw [add_assoc]; congr 1 <;> decide]
    rw [per,per]
  funext x z
  have e := adjacent x z
  rw [show x+2=(x+1)+1 by ring, step (x+1) z, step x z] at e
  change C x z = 0
  simpa only [CharTwo.add_self_eq_zero] using e

def columns (g : State F) : Col F := fun x z => ∑ y : ZMod 5, g x y z

def thetaT (g : State F) : State F := fun x y z =>
  g x y z + columns g (x+1) z + columns g (x-1) (z+1)

theorem theta_zero (g : State F) (h : thetaT g = 0) : g = 0 := by
  have col : columns g = 0 := by
    apply column_injective
    intro x z
    have sum : (∑ y : ZMod 5, thetaT g x y z) = 0 := by rw [h]; simp
    have five (v : F) : (5:ℕ) • v = v := by
      rw [show 5=2+2+1 by decide,add_nsmul,add_nsmul,two_nsmul,one_nsmul,CharTwo.add_self_eq_zero,zero_add]
    simpa only [thetaT,sum_add_distrib,sum_const,card_univ,ZMod.card,five,columns] using sum
  funext x y z
  have e := congrFun (congrFun (congrFun h x) y) z
  simpa [thetaT,col] using e

end TransitionWeights

namespace TransitionWeights
open Finset
variable {F : Type*} [Field F] [CharP F 2]

abbrev Lane := ZMod 5 × ZMod 5
abbrev Addr := Lane × ZMod 64
abbrev Vector (F : Type*) := Addr → F

/-- The pinned rho/pi source map. The rotation can be specialized to any lane table. -/
def piLane : Lane ≃ Lane where
  toFun p := (p.2,2*p.1+3*p.2)
  invFun p := (3*(p.2-3*p.1),p.1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def rho (p : Lane) : ZMod 64 :=
  (([0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14] : List ℕ).getD
    (p.1.val+5*p.2.val) 0 : ℕ)

def permPos (r : Lane → ZMod 64) : Addr ≃ Addr where
  toFun p := (piLane p.1,p.2+r p.1)
  invFun p := (piLane.symm p.1,p.2-r (piLane.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

def initial (r : Lane → ZMod 64) (v : Vector F) : State F :=
  fun x y z => v ((y,2*x+3*y),z+r (x,y))

def transform (r : Lane → ZMod 64) (v : Vector F) : Vector F :=
  fun p => thetaT (initial r v) p.1.1 p.1.2 p.2

def mapWeights (r : Lane → ZMod 64) : Vector F →ₗ[F] Vector F where
  toFun := transform r
  map_add' := by
    intro a b
    funext p
    simp [transform,initial,thetaT,columns,sum_add_distrib]
    abel
  map_smul' := by
    intro t v
    funext p
    simp [transform,initial,thetaT,columns,Finset.mul_sum,mul_add]

theorem injective_map (r : Lane → ZMod 64) : Function.Injective (mapWeights (F := F) r) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v h
  have z : thetaT (initial r v) = 0 := by
    funext x y i
    exact congrFun h ((x,y),i)
  have gone := theta_zero _ z
  funext p
  obtain ⟨⟨⟨x,y⟩,i⟩,rfl⟩ := (permPos r).surjective p
  exact congrFun (congrFun (congrFun gone x) y) i

def laneScale (a : Lane → F) (β : F) (l : Lane) :=
  a l + β * (a (l.1-1,l.2) + β * a (l.1-2,l.2))

def outer (a : Lane → F) (z : ZMod 64 → F) : Vector F := fun p => a p.1*z p.2

/-- The one omitted product per lane is recovered from the equality-weight normalization. -/
def residual (a : Lane → F) (z : ZMod 64 → F) : Vector F := fun p =>
  if p.2=0 then a p.1 + ∑ j ∈ univ.erase (0 : ZMod 64), a p.1*z j else a p.1*z p.2

theorem residual_ok (a : Lane → F) (z : ZMod 64 → F) (hz : ∑ j, z j = 1) :
    residual a z = outer a z := by
  funext p
  unfold residual outer
  split_ifs with e
  · have v := mul_sum (univ : Finset (ZMod 64)) z (a p.1)
    rw [hz,mul_one] at v
    have s := sum_erase_add (univ : Finset (ZMod 64)) (fun j => a p.1*z j) (mem_univ (0 : ZMod 64))
    change _ = a p.1*z p.2
    rw [e]
    have d := CharTwo.add_self_eq_zero (∑ j ∈ univ.erase (0:ZMod 64), a p.1*z j)
    linear_combination v - s + d
  · rfl

end TransitionWeights

namespace TransitionWeights
open Module Submodule Finset
variable {F : Type*} [Field F] [CharP F 2] {k : ℕ}
abbrev Wire (F : Type*) := Option Lane → ZMod 64 → F
abbrev Test := Lane × Fin 63

/-- Restrict to beta zero and Boolean challenges. A padded lane produces the zero
table; each live lane and slice produces the corresponding single position. -/
def unitInput (l : Option Lane) (z : ZMod 64) : Vector F :=
  fun p => if l=some p.1 ∧ p.2=z then 1 else 0

inductive Readable {X Y : Type*} (g : Fin k → X → Y → F) : (X → Y → F) → Prop
  | lane (f : X → F) : Readable g (fun l _ => f l)
  | slice (f : Y → F) : Readable g (fun _ z => f z)
  | gate (i : Fin k) : Readable g (g i)
  | add {f h} : Readable g f → Readable g h → Readable g (fun l z => f l z+h l z)
  | scale (a : F) {f} : Readable g f → Readable g (fun l z => a*f l z)

abbrev Available (g : Fin k → Wire F) := Readable g

theorem restrict {X Y X' Y' : Type*} (g : Fin k → X → Y → F) {f}
    (hf : Readable g f) (l : X' → X) (z : Y' → Y) :
    Readable (fun i x y => g i (l x) (z y)) (fun x y => f (l x) (z y)) := by
  induction hf with
  | lane a => exact .lane _
  | slice a => exact .slice _
  | gate i => exact .gate i
  | add _ _ a b => exact .add a b
  | scale t _ a => exact .scale t a

def slot (i : Fin 63) : ZMod 64 := (⟨i.val+1,by omega⟩ : Fin 64)
private theorem slot_inj (i j : Fin 63) : slot i = slot j ↔ i=j := by
  change (⟨i.val+1,_⟩ : Fin 64) = ⟨j.val+1,_⟩ ↔ i=j
  simp [Fin.ext_iff]
private theorem slot_nonzero (i : Fin 63) : slot i ≠ 0 := by
  intro h; have e := congrArg (fun x : Fin 64 => x.val) h
  change i.val+1=0 at e; omega

def effect (v : Wire F) : Test → F := fun q =>
  v (some q.1) (slot q.2) - v (some q.1) 0 - v none (slot q.2) + v none 0

private theorem one_probe (n : Test) :
    effect (fun l z => unitInput (F := F) l z (n.1,slot n.2)) =
    fun q => if q=n then 1 else 0 := by
  funext q
  obtain ⟨i,a⟩ := n
  obtain ⟨j,b⟩ := q
  simp [effect,unitInput,slot_nonzero,Ne.symm (slot_nonzero a),slot_inj,Prod.mk.injEq,eq_comm]

private theorem within (g : Fin k → Wire F) {v : Wire F} (h : Available g v) :
    effect v ∈ span F (Set.range fun j => effect (g j)) := by
  induction h with
  | lane f =>
    have e : effect (fun l _ => f l) = 0 := by funext q; simp [effect]
    rw [e]; exact (span F _).zero_mem
  | slice f =>
    have e : effect (fun _ z => f z) = 0 := by funext q; simp [effect]
    rw [e]; exact (span F _).zero_mem
  | gate j => exact subset_span ⟨j,rfl⟩
  | @add f v _ _ hf hv =>
    have e : effect (fun l z => f l z + v l z) = effect f + effect v := by funext i; simp [effect];ring
    rw [e]; exact (span F _).add_mem hf hv
  | @scale a v _ hv =>
    have e : effect (fun l z => a*v l z) = a • effect v := by funext i; simp [effect];ring
    rw [e]; exact (span F _).smul_mem a hv

theorem linear_output {X Y : Type*} (g : Fin k → X → Y → F) (v : Addr → X → Y → F) (hv : ∀ i, Readable g (v i))
    (L : Vector F →ₗ[F] F) : Readable g (fun l z => L (fun p => v p l z)) := by
  classical
  let e (p : Addr) : Vector F := fun i => if i=p then 1 else 0
  have repr (w : Vector F) : w = ∑ i, w i • e i := by
    funext j; simp [e,Finset.sum_apply,mul_ite]
  have form : (fun l z => L (fun p => v p l z)) = fun l z =>
      ∑ i, L (e i)*v i l z := by
    funext l z
    conv_lhs => rw [repr (fun p => v p l z)]
    simp [mul_comm]
  rw [form]
  suffices h : ∀ s : Finset Addr, Readable g (fun l z => ∑ i ∈ s, L (e i)*v i l z) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Readable.lane (g := g) fun _ => (0:F))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using Readable.add (Readable.scale (L (e i)) (hv i)) ih

/-- The bound survives the full pinned transposed theta/rho/pi map, including the 25
source-lane scales and the 63 independent slice coordinates. -/
theorem image_lower (M : Vector F →ₗ[F] Vector F) (inj : Function.Injective M) (g : Fin k → Wire F)
    (h : ∀ i, Available g (fun l z => M (unitInput l z) i)) : 1575 ≤ k := by
  classical
  obtain ⟨undo,hu⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have invert (v : Vector F) : undo (M v) = v := LinearMap.congr_fun hu v
  have old (p : Addr) : Available g (fun l z => unitInput l z p) := by
    let read : Vector F →ₗ[F] F := (LinearMap.proj p).comp undo
    have cert := linear_output g (fun i l z => M (unitInput l z) i) h read
    simpa only [read,LinearMap.comp_apply,LinearMap.proj_apply,invert] using cert
  let V := span F (Set.range fun j => effect (g j))
  have one (n : Test) : (fun q => if q=n then (1:F) else 0) ∈ V := by
    rw [← one_probe];exact within g (old (n.1,slot n.2))
  have total : V = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    have repr : v = ∑ i : Test, v i • (fun q => if q=i then (1:F) else 0) := by
      funext j; simp [Finset.sum_apply,mul_ite]
    rw [repr]
    exact V.sum_mem fun i _ => V.smul_mem _ (one i)
  have cap := finrank_range_le_card (R:=F) (fun j => effect (g j))
  change finrank F V ≤ Fintype.card (Fin k) at cap
  rw [total,finrank_top,finrank_pi,Fintype.card_fin] at cap
  simpa [Test,Lane,Fintype.card_prod,ZMod.card] using cap


theorem weight_lower (r : Lane → ZMod 64) (g : Fin k → Wire F)
    (h : ∀ i, Available g (fun l z => mapWeights r (unitInput l z) i)) : 1575 ≤ k :=
  image_lower _ (injective_map r) g h

end TransitionWeights

namespace TransitionWeights
open Finset
variable {F : Type*} [Field F] [CharP F 2]

def eqWeight : List F → ℕ → F
  | [], i => if i=0 then 1 else 0
  | c::cs,i => (if i%2=0 then 1-c else c) * eqWeight cs (i/2)

private theorem pair_sum (n : ℕ) (f : ℕ → F) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem normalized (c : List F) : ∑ i ∈ range (2^c.length), eqWeight c i = 1 := by
  induction c with
  | nil => simp [eqWeight]
  | cons x cs ih =>
    rw [List.length_cons,Nat.pow_succ',pair_sum,← ih]
    apply sum_congr rfl
    intro i _
    simp only [eqWeight,show (2*i)%2=0 by omega,show (2*i+1)%2=1 by omega,
      show (2*i)/2=i by omega,show (2*i+1)/2=i by omega]
    simp; ring

def bitPoint : ℕ → ℕ → List F
  | 0,_ => []
  | n+1,j => (if j%2=0 then 0 else 1) :: bitPoint n (j/2)

theorem bit_len (n j : ℕ) : (bitPoint (F:=F) n j).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [bitPoint,ih]

theorem boolean_entry (n p q : ℕ) (hp : p<2^n) (hq : q<2^n) :
    eqWeight (F := F) (bitPoint n q) p = if p=q then 1 else 0 := by
  induction n generalizing p q with
  | zero => have : p=0 := by simpa using hp
            have : q=0 := by simpa using hq
            subst_vars; simp [eqWeight,bitPoint]
  | succ n ih =>
    rw [Nat.pow_succ'] at hp hq
    simp only [bitPoint,eqWeight,ih (p/2) (q/2) (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | ring

def number (l : Lane) := l.1.val + 5*l.2.val

theorem lane_number_lt (l : Lane) : number l < 25 := by
  have a := ZMod.val_lt l.1
  have b := ZMod.val_lt l.2
  unfold number;omega

theorem number_inj (l m : Lane) : number l = number m ↔ l=m := by
  constructor
  · intro h
    have a := ZMod.val_lt l.1; have b := ZMod.val_lt m.1
    unfold number at h
    exact Prod.ext ((ZMod.val_injective 5) (by omega)) ((ZMod.val_injective 5) (by omega))
  · rintro rfl;rfl

def verifiedWeights (a z : List F) (β : F) : Vector F :=
  mapWeights rho (outer (laneScale (fun l => eqWeight a (number l)) β)
    (fun j => eqWeight z j.val))

def probeLane (l : Option Lane) : List F := bitPoint 5 (l.elim 31 number)
def probeSlice (z : ZMod 64) : List F := bitPoint 6 z.val

theorem boolean_outer (l : Option Lane) (z : ZMod 64) :
    outer (laneScale (F := F) (fun i => eqWeight (probeLane l) (number i)) 0)
      (fun j => eqWeight (probeSlice z) j.val) =
      (fun p => if l=some p.1 ∧ p.2=z then 1 else 0) := by
  funext p
  change laneScale _ 0 p.1 * eqWeight (probeSlice z) p.2.val = _
  have b (j : ZMod 64) : j.val < 2^6 := ZMod.val_lt j
  have a (i : Lane) : number i < 2^5 := by have := lane_number_lt i; omega
  simp only [laneScale,zero_mul,add_zero,probeSlice,boolean_entry 6 _ _ (b _) (b _)]
  have eqz : p.2.val=z.val ↔ p.2=z := (ZMod.val_injective 64).eq_iff
  simp only [eqz]
  cases l with
  | none =>
    simp only [probeLane,Option.elim,boolean_entry 5 _ 31 (a _) (by decide)]
    have ne : number p.1 ≠ 31 := by have := lane_number_lt p.1;omega
    simp [ne]
  | some l =>
    simp [probeLane,boolean_entry 5 _ _ (a _) (a _),number_inj]
    split_ifs <;> simp_all

theorem boolean_weights (l : Option Lane) (z : ZMod 64) :
    verifiedWeights (probeLane l) (probeSlice z) (0:F) =
      mapWeights rho (fun p => if l=some p.1 ∧ p.2=z then 1 else 0) := by
  unfold verifiedWeights
  rw [boolean_outer]

end TransitionWeights

namespace TransitionWeights
open Finset
variable {F : Type*} [Field F] [CharP F 2] {k : ℕ}

abbrev Point (F : Type*) (n : ℕ) := {c : List F // c.length=n}
abbrev LanePoint (F : Type*) := Point F 5 × F

def laneFactor (c : LanePoint F) := laneScale (fun l => eqWeight c.1.1 (number l)) c.2
def sliceFactor (c : Point F 6) (j : ZMod 64) := eqWeight c.1 j.val
def next (a : LanePoint F) (z : Point F 6) : Vector F := verifiedWeights a.1.1 z.1 a.2

theorem slice_sum (c : Point F 6) : ∑ j, sliceFactor c j = 1 := by
  change (∑ j : Fin 64, eqWeight c.1 j.val) = 1
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [c.2,show (2:ℕ)^6=64 by decide] using normalized c.1

private theorem sums {X Y I : Type*} [DecidableEq I] (g : Fin k → X → Y → F) (s : Finset I)
    (v : I → X → Y → F) (hv : ∀ i ∈ s, Readable g (v i)) :
    Readable g (fun x y => ∑ i ∈ s, v i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using Readable.lane (g:=g) (fun _ => (0:F))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hv i (mem_insert_self _ _)) (ih (fun j hj => hv j (mem_insert_of_mem hj)))

theorem image_real_lower (M : Vector F →ₗ[F] Vector F) (inj : Function.Injective M) (g : Fin k → LanePoint F → Point F 6 → F)
    (h : ∀ i, Readable g (fun a z => M (outer (laneFactor a) (sliceFactor z)) i)) : 1575 ≤ k := by
  let l (x : Option Lane) : LanePoint F := (⟨probeLane x,bit_len _ _⟩,0)
  let z (y : ZMod 64) : Point F 6 := ⟨probeSlice y,bit_len _ _⟩
  apply image_lower M inj (fun j x y => g j (l x) (z y))
  intro i
  have sub := restrict g (h i) l z
  have eq : (fun x y => M (outer (laneFactor (l x)) (sliceFactor (z y))) i) =
      (fun x y => M (unitInput x y) i) := by
    funext x y
    exact congrArg (fun t => M t i) (boolean_outer (F:=F) x y)
  rw [eq] at sub
  exact sub


theorem bound_real (g : Fin k → LanePoint F → Point F 6 → F)
    (h : ∀ i, Readable g (fun a z => next a z i)) : 1575 ≤ k :=
  image_real_lower _ (injective_map rho) g h

def product (p : Test) (a : LanePoint F) (z : Point F 6) : F :=
  laneFactor a p.1 * sliceFactor z (slot p.2)

theorem family_upper {X Y : Type*} (A : X → Lane → F) (Z : Y → ZMod 64 → F)
    (hz : ∀ y, ∑ j, Z y j = 1) (M : Vector F →ₗ[F] Vector F) :
    ∃ g : Fin 1575 → X → Y → F,
      ∀ i, Readable g (fun a z => M (outer (A a) (Z z)) i) := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card Test=1575 by simp [Test,Lane,ZMod.card])
  let prod (p : Test) (a : X) (z : Y) := A a p.1 * Z z (slot p.2)
  let g := fun (i : Fin 1575) => prod (e.symm i)
  have readNZ (l : Lane) (j : ZMod 64) (hj : j≠0) :
      Readable g (fun a z => A a l * Z z j) := by
    have pos : 0<j.val := by
      by_contra! h
      apply hj
      apply (ZMod.val_injective 64)
      change j.val=0
      omega
    let i : Fin 63 := ⟨j.val-1,by have := ZMod.val_lt j;omega⟩
    have eqj : slot i=j := by
      apply ZMod.val_injective 64
      change j.val-1+1=j.val
      omega
    have gate : Readable g (prod (l,i)) := by
      simpa only [g,Equiv.symm_apply_apply] using Readable.gate (g:=g) (e (l,i))
    have eq : prod (l,i) = fun a z => A a l * Z z j := by
      funext a z
      change _ * Z z (slot i) = _
      rw [eqj]
    rw [eq] at gate
    exact gate
  have r (p : Addr) : Readable g (fun a z => outer (A a) (Z z) p) := by
    by_cases h : p.2=0
    · have e0 : (fun a z => outer (A a) (Z z) p) =
          fun a z => A a p.1 + ∑ j ∈ univ.erase (0:ZMod 64), A a p.1*Z z j := by
        funext a z
        rw [← residual_ok (A a) (Z z) (hz z)]
        simp [residual,h]
      rw [e0]
      exact .add (.lane _) (sums g _ _ (fun i hi => readNZ p.1 i (mem_erase.mp hi).1))
    · exact readNZ p.1 p.2 h
  refine ⟨g,fun i => ?_⟩
  exact linear_output g _ r ((LinearMap.proj i).comp M)



theorem image_real_upper (M : Vector F →ₗ[F] Vector F) :
    ∃ g : Fin 1575 → LanePoint F → Point F 6 → F,
      ∀ i, Readable g (fun a z => M (outer (laneFactor a) (sliceFactor z)) i) :=
  family_upper laneFactor sliceFactor slice_sum M

theorem attain_real :
    ∃ g : Fin 1575 → LanePoint F → Point F 6 → F,
      ∀ i, Readable g (fun a z => next a z i) :=
  image_real_upper (mapWeights rho)

/-- Exact mixed product count for the entire next-layer weight vector at the actual
Keccak lane map and all five lane, six slice and beta challenge coordinates. -/
theorem exact_next_weight_rank (F : Type*) [Field F] [CharP F 2] :
    IsLeast {k : ℕ | ∃ g : Fin k → LanePoint F → Point F 6 → F,
      ∀ i, Readable g (fun a z => next a z i)} 1575 := by
  constructor
  · exact attain_real
  · rintro k ⟨g,h⟩;exact bound_real g h

end TransitionWeights

namespace TransitionWeights
open Finset
variable {F : Type*} [Field F] [CharP F 2]

theorem eq_split (lo hi : List F) (l j : ℕ) (hj : j<2^lo.length) :
    eqWeight (lo++hi) (2^lo.length*l+j) = eqWeight lo j * eqWeight hi l := by
  induction lo generalizing j with
  | nil =>
    have z : j=0 := by simpa using hj
    subst j; simp [eqWeight]
  | cons c cs ih =>
    simp only [List.length_cons,Nat.pow_succ'] at hj ⊢
    have e : 2*2^cs.length*l+j = 2*(2^cs.length*l)+j := by ring
    have m : (2*(2^cs.length*l)+j)%2=j%2 := by omega
    have d : (2*(2^cs.length*l)+j)/2=2^cs.length*l+j/2 := by omega
    simp only [List.cons_append,eqWeight,e,m,d,ih (j/2) (by omega),mul_assoc]

def sourceWeight (a z : List F) (l : Lane) (j : ZMod 64) :=
  eqWeight (z++a) (64*number l+j.val)

/-- Scatter from the original loop: a source column contributes to itself and to its next two neighbors. -/
def scatter (a z : List F) (β : F) (p : Addr) : F :=
  ∑ x : ZMod 5, (
    (if p.1.1=x then sourceWeight a z (x,p.1.2) p.2 else 0) +
    (if p.1.1=x+1 then β*sourceWeight a z (x,p.1.2) p.2 else 0) +
    (if p.1.1=x+2 then β^2*sourceWeight a z (x,p.1.2) p.2 else 0))

theorem scatter_outer (a : LanePoint F) (z : Point F 6) :
    scatter a.1.1 z.1 a.2 = outer (laneFactor a) (sliceFactor z) := by
  funext p
  have single (l : Lane) : sourceWeight a.1.1 z.1 l p.2 =
      eqWeight z.1 p.2.val * eqWeight a.1.1 (number l) := by
    unfold sourceWeight
    have e : (2:ℕ)^z.1.length=64 := by rw [z.2];decide
    simpa only [e] using eq_split z.1 a.1.1 (number l) p.2.val (by rw [e];exact ZMod.val_lt _)
  have sh1 (x : ZMod 5) : p.1.1=x+1 ↔ x=p.1.1-1 := by constructor <;> intro h <;> linear_combination -h
  have sh2 (x : ZMod 5) : p.1.1=x+2 ↔ x=p.1.1-2 := by constructor <;> intro h <;> linear_combination -h
  simp [scatter,sum_add_distrib,sh1,sh2,single,outer,laneFactor,laneScale,sliceFactor]
  ring

def compact (a : LanePoint F) (z : Point F 6) : Vector F :=
  transform rho (residual (laneFactor a) (sliceFactor z))

theorem transition (a : LanePoint F) (z : Point F 6) :
    compact a z = transform rho (scatter a.1.1 z.1 a.2) ∧ compact a z = next a z := by
  simp only [compact,scatter_outer,residual_ok _ _ (slice_sum z)]
  exact ⟨True.intro,rfl⟩

end TransitionWeights

namespace TransitionWeights
variable {F : Type*} [Field F] [CharP F 2]

/-- Concrete rho and pi, followed by the inverse-image placement and theta column additions. -/
def fusedResult (a : LanePoint F) (z : Point F 6) :=
  transform rho (outer (laneFactor a) (sliceFactor z))

theorem stable_transition_rank (F : Type*) [Field F] [CharP F 2] :
    IsLeast {k : ℕ | ∃ g : Fin k → LanePoint F → Point F 6 → F,
      ∀ i, Readable g (fun a z => fusedResult a z i)} 1575 := exact_next_weight_rank F

/-- Applying any injective linear postprocessing leaves the exact mixed cost unchanged.
The pinned Keccak transform is an instance by injective_map. -/
theorem image_rank (M : Vector F →ₗ[F] Vector F) (hi : Function.Injective M) :
    IsLeast {k : ℕ | ∃ g : Fin k → LanePoint F → Point F 6 → F,
      ∀ i, Readable g (fun a z => M (outer (laneFactor a) (sliceFactor z)) i)} 1575 := by
  exact ⟨image_real_upper M,fun k ⟨g,h⟩ => image_real_lower M hi g h⟩

/-- Even the Boolean protocol inputs need 1,575 mixed scalars. All normalized
slice tables, over arbitrary challenge domains and lane scales, attain this number.
Injective linear postprocessing includes the pinned Keccak transpose. -/
theorem normalized_rank {X Y : Type*} (M : Vector F →ₗ[F] Vector F) (hi : Function.Injective M)
    (A : X → Lane → F) (Z : Y → ZMod 64 → F) (hz : ∀ y, ∑ j, Z y j = 1) :
    (∀ k (g : Fin k → Wire F), (∀ i, Available g (fun l z => M (unitInput l z) i)) → 1575 ≤ k) ∧
    ∃ g : Fin 1575 → X → Y → F, ∀ i, Readable g (fun a z => M (outer (A a) (Z z)) i) := by
  exact ⟨fun k g h => image_lower M hi g h, family_upper A Z hz M⟩

end TransitionWeights

end B_aecdd16cf2d754f09df7e6991a2d473fc8568d12314abf241291effdcd8098a3
#print axioms B_aecdd16cf2d754f09df7e6991a2d473fc8568d12314abf241291effdcd8098a3.TransitionWeights.normalized_rank

#print axioms B_aecdd16cf2d754f09df7e6991a2d473fc8568d12314abf241291effdcd8098a3.TransitionWeights.stable_transition_rank
#print axioms B_aecdd16cf2d754f09df7e6991a2d473fc8568d12314abf241291effdcd8098a3.TransitionWeights.transition

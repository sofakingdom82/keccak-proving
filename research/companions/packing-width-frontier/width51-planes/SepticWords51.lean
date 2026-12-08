import HomogeneousWords
import QuadraticPlane50

namespace SepticWords51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 ExactBlocks NineQuintics RelativeCuts
open HomogeneousWords (form carry)

def catalog : Fin 4→Nat := ![151,173,217,227]
def modulus (i : Fin 4) := form 8 (catalog i)
abbrev R (i : Fin 4) := AdjoinRoot (modulus i)
def read (i : Fin 4) (x : Nat) : R i := AdjoinRoot.mk (modulus i) (form 7 x)

theorem degree (i : Fin 4) : (modulus i).natDegree=7 := by
  have size := memD.mp (bits_mem 7 (catalog i))
  have top : (modulus i).coeff 7≠0 := by
    change (val (bits 8 (catalog i))).coeff 7≠0
    rw [coeff_bits,if_pos (by decide : 7<8)]
    have h : ∀ i : Fin 4,(catalog i).testBit 7=true := by decide +kernel
    rw [h]; decide
  exact le_antisymm size (le_natDegree_of_ne_zero top)

theorem nonzero (i : Fin 4) : modulus i≠0 := by intro z; have := degree i; rw [z,natDegree_zero] at this; omega
theorem mon (i : Fin 4) : (modulus i).Monic := monic₂ (nonzero i)

@[simp] theorem read_zero (i : Fin 4) : read i 0=0 := by
  change AdjoinRoot.mk _ (val (bits 7 0))=0; rw [val_zero_bits,map_zero]
theorem read_one (i : Fin 4) : read i 1=1 := by
  have h : form 7 1=(1:P) := by
    rw [HomogeneousWords.pad (n:=1) (m:=7) (by decide) (by decide : 1<2^1)]
    exact (HomogeneousWords.split 0 1).trans (by simp [form,val_zero_bits])
  rw [read,h,map_one]

@[simp] theorem read_add (i : Fin 4) (x y : Nat) : read i (x^^^y)=read i x+read i y := by
  simp only [read,HomogeneousWords.sum,map_add]

theorem onto (i : Fin 4) (u : R i) : ∃ x : Fin 128,read i x=u := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective u
  have d := natDegree_modByMonic_lt p (mon i) (by intro h; have := degree i; rw [h,natDegree_one] at this; omega)
  rw [degree] at d
  obtain ⟨x,rep⟩ := represent (show p%ₘmodulus i∈D 6 from memD.mpr (by omega))
  exact ⟨x,(congrArg (AdjoinRoot.mk (modulus i)) rep).trans (QuadraticSeptic.mk_remainder _ _ (mon i))⟩

theorem read_inj (i : Fin 4) {x y : Nat} (hx : x<128) (hy : y<128) (eq : read i x=read i y) : x=y := by
  let q := modulus i
  have small (n : Nat) : (form 7 n)%ₘq=form 7 n := by
    apply (modByMonic_eq_self_iff (mon i)).mpr (degree_lt_degree _)
    have sz : (form 7 n).natDegree≤6 := memD.mp (bits_mem 6 n)
    change (form 7 n).natDegree<(modulus i).natDegree
    rw [degree]; omega
  have same := congrArg (AdjoinRoot.modByMonicHom (mon i)) eq
  change (AdjoinRoot.modByMonicHom (mon i)) (AdjoinRoot.mk _ (form 7 x))=
    (AdjoinRoot.modByMonicHom (mon i)) (AdjoinRoot.mk _ (form 7 y)) at same
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,small,small] at same
  exact HomogeneousWords.inj hx hy same

def advance (i : Fin 4) (y : Nat) := if 64≤y then 2*y^^^catalog i else 2*y
private theorem step_lt : ∀ (i : Fin 4) (y : Fin 128),advance i y<128 := by decide +kernel

private theorem shift (i : Fin 4) {y : Nat} (hy : y<128) :
    read i (advance i y)=AdjoinRoot.mk (modulus i) X*read i y := by
  have pad := HomogeneousWords.pad (n:=7) (m:=8) (x:=advance i y) (by decide) (step_lt i ⟨y,hy⟩)
  change AdjoinRoot.mk _ (form 7 (advance i y))=_
  rw [←pad,advance]
  by_cases hi : 64≤y
  · rw [if_pos hi,HomogeneousWords.sum,HomogeneousWords.double,map_add,map_mul]
    change _+AdjoinRoot.mk (modulus i) (modulus i)=_
    rw [show AdjoinRoot.mk (modulus i) (modulus i)=0 from AdjoinRoot.mk_eq_zero.mpr (dvd_refl _),add_zero]
    rfl
  · rw [if_neg hi,HomogeneousWords.double,map_mul]; rfl

def times (i : Fin 4) : Nat→Nat→Nat→Nat
  | 0,_,_ => 0
  | n+1,x,y => (if x.testBit 0 then y else 0) ^^^ times i n (x/2) (advance i y)

theorem times_lt (i : Fin 4) (n x y : Nat) (hy : y<128) : times i n x y<128 := by
  induction n generalizing x y with
  | zero => change 0<128; decide
  | succ n ih =>
    apply Nat.xor_lt_two_pow (n:=7)
    · split <;> omega
    · exact ih (x/2) _ (step_lt i ⟨y,hy⟩)

theorem eval (i : Fin 4) (n x y : Nat) (hy : y<128) :
    read i (times i n x y)=AdjoinRoot.mk (modulus i) (form n x)*read i y := by
  induction n generalizing x y with
  | zero =>
    change read i 0=AdjoinRoot.mk (modulus i) (form 0 x)*read i y
    simp [form,bits,val]
  | succ n ih =>
    rw [times,read_add,ih _ _ (step_lt i ⟨y,hy⟩),HomogeneousWords.split,shift i hy,map_add,map_mul,add_mul]
    cases h : x.testBit 0 <;> simp [h,mul_assoc,mul_left_comm]

def prod (i : Fin 4) (x y : Nat) := times i 7 x y
theorem product (i : Fin 4) (x y : Nat) (hy : y<128) : read i (prod i x y)=read i x*read i y := eval i 7 x y hy
theorem bounded (i : Fin 4) (x y : Nat) (hy : y<128) : prod i x y<128 := times_lt i 7 x y hy

#print axioms degree
#print axioms product
end
end SepticWords51

import PlaneWords49
import PackingQuarticPlaces

namespace HomogeneousWords
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 NineQuintics RelativeCuts
def form (n x : Nat) : P := val (bits n x)

theorem sum (n x y : Nat) : form n (x^^^y)=form n x+form n y := by
  ext j
  simp only [form,coeff_bits,coeff_add,Nat.testBit_xor]
  by_cases h : j<n
  · rw [if_pos h,if_pos h,if_pos h]
    cases x.testBit j <;> cases y.testBit j <;> decide
  · simp [h]

theorem pad {n m x : Nat} (le : n≤m) (small : x<2^n) : form m x=form n x := by
  ext j
  simp only [form,coeff_bits]
  by_cases lo : j<n
  · simp [lo,show j<m by omega]
  · simp [lo,Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n≤j)))]

theorem double (n x : Nat) : form (n+1) (2*x)=X*form n x := by
  ext j
  cases j with
  | zero => simp [form,coeff_bits,Nat.mul_comm,Nat.testBit_zero]
  | succ j =>
    rw [coeff_X_mul]
    simp only [form,coeff_bits,Nat.succ_lt_succ_iff]
    rw [show 2*x=x<<<1 by rw [Nat.shiftLeft_eq]; omega]
    simp

theorem split (n x : Nat) : form (n+1) x=(if x.testBit 0 then (1:P) else 0)+X*form n (x/2) := by
  ext j
  cases j with
  | zero => cases h : x.testBit 0 <;> simp [h,form,coeff_bits]
  | succ j =>
    cases h : x.testBit 0 <;> simp [h,form,coeff_bits,coeff_X_mul,Nat.testBit_div_two]
    rw [coeff_one,if_neg (by omega : j+1≠0)]

def carry : Nat→Nat→Nat→Nat
  | 0,_,_ => 0
  | n+1,x,y => (if x.testBit 0 then y else 0) ^^^ (2*carry n (x/2) y)

theorem product (n s x y : Nat) (small : y<2^s) :
    form (n+s) (carry n x y)=form n x*form s y := by
  induction n generalizing x with
  | zero => rw [carry,Nat.zero_add]; change val (bits s 0)=0*form s y; rw [val_zero_bits,zero_mul]
  | succ n ih =>
    rw [carry,sum,show n+1+s=n+s+1 by omega,double,ih _]
    rw [split n x]
    have keep := pad (m:=n+s+1) (by omega) small
    cases h : x.testBit 0 <;> simp [h,form,val_zero_bits] at keep ⊢ <;> rw [←mul_assoc] <;> simp_all [mul_assoc,add_mul]

theorem inj {n x y : Nat} (bx : x<2^n) (by' : y<2^n) (eq : form n x=form n y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases low : j<n
  · have same := congrArg (fun p : P => p.coeff j) eq
    rw [form,form,coeff_bits,coeff_bits,if_pos low,if_pos low] at same
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all
  · have up := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n≤j)
    rw [Nat.testBit_lt_two_pow (bx.trans_le up),Nat.testBit_lt_two_pow (by'.trans_le up)]

theorem carry_lt (n s x y : Nat) (small : y<2^s) : carry n x y<2^(n+s) := by
  induction n generalizing x with
  | zero => simp [carry]
  | succ n ih =>
    rw [carry]
    apply Nat.xor_lt_two_pow
    · split <;> first | exact small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)) | exact Nat.two_pow_pos _
    · have h := ih (x/2)
      rw [show n+1+s=n+s+1 by omega,Nat.pow_succ]; omega

/-- Multiplication of homogeneous words has output degree at most the sum
of the two input degrees, including inputs that vanish at infinity. -/
theorem mul_bound (d e p q : Nat) (pp : p<2^(d+1)) (qq : q<2^(e+1)) :
    carry (d+1) p q<2^(d+e+1) := by
  have h := carry_lt (d+1) (e+1) p q qq
  let u := carry (d+1) p q
  have eq := product (d+1) (e+1) p q qq
  have short : form (d+1) p*form (e+1) q∈D (d+e) := memD.mpr
    ((natDegree_mul_le (p:=form (d+1) p) (q:=form (e+1) q)).trans (Nat.add_le_add
      (memD.mp (bits_mem d p)) (memD.mp (bits_mem e q))))
  obtain ⟨v,hv⟩ := represent short
  have bv := v.isLt
  have le : d+e+1≤d+1+(e+1) := by omega
  have same := (pad (x:=v.val) le bv).trans (hv.trans eq.symm)
  have fixed := inj (bv.trans_le (Nat.pow_le_pow_right (by decide) le)) h same
  simpa only [←fixed] using bv

theorem mul_form (d e p q : Nat) (pp : p<2^(d+1)) (qq : q<2^(e+1)) :
    form (d+e+1) (carry (d+1) p q)=form (d+1) p*form (e+1) q := by
  rw [←pad (m:=d+1+(e+1)) (by omega) (mul_bound d e p q pp qq),product _ _ _ _ qq]

end
end HomogeneousWords

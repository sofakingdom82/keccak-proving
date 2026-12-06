import QuadraticScalar
import Mathlib.FieldTheory.Finite.Basic

namespace EvenDegreeScalar
noncomputable section
open Polynomial Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

theorem field_root (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    {s : ℕ} (dim : finrank F K=2*s) : ∃ t : K,t*t+t+1=0 := by
  classical
  letI : Fintype K := Fintype.ofEquiv _ (Module.finBasis F K).equivFun.toEquiv.symm
  have card : Fintype.card K=2^(2*s) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,dim] using
      Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv
  have div (j : ℕ) : 3∣4^j-1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨z,eq⟩ := ih
      use 4*z+1
      rw [pow_succ]
      have pos : 0<4^j := pow_pos (by decide) _
      omega
  have dvd : 3∣Fintype.card Kˣ := by
    rw [Fintype.card_units,card,pow_mul]
    exact div s
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 dvd
  let t := (u:K)
  have ne : t≠1 := by
    intro eq
    have one : u=1 := Units.ext eq
    simpa [one] using hu
  have cube : t^3=1 := by
    have z := pow_orderOf_eq_one u
    rw [hu] at z
    exact congrArg (fun v : Kˣ => (v:K)) z
  have eq : (t-1)*(t*t+t+1)=0 := by linear_combination cube
  exact ⟨t,(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)⟩

/-- A residue root lifts through every power of a monic irreducible in
characteristic two by raising its representative to a power of two. -/
theorem power_root {q : P} (iq : Irreducible q) {s : ℕ} (even : q.natDegree=2*s) (e : ℕ) :
    ∃ t : AdjoinRoot (q^e),t*t+t+1=0 := by
  letI : Fact (Irreducible q) := ⟨iq⟩
  let mq := Packing37.monic₂ iq.ne_zero
  letI : FiniteDimensional F (AdjoinRoot q) := mq.finite_adjoinRoot
  have deg : finrank F (AdjoinRoot q)=q.natDegree := finrank_quotient_span_eq_natDegree
  obtain ⟨z,hz⟩ := field_root (AdjoinRoot q) (deg.trans even)
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective z
  have dv : q∣p*p+p+1 := AdjoinRoot.mk_eq_zero.mp (by simpa only [map_add,map_mul,map_one,hp] using hz)
  have lift_eq (i : ℕ) : (p*p+p+1)^(2^i)=(p^(2^i))*(p^(2^i))+p^(2^i)+1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul, ih, pow_mul]
      have ch : (2:P)=0 := CharP.cast_eq_zero P 2
      linear_combination (p^(2^i))^3*ch + (p^(2^i))^2*ch + p^(2^i)*ch
  have lift : q^e∣(p*p+p+1)^(2^e) :=
    (pow_dvd_pow q (by have := Nat.lt_two_pow_self (n:=e); omega)).trans (pow_dvd_pow_of_dvd dv _)
  rw [lift_eq] at lift
  refine ⟨AdjoinRoot.mk (q^e) (p^(2^e)),?_⟩
  have hit := AdjoinRoot.mk_eq_zero.mpr lift
  simpa only [map_add,map_mul,map_one] using hit

/-- The same bound applies across arbitrarily many even-degree primary
components, including repeated irreducible factors. -/
theorem product_bound {k : ℕ} {ι : Type} [Fintype ι] (q : ι→P) (e s : ι→ℕ)
    (irr : ∀ i,Irreducible (q i)) (degree : ∀ i,(q i).natDegree=2*s i)
    (p : PackA k (∀ i,AdjoinRoot (q i^e i))) :
    2*k≤∑ i,(q i).natDegree*e i := by
  classical
  letI (i : ι) : FiniteDimensional F (AdjoinRoot (q i^e i)) :=
    ((Packing37.monic₂ (irr i).ne_zero).pow _).finite_adjoinRoot
  choose t root using (fun i => power_root (irr i) (degree i) (e i))
  have result := QuadraticScalar.bound t (funext root) p
  rw [finrank_pi_fintype] at result
  exact result.trans_eq (Finset.sum_congr rfl (fun i _ =>
    (show finrank F (AdjoinRoot (q i^e i))=(q i^e i).natDegree from finrank_quotient_span_eq_natDegree).trans (by rw [natDegree_pow,Nat.mul_comm])))

#print axioms product_bound
end
end EvenDegreeScalar

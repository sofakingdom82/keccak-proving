import CriticalDegree25

namespace CleanQuadraticBranches
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- Prime odd degree covers the new degree-23 mixed branch, even for a non-field even cofactor. -/
theorem mixed_prime {k : ℕ} {h c : P} (hn : h≠0) (even : CleanOddShapes.EvenFactors h)
    (ic : Irreducible c) (prime : c.natDegree.Prime) (big : 7≤c.natDegree)
    (pack : NonicResidual.Residue k (h*c)) : 2*k≤(h*c).natDegree := by
  let mh := monic₂ hn
  let mc := monic₂ ic.ne_zero
  letI : Fact (Irreducible c) := ⟨ic⟩
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot h) := mh.finite_adjoinRoot
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have cop : IsCoprime h c := ic.coprime_iff_not_dvd.mpr (fun dv => by have := even c dv ic; omega) |>.symm
  have split := FieldLocalCapacity.transport h c mh mc cop pack
  obtain ⟨t,root⟩ := EvenModulus.root h hn even
  have deg : finrank F (AdjoinRoot c)=c.natDegree := finrank_quotient_span_eq_natDegree
  have size : finrank F (AdjoinRoot h)=h.natDegree := finrank_quotient_span_eq_natDegree
  have bound := PrimeNormDescent.bound t root (deg.symm ▸ prime) (deg.symm ▸ big) split
  rwa [size,deg,←natDegree_mul hn ic.ne_zero] at bound

/-- A repeated quadratic factor can be removed. The remaining degree-21 block
still has no rational, cubic, or quintic place. -/
theorem square {z : Divisor} (clear : Clear z) (width : wt z=25) {q r : P}
    (degree : q.natDegree=2) (form : z.p=q^2*r) : ¬NonicResidual.Residue 13 z.p := by
  intro p
  have nz : q^2*r≠0 := form ▸ z.nz
  have rn := right_ne_zero_of_mul nz
  have qn : q≠0 := by rintro rfl; simp at degree
  let a : Divisor := ⟨r,0,rn⟩
  have divides : factor a z := ⟨⟨q^2,form.trans (mul_comm ..)⟩,Nat.zero_le _⟩
  have cl : Clear a := fun j f => clear j (factor_trans f divides)
  have d := (NonicFactors.clean clear).1
  rw [form,natDegree_mul (pow_ne_zero _ qn) rn,natDegree_pow,degree,width] at d
  have wt' : wt a=21 := by change r.natDegree+0=21; omega
  have smaller : NonicResidual.Residue 11 r := SquareResidueDescent.descend (monic₂ qn) (monic₂ rn)
    (by omega) (form ▸ p)
  exact CleanLocalCapacity.exclude a 11 cl (by omega) (by omega) smaller

#print axioms square
end
end CleanQuadraticBranches

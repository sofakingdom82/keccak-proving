import SquareFree51
import MixedOdd51

namespace ThreeLarge51
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- Every surviving critical divisor has three distinct odd irreducible factors.
All remaining degree is carried by a nonconstant cofactor. -/
theorem factors {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=31 ∨ wt z=33)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ v∣z.p ∧ 0<v.natDegree ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧
      7≤c.natDegree ∧ c.natDegree%2=1 ∧ a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have free := SquareFree51.excludes_square clear (by omega) critical pack
  rcases CleanQuadraticShape.separate_three z.nz clean (by omega) with
    ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨v,a,b,c,eq,vg,vn,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
  · exfalso
    have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    by_cases low : c.natDegree≤21
    · have cap := CleanLocalCapacity.mixed hn even ic odd big low pack
      rw [←eq] at cap; omega
    by_cases composite : c.natDegree=25 ∨ c.natDegree=27 ∨ c.natDegree=33
    · have cap := MixedOdd51.composite hn even ic composite pack; rw [←eq] at cap; omega
    have candidates : c.natDegree=23 ∨ c.natDegree=29 ∨ c.natDegree=31 := by omega
    have prime : c.natDegree.Prime := by rcases candidates with h|h|h <;> rw [h] <;> decide
    have cap := CleanQuadraticBranches.mixed_prime hn even ic prime big pack
    rw [←eq] at cap; omega
  · have ds := congrArg natDegree eq
    rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
      natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    have pos : 0<v.natDegree := by
      by_contra! zero
      rw [eq,eq_one_of_monic_natDegree_zero (monic₂ vn) (by omega),one_mul] at pack
      have cap := TripleOddLocal.result k (a.natDegree/2) (b.natDegree/2) (c.natDegree/2) a b c
        (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) (monic₂ ic.ne_zero) ia ib ic
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pack
      omega
    have ab : a≠b := by
      rintro rfl; apply free a (by omega)
      exact ⟨v*c,by rw [eq]; ring⟩
    have ac : a≠c := by
      rintro rfl; apply free a (by omega)
      exact ⟨v*b,by rw [eq]; ring⟩
    have bc' : b≠c := by
      rintro rfl; apply free b (by omega)
      exact ⟨v*a,by rw [eq]; ring⟩
    exact ⟨v,a,b,c,eq,vg,pos,ia,ib,ic,ba,oa,bb,ob,bc,oc,ab,ac,bc'⟩

#print axioms factors
end
end ThreeLarge51

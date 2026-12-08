import CleanPlaces51

namespace SquareFree51
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- In a clean critical residue of odd degree at most 33, no nonconstant
square divides the modulus. Cutting a square leaves a critical clean
residue of degree at most 29, already excluded by the earlier bounds. -/
theorem excludes_square {z : Divisor} {k : ℕ} (clear : Clear z) (small : wt z≤33)
    (critical : wt z+1=2*k) (packing : NonicResidual.Residue k z.p)
    (q : P) (positive : 0<q.natDegree) : ¬q^2∣z.p := by
  rintro ⟨r,form⟩
  have nz : q^2*r≠0 := form ▸ z.nz
  have rn := right_ne_zero_of_mul nz
  have qn : q≠0 := by rintro rfl; simp at positive
  let child : Divisor := ⟨r,0,rn⟩
  have divides : factor child z := ⟨⟨q^2,form.trans (mul_comm ..)⟩,Nat.zero_le _⟩
  have cl : Clear child := fun s f => clear s (factor_trans f divides)
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have rq := clean q (show q∣z.p from ⟨q*r,by rw [form,pow_two,mul_assoc]⟩)
  rw [form,natDegree_mul (pow_ne_zero _ qn) rn,natDegree_pow] at deg
  have size : wt child=r.natDegree := Nat.add_zero _
  have sub := SquareResidueDescent.descend (monic₂ qn) (monic₂ rn) (le_refl (k-q.natDegree)) (form ▸ packing)
  have sub' : NonicResidual.Residue (k-q.natDegree) child.p := sub
  by_cases d29 : wt child=29
  · have count : k-q.natDegree=15 := by omega
    exact CleanPlaces51.degree29 cl d29 (count ▸ sub')
  by_cases d27 : wt child=27
  · have count : k-q.natDegree=14 := by omega
    exact CleanPlaces50.degree27 cl d27 (count ▸ sub')
  by_cases last : wt child=25
  · have count : k-q.natDegree=13 := by omega
    exact FullDegree25.exclude cl last (count ▸ sub')
  by_cases prev : wt child=23
  · have count : k-q.natDegree=12 := by omega
    exact CriticalDegree23.exclude child cl prev (count ▸ sub')
  exact CleanLocalCapacity.exclude child _ cl (by omega) (by omega) sub'

#print axioms excludes_square
end
end SquareFree51

import SquareFree50

namespace ThreeLarge50
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem short_factor {z : Divisor} (clean : NoOdd z.p)
    (free : ∀ s : P,0<s.natDegree → ¬s^2∣z.p)
    {v : P} (vd : v∣z.p) (pos : 0<v.natDegree) (size : v.natDegree≤4 ∨ (v.natDegree≤7 ∧ ∀ q : P,q∣v → q.natDegree≠2)) : Irreducible v := by
  by_contra red
  have vn : v≠0 := by rintro rfl; simp at pos
  obtain ⟨u,t,eq,up,tp⟩ := NonicFactors.split vn pos red
  have nz : u*t≠0 := eq ▸ vn
  have deg := congrArg natDegree eq
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at deg
  have uz := (show u∣v from ⟨t,eq⟩).trans vd
  have tz := (show t∣v from ⟨u,eq.trans (mul_comm ..)⟩).trans vd
  have cu := clean u uz
  have ct := clean t tz
  have small : v.natDegree≤4 := by
    rcases size with h|⟨h,no⟩
    · exact h
    · have := no u ⟨t,eq⟩; have := no t ⟨u,eq.trans (mul_comm ..)⟩; omega
  have du : u.natDegree=2 := by omega
  have dt : t.natDegree=2 := by omega
  have iu := NonicFactors.irr (left_ne_zero_of_mul nz) (Or.inl du) (fun x dx => clean x (dx.trans uz))
  have it := NonicFactors.irr (right_ne_zero_of_mul nz) (Or.inl dt) (fun x dx => clean x (dx.trans tz))
  have same := (UndecicCapacity.quadratic_eq iu du).trans (UndecicCapacity.quadratic_eq it dt).symm
  apply free u up
  exact (show u^2=v by rw [eq,←same,pow_two]) ▸ vd

/-- Every surviving critical divisor has three distinct odd irreducible factors.
All remaining degree is carried by a nonconstant cofactor. -/
theorem factors {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=29 ∨ wt z=31)
    (no2 : wt z=31 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ v∣z.p ∧ 0<v.natDegree ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧
      7≤c.natDegree ∧ c.natDegree%2=1 ∧ a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have free := SquareFree50.excludes_square clear (by omega) critical pack
  rcases CleanQuadraticShape.separate_three z.nz clean (by omega) with
    ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨v,a,b,c,eq,vg,vn,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
  · exfalso
    have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    by_cases low : c.natDegree≤21
    · have cap := CleanLocalCapacity.mixed hn even ic odd big low pack
      rw [←eq] at cap; omega
    by_cases prime : c.natDegree=23
    · have cap := CleanQuadraticBranches.mixed_prime hn even ic (prime.symm ▸ (by decide : Nat.Prime 23)) big pack
      rw [←eq] at cap; omega
    by_cases unit : h.natDegree=0
    · rw [eq_one_of_monic_natDegree_zero (monic₂ hn) unit,one_mul] at pack
      have cap := Width53.field (by omega : 4≤k) ic pack; omega
    have dh : h∣z.p := ⟨c,eq⟩
    have sz : h.natDegree≤4 ∨ (h.natDegree≤7 ∧ ∀ q : P,q∣h → q.natDegree≠2) := by
      rcases width with w|w
      · left; omega
      · exact Or.inr ⟨by omega,fun q hd => no2 w q (hd.trans dh)⟩
    have ih := short_factor clean free dh (by omega) sz
    have cap := FourFactorResidue.pair_residue (a:=h.natDegree/2) (b:=c.natDegree/2) ih ic (by omega) (by omega) (by omega) pack
    omega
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
end ThreeLarge50

import CleanQuadraticBranches

namespace CleanQuadraticShape
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem separate_three {g : P} (nz : g≠0) (clean : NoOdd g) (odd : g.natDegree%2=1) :
    (∃ h c : P,g=h*c ∧ h≠0 ∧ CleanOddShapes.EvenFactors h ∧ Irreducible c ∧ 7≤c.natDegree ∧ c.natDegree%2=1) ∨
    (∃ v a b c : P,g=v*(a*b*c) ∧ v∣g ∧ v≠0 ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧ 7≤c.natDegree ∧ c.natDegree%2=1) := by
  classical
  obtain ⟨c,cd,ic,oc⟩ := OddResidualFactor.odd_prime _ g rfl odd
  have nc := clean c cd
  obtain ⟨h,eq⟩ := cd
  have hn := right_ne_zero_of_mul (eq ▸ nz : c*h≠0)
  have ds := congrArg natDegree eq
  rw [natDegree_mul ic.ne_zero hn] at ds
  by_cases even : CleanOddShapes.EvenFactors h
  · exact Or.inl ⟨h,c,eq.trans (mul_comm ..),hn,even,ic,by omega,oc⟩
  unfold CleanOddShapes.EvenFactors at even
  push_neg at even
  obtain ⟨b,bd,ib,ob⟩ := even
  have hd : h∣g := ⟨c,eq.trans (mul_comm ..)⟩
  have nb := clean b (bd.trans hd)
  obtain ⟨t,et⟩ := bd
  have tn := right_ne_zero_of_mul (et ▸ hn : b*t≠0)
  have ts := congrArg natDegree et
  rw [natDegree_mul ib.ne_zero tn] at ts
  obtain ⟨a,ad,ia,oa⟩ := OddResidualFactor.odd_prime _ t rfl (by omega)
  have td : t∣h := ⟨b,et.trans (mul_comm ..)⟩
  have na := clean a (ad.trans (td.trans hd))
  obtain ⟨v,ev⟩ := ad
  have vn := right_ne_zero_of_mul (ev ▸ tn : a*v≠0)
  have dv := congrArg natDegree ev
  rw [natDegree_mul ia.ne_zero vn] at dv
  have vg : v∣g := (show v∣t from ⟨a,ev.trans (mul_comm ..)⟩).trans (td.trans hd)

  exact Or.inr ⟨v,a,b,c,by rw [eq,et,ev]; ring,vg,vn,ia,ib,ic,by omega,oa,by omega,by omega,by omega,oc⟩

/-- In the quadratic-bearing critical degree-25 case a simple quadratic must remain,
with three odd irreducibles of total degree 23. -/
theorem split25 {z : Divisor} (clear : Clear z) (width : wt z=25) {q : P}
    (dq : q.natDegree=2) (qz : q∣z.p) (pack : NonicResidual.Residue 13 z.p) :
    ∃ a b c : P,z.p=q*(a*b*c) ∧ Irreducible q ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ 7≤b.natDegree ∧ 7≤c.natDegree ∧
      a.natDegree%2=1 ∧ b.natDegree%2=1 ∧ c.natDegree%2=1 ∧ a.natDegree+b.natDegree+c.natDegree=23 := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have qn : q≠0 := by rintro rfl; simp at dq
  have iq := NonicFactors.irr qn (Or.inl dq) (fun s dv => clean s (dv.trans qz))
  rcases separate_three z.nz clean (by omega) with ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨v,a,b,c,eq,vg,vn,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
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
    rw [eq_one_of_monic_natDegree_zero (monic₂ hn) (by omega),one_mul] at pack
    have cap := Width53.field (by decide : 4≤13) ic pack
    omega
  · have ds := congrArg natDegree eq
    rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
      natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    have misses (s : P) (is' : Irreducible s) (bs : 7≤s.natDegree) : ¬q∣s := by
      intro div
      have same := Polynomial.eq_of_monic_of_associated (monic₂ qn) (monic₂ is'.ne_zero) (iq.associated_of_dvd is' div)
      rw [←same] at bs; omega
    have qv : q∣v := by
      rw [eq] at qz
      rcases iq.prime.dvd_mul.mp qz with good|outside
      · exact good
      rcases iq.prime.dvd_mul.mp outside with pair|last
      · exact ((iq.prime.dvd_mul.mp pair).elim (misses a ia ba) (misses b ib bb)).elim
      · exact (misses c ic bc last).elim
    obtain ⟨t,et⟩ := qv
    have tn := right_ne_zero_of_mul (et ▸ vn : q*t≠0)
    have vt := congrArg natDegree et
    rw [natDegree_mul qn tn,dq] at vt
    by_cases unit : t.natDegree=0
    · rw [eq_one_of_monic_natDegree_zero (monic₂ tn) unit,mul_one] at et
      exact ⟨a,b,c,et ▸ eq,iq,ia,ib,ic,ba,bb,bc,oa,ob,oc,by omega⟩
    have two : t.natDegree=2 := by omega
    have tz : t∣z.p := (show t∣v from ⟨q,et.trans (mul_comm ..)⟩).trans vg
    have it := NonicFactors.irr tn (Or.inl two) (fun s dv => clean s (dv.trans tz))
    have same := (UndecicCapacity.quadratic_eq iq dq).trans (UndecicCapacity.quadratic_eq it two).symm
    have squared : z.p=q^2*(a*b*c) := by rw [eq,et,←same,pow_two]
    exact (CleanQuadraticBranches.square clear width dq squared pack).elim

#print axioms split25
end
end CleanQuadraticShape

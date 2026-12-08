import CleanQuadraticShape

namespace Degree27Shape
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem required {z : Divisor} (width : wt z=27) (clear : Clear z) (no2 : ∀ q : P,q∣z.p → q.natDegree≠2)
    (pack : NonicResidual.Residue 14 z.p) :
    ∃ v a b c : P, z.p=v*(a*b*c) ∧ Irreducible v ∧ (v.natDegree=4 ∨ v.natDegree=6) ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧
      7≤c.natDegree ∧ c.natDegree%2=1 ∧ v.natDegree+a.natDegree+b.natDegree+c.natDegree=27 := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  rcases CleanQuadraticShape.separate_three z.nz clean (by omega) with
    ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨v,a,b,c,eq,vg,vn,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
  · have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    by_cases low : c.natDegree≤21
    · have bound := CleanLocalCapacity.mixed hn even ic odd big low pack
      rw [←eq] at bound; omega
    by_cases prime : c.natDegree=23
    · have bound := CleanQuadraticBranches.mixed_prime hn even ic (prime.symm ▸ (by decide : Nat.Prime 23)) big pack
      rw [←eq] at bound; omega
    have no := no2 h (show h∣z.p from ⟨c,eq⟩)
    rw [eq_one_of_monic_natDegree_zero (monic₂ hn) (by omega),one_mul] at pack
    have stop := Width53.field (by decide : 4≤14) ic pack
    omega
  · have ds := congrArg natDegree eq
    rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
      natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    have positive : 0<v.natDegree := by
      by_contra! zero
      have rewrite : z.p=a*b*c := by rw [eq,eq_one_of_monic_natDegree_zero (monic₂ vn) (by omega),one_mul]
      rw [rewrite] at pack
      have bound := TripleOddLocal.result 14 (a.natDegree/2) (b.natDegree/2) (c.natDegree/2) a b c
        (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) (monic₂ ic.ne_zero) ia ib ic
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pack
      omega
    have nd := no2 v vg
    have dv : v.natDegree=4 ∨ v.natDegree=6 := by omega
    have iv : Irreducible v := by
      by_contra red
      obtain ⟨u,t,e,up,tp⟩ := NonicFactors.split vn positive red
      have st : u*t≠0 := e ▸ vn
      have d := congrArg natDegree e
      rw [natDegree_mul (left_ne_zero_of_mul st) (right_ne_zero_of_mul st)] at d
      have uz := (show u∣v from ⟨t,e⟩).trans vg
      have tz := (show t∣v from ⟨u,e.trans (mul_comm ..)⟩).trans vg
      have cu := clean u uz
      have ct := clean t tz
      have nu := no2 u uz
      have nt := no2 t tz
      omega
    exact ⟨v,a,b,c,eq,iv,dv,ia,ib,ic,ba,oa,bb,ob,bc,oc,by omega⟩

#print axioms required
end
end Degree27Shape

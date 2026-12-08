import FourFactorResidue
import CleanSquareCut

namespace FivePlaceShape
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

def Shape (f : P) (n : ℕ) := ∃ u t a b c : P,
  f=(u*t)*(a*b*c) ∧ Irreducible u ∧ Irreducible t ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
  u.natDegree=n ∧ t.natDegree=4 ∧ a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧
  u≠t ∧ a≠b ∧ a≠c ∧ b≠c

private theorem small_irreducible {z : Divisor} (clean : NoOdd z.p)
    (free : ∀ s : P,0<s.natDegree → ¬s^2∣z.p)
    {v : P} (vd : v∣z.p) (pos : 0<v.natDegree) (size : v.natDegree≤4) : Irreducible v := by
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
  have du : u.natDegree=2 := by omega
  have dt : t.natDegree=2 := by omega
  have iu := NonicFactors.irr (left_ne_zero_of_mul nz) (Or.inl du) (fun x dx => clean x (dx.trans uz))
  have it := NonicFactors.irr (right_ne_zero_of_mul nz) (Or.inl dt) (fun x dx => clean x (dx.trans tz))
  have same := (UndecicCapacity.quadratic_eq iu du).trans (UndecicCapacity.quadratic_eq it dt).symm
  apply free u up
  exact (show u^2=v by rw [eq,←same,pow_two]) ▸ vd

private theorem cofactor {z : Divisor} (width : wt z=27 ∨ wt z=29) (clean : NoOdd z.p)
    (no2 : wt z=29 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (free : ∀ s : P,0<s.natDegree → ¬s^2∣z.p)
    {v : P} (vd : v∣z.p) (pos : 0<v.natDegree) (size : v.natDegree+21≤wt z) :
    Irreducible v ∨ ∃ u t : P,v=u*t ∧ Irreducible u ∧ Irreducible t ∧
      u.natDegree+25=wt z ∧ t.natDegree=4 ∧ u≠t := by
  by_cases ir : Irreducible v
  · exact Or.inl ir
  right
  have vn : v≠0 := by rintro rfl; simp at pos
  obtain ⟨u,t,eq,up,tp⟩ := NonicFactors.split vn pos ir
  have nz : u*t≠0 := eq ▸ vn
  have deg := congrArg natDegree eq
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at deg
  have uz := (show u∣v from ⟨t,eq⟩).trans vd
  have tz := (show t∣v from ⟨u,eq.trans (mul_comm ..)⟩).trans vd
  have cu := clean u uz
  have ct := clean t tz
  have fn (h : wt z=29) := no2 h u uz
  have sn (h : wt z=29) := no2 h t tz
  have small : u.natDegree≤4 ∧ t.natDegree≤4 := by
    rcases width with h|h
    · omega
    · have := fn h; have := sn h; omega
  have iu := small_irreducible clean free uz up small.1
  have it := small_irreducible clean free tz tp small.2
  have ne : u≠t := by
    rintro rfl
    exact free u up ((show u^2=v by rw [eq,pow_two]) ▸ vd)
  have diff : ¬(u.natDegree=2 ∧ t.natDegree=2) := fun h => ne
    ((UndecicCapacity.quadratic_eq iu h.1).trans (UndecicCapacity.quadratic_eq it h.2).symm)
  have dims : (u.natDegree+25=wt z ∧ t.natDegree=4) ∨ (t.natDegree+25=wt z ∧ u.natDegree=4) := by
    rcases width with h|h
    · omega
    · have := fn h; have := sn h; omega
  rcases dims with ⟨du,dt⟩|⟨dt,du⟩
  · exact ⟨u,t,eq,iu,it,du,dt,ne⟩
  · exact ⟨t,u,eq.trans (mul_comm ..),it,iu,dt,du,ne.symm⟩

/-- The two clean critical residues appearing at the 49-channel frontier
reduce to five distinct places. Degree 27 needs no condition on quadratics;
degree 29 here is the quadratic-free branch. -/
theorem required {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=27 ∨ wt z=29)
    (no2 : wt z=29 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) : Shape z.p (wt z-25) := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have free := CleanSquareCut.excludes_square clear (by omega) critical pack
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
    have ih := small_irreducible clean free (show h∣z.p from ⟨c,eq⟩) (by omega) (by omega)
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
    rcases cofactor width clean no2 free vg pos (by omega) with iv|⟨u,t,form,iu,it,du,dt,ne⟩
    · exfalso
      have cap := FourFactorResidue.bound (a:=v.natDegree/2) (b:=a.natDegree/2) (c:=b.natDegree/2) (d:=c.natDegree/2)
        iv ia ib ic (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (eq ▸ pack)
      omega
    have vv := congrArg natDegree form
    rw [natDegree_mul iu.ne_zero it.ne_zero] at vv
    have ab : a≠b := by
      rintro rfl; apply free a (by omega)
      exact ⟨v*c,by rw [eq]; ring⟩
    have ac : a≠c := by
      rintro rfl; apply free a (by omega)
      exact ⟨v*b,by rw [eq]; ring⟩
    have bc' : b≠c := by
      rintro rfl; apply free b (by omega)
      exact ⟨v*a,by rw [eq]; ring⟩
    exact ⟨u,t,a,b,c,form ▸ eq,iu,it,ia,ib,ic,by omega,dt,by omega,by omega,by omega,ne,ab,ac,bc'⟩

#print axioms required
end
end FivePlaceShape

import QuarticThreeSeptics
import ExceptionalSepticCofactor

namespace CriticalDegree25
noncomputable section
open Module Polynomial OddAlgebraRelations LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

private def four (q : Fin 4→P) : ((i : Fin 4)→AdjoinRoot (q i)) ≃+*
    AdjoinRoot (q 0) × ((AdjoinRoot (q 1)×AdjoinRoot (q 2))×AdjoinRoot (q 3)) where
  toFun x := (x 0,((x 1,x 2),x 3))
  invFun y := Fin.cons y.1 (Fin.cons y.2.1.1 (Fin.cons y.2.1.2 (Fin.cons y.2.2 (fun i => i.elim0))))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem separate {s t : P} (is' : Irreducible s) (it : Irreducible t) (ne : s≠t) : IsCoprime s t :=
  it.coprime_iff_not_dvd.mpr (fun h => ne (Polynomial.eq_of_monic_of_associated
    (monic₂ is'.ne_zero) (monic₂ it.ne_zero) (it.associated_of_dvd is' h).symm)) |>.symm

/-- A clean degree-25 block without a quadratic divisor supports at most twelve independent products. -/
theorem exclude (z : Divisor) (clear : Clear z) (width : wt z=25)
    (no2 : ∀ q : P,q∣z.p → q.natDegree≠2) :
    ¬NonicResidual.Residue 13 z.p := by
  intro pack
  obtain ⟨v,a,b,c,eq,iv,dv,ia,da,ib,db,ic,dc,ab,ac,bc⟩ :=
    ExceptionalSepticCofactor.distinct_shape z 13 clear (Or.inr width) (fun _ => no2) (by omega) pack
  have degree : v.natDegree=4 := by omega
  let q : Fin 4→P := ![v,a,b,c]
  have ir (i : Fin 4) : Irreducible (q i) := by fin_cases i <;> first | exact iv | exact ia | exact ib | exact ic
  have mo (i : Fin 4) := monic₂ (ir i).ne_zero
  letI (i : Fin 4) : Fact (Irreducible (q i)) := ⟨ir i⟩
  letI (i : Fin 4) : FiniteDimensional Apolar.F (AdjoinRoot (q i)) := (mo i).finite_adjoinRoot
  have deg (i : Fin 3) : (q i.succ).natDegree=7 := by fin_cases i <;> first | exact da | exact db | exact dc
  have small (i : Fin 3) : ¬PackA 4 (AdjoinRoot (q i.succ)) := by
    intro p
    have h := FieldLocalCapacity.residue_field (q i.succ) (mo i.succ) (by decide : 4≤4) p
    rw [deg] at h; omega
  have root := EvenModulus.root v iv.ne_zero (by
    intro s div is'
    have same := Polynomial.eq_of_monic_of_associated (monic₂ is'.ne_zero) (monic₂ iv.ne_zero) (is'.associated_of_dvd iv div)
    rw [same,degree])
  apply QuarticThreeSeptics.exclude (K:=fun i => AdjoinRoot (q i))
    (finrank_quotient_span_eq_natDegree.trans degree) (fun i => finrank_quotient_span_eq_natDegree.trans (deg i))
    small root
  have different (t : P) (dt : t.natDegree=7) : v≠t := fun e => by have := congrArg natDegree e; omega
  have va := separate iv ia (different _ da)
  have vb := separate iv ib (different _ db)
  have vc := separate iv ic (different _ dc)
  rw [eq] at pack
  have arr := FieldLocalCapacity.transport v (a*b*c) (monic₂ iv.ne_zero)
    (((monic₂ ia.ne_zero).mul (monic₂ ib.ne_zero)).mul (monic₂ ic.ne_zero)) ((va.mul_right vb).mul_right vc) pack
  let u := (QuadraticSeptic.crt (a*b) c ((separate ia ic ac).mul_left (separate ib ic bc))).trans
    ((QuadraticSeptic.crt a b (separate ia ib ab)).prodCongr (RingEquiv.refl (AdjoinRoot c)))
  exact ExceptionalResidues.via_equiv (four q).symm (ExceptionalResidues.via_equiv ((RingEquiv.refl (AdjoinRoot v)).prodCongr u) arr)

#print axioms exclude
end
end CriticalDegree25

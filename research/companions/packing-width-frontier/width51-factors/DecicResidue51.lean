import DecicFourFields
import FourFactorResidue

namespace DecicResidue51
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37

private def four (q : Fin 4→P) : ((i : Fin 4)→AdjoinRoot (q i)) ≃+*
    AdjoinRoot (q 0) × ((AdjoinRoot (q 1)×AdjoinRoot (q 2))×AdjoinRoot (q 3)) where
  toFun x := (x 0,((x 1,x 2),x 3))
  invFun y := Fin.cons y.1 (Fin.cons y.2.1.1 (Fin.cons y.2.1.2 (Fin.cons y.2.2 (fun i => i.elim0))))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- A decic field and three odd fields of degree at least seven cannot
support a critical number of local readers. -/
theorem excludes {v x y z : P} {k : ℕ}
    (iv : Irreducible v) (ix : Irreducible x) (iy : Irreducible y) (iz : Irreducible z)
    (dv : v.natDegree=10) (dx : 7≤x.natDegree ∧ x.natDegree%2=1)
    (dy : 7≤y.natDegree ∧ y.natDegree%2=1) (dz : 7≤z.natDegree ∧ z.natDegree%2=1)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (critical : 2*k=11+x.natDegree+y.natDegree+z.natDegree) :
    ¬NonicResidual.Residue k (v*(x*y*z)) := by
  intro p
  let q : Fin 4→P := ![v,x,y,z]
  let g : Fin 3→ℕ := ![x.natDegree/2,y.natDegree/2,z.natDegree/2]
  have ir (i : Fin 4) : Irreducible (q i) := by fin_cases i <;> first | exact iv | exact ix | exact iy | exact iz
  let (i : Fin 4) : Fact (Irreducible (q i)) := ⟨ir i⟩
  let (i : Fin 4) : FiniteDimensional F (AdjoinRoot (q i)) := (monic₂ (ir i).ne_zero).finite_adjoinRoot
  have odd (i : Fin 3) : (q i.succ).natDegree=2*g i+1 := by
    fin_cases i
    · change x.natDegree=2*(x.natDegree/2)+1; omega
    · change y.natDegree=2*(y.natDegree/2)+1; omega
    · change z.natDegree=2*(z.natDegree/2)+1; omega
  have big (i : Fin 3) : 3≤g i := by
    fin_cases i
    · change 3≤x.natDegree/2; omega
    · change 3≤y.natDegree/2; omega
    · change 3≤z.natDegree/2; omega
  have rank (i : Fin 4) : finrank F (AdjoinRoot (q i))=(q i).natDegree := finrank_quotient_span_eq_natDegree
  have degree (i : Fin 3) := (rank i.succ).trans (odd i)
  have de : finrank F (AdjoinRoot (q 0))=10 := (rank 0).trans dv
  have neq (t : P) (h : t.natDegree%2=1) : v≠t := fun eq => by have e := congrArg natDegree eq; omega
  have vx := FourFactorResidue.cop iv ix (neq x (by omega))
  have vy := FourFactorResidue.cop iv iy (neq y (by omega))
  have vz := FourFactorResidue.cop iv iz (neq z (by omega))
  have arr := FieldLocalCapacity.transport _ _ (monic₂ iv.ne_zero)
    (((monic₂ ix.ne_zero).mul (monic₂ iy.ne_zero)).mul (monic₂ iz.ne_zero)) ((vx.mul_right vy).mul_right vz) p
  let u := (QuadraticSeptic.crt (x*y) z ((FourFactorResidue.cop ix iz xz).mul_left (FourFactorResidue.cop iy iz yz))).trans
    ((QuadraticSeptic.crt x y (FourFactorResidue.cop ix iy xy)).prodCongr (RingEquiv.refl (AdjoinRoot z)))
  have product := ExceptionalResidues.via_equiv (four q).symm (ExceptionalResidues.via_equiv ((RingEquiv.refl (AdjoinRoot v)).prodCongr u) arr)
  have lim := DecicFourFields.bound (K:=fun i => AdjoinRoot (q i)) g big de degree product
  rw [Fin.sum_univ_three] at lim
  change k≤x.natDegree/2+y.natDegree/2+z.natDegree/2+6 at lim
  omega

#print axioms excludes
end
end DecicResidue51

import OcticFourFields
import CleanDegree27
import QuadraticOddTriple

namespace FourFactorResidue
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37

theorem cop {a b : P} (ia : Irreducible a) (ib : Irreducible b) (ne : a≠b) : IsCoprime a b :=
  ib.coprime_iff_not_dvd.mpr (fun h => ne (Polynomial.eq_of_monic_of_associated
    (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) (ib.associated_of_dvd ia h).symm)) |>.symm

/-- Single-field bounds in a mixed pair, as used by playfaculty in FourResidues. -/
theorem pair {v t : P} {a b : ℕ} [iv : Fact (Irreducible v)] [it : Fact (Irreducible t)]
    (dv : v.natDegree=2*a) (dt : t.natDegree=2*b+1) (large : 3≤b) :
    ¬PackA (b+a+1) (AdjoinRoot v × AdjoinRoot t) := by
  let : FiniteDimensional F (AdjoinRoot v) := (monic₂ iv.out.ne_zero).finite_adjoinRoot
  let : FiniteDimensional F (AdjoinRoot t) := (monic₂ it.out.ne_zero).finite_adjoinRoot
  have de : finrank F (AdjoinRoot v)=2*a := finrank_quotient_span_eq_natDegree.trans dv
  have do' : finrank F (AdjoinRoot t)=2*b+1 := finrank_quotient_span_eq_natDegree.trans dt
  apply SplitAtEquality.separate (a:=a) (b:=b) (⊥ : Submodule F (AdjoinRoot v)) _ _ (by omega) (by omega)
  · intro p; have h := FieldLocalCapacity.elementary p; change 2*(a+1)≤finrank F (AdjoinRoot v)+1 at h; omega
  · intro p; have h := FieldLocalCapacity.residue_field _ (monic₂ it.out.ne_zero) (by omega : 4≤b+1) p; omega
  · rw [finrank_prod,de,do']; omega
  · intro x hx y _; rw [(Submodule.mem_bot F).mp hx,zero_mul]
  · intro x hx; exact isUnit_iff_ne_zero.mpr (fun h => hx ((Submodule.mem_bot F).mpr h))

theorem pair_residue {v t : P} {a b k : ℕ} (iv : Irreducible v) (it : Irreducible t)
    (dv : v.natDegree=2*a) (dt : t.natDegree=2*b+1) (large : 3≤b)
    (p : NonicResidual.Residue k (v*t)) : k≤b+a := by
  let : Fact (Irreducible v) := ⟨iv⟩
  let : Fact (Irreducible t) := ⟨it⟩
  have sep := cop iv it (fun eq => by have h := congrArg natDegree eq; omega)
  obtain ⟨E,D,law⟩ := FieldLocalCapacity.transport _ _ (monic₂ iv.ne_zero) (monic₂ it.ne_zero) sep p
  by_contra! many
  apply pair dv dt large
  exact from_subspace (⊤ : Submodule F (OddAlgebraRelations.V k)) (E.comp (⊤ : Submodule F (OddAlgebraRelations.V k)).subtype)
    D (fun x y => law x.val y.val) (by rw [finrank_top,finrank_fin_fun]; omega)

private def four (q : Fin 4→P) : ((i : Fin 4)→AdjoinRoot (q i)) ≃+*
    AdjoinRoot (q 0) × ((AdjoinRoot (q 1)×AdjoinRoot (q 2))×AdjoinRoot (q 3)) where
  toFun x := (x 0,((x 1,x 2),x 3))
  invFun y := Fin.cons y.1 (Fin.cons y.2.1.1 (Fin.cons y.2.1.2 (Fin.cons y.2.2 (fun i => i.elim0))))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem repeated {v w t : P} {a b c k : ℕ} (iv : Irreducible v) (iw : Irreducible w) (it : Irreducible t)
    (dv : v.natDegree=2*a) (dw : w.natDegree=2*b+1) (dt : t.natDegree=2*c+1) (large : 3≤c)
    (p : NonicResidual.Residue k (w^2*(v*t))) : k≤a+2*b+c+1 := by
  have child := SquareResidueDescent.descend (monic₂ iw.ne_zero) ((monic₂ iv.ne_zero).mul (monic₂ it.ne_zero))
    (le_refl (k-w.natDegree)) p
  have cut := pair_residue iv it dv dt large child
  omega

/-- The four-factor bound in the original polynomial residue model allows repeated
odd factors. For even degrees two, four and six this recovers playfaculty's
FourResidues.bound. Degree eight uses the octic group-separation theorem. -/
theorem bound {v x y z : P} {a b c d k : ℕ}
    (iv : Irreducible v) (ix : Irreducible x) (iy : Irreducible y) (iz : Irreducible z)
    (dv : v.natDegree=2*a) (dx : x.natDegree=2*b+1) (dy : y.natDegree=2*c+1) (dz : z.natDegree=2*d+1)
    (pos : 1≤a) (upper : a≤4) (xb : 3≤b) (yb : 3≤c) (zb : 3≤d)
    (p : NonicResidual.Residue k (v*(x*y*z))) : k≤a+b+c+d+1 := by
  by_cases xy : x=y
  · subst y
    have bd := repeated iv ix iz dv dx dz zb (show NonicResidual.Residue k (x^2*(v*z)) by rwa [show x^2*(v*z)=v*(x*x*z) by ring])
    omega
  by_cases xz : x=z
  · subst z
    have bd := repeated iv ix iy dv dx dy yb (show NonicResidual.Residue k (x^2*(v*y)) by rwa [show x^2*(v*y)=v*(x*y*x) by ring])
    omega
  by_cases yz : y=z
  · subst z
    have bd := repeated iv iy ix dv dy dx xb (show NonicResidual.Residue k (y^2*(v*x)) by rwa [show y^2*(v*x)=v*(x*y*y) by ring])
    omega
  let q : Fin 4→P := ![v,x,y,z]
  let g : Fin 3→ℕ := ![b,c,d]
  have ir (i : Fin 4) : Irreducible (q i) := by fin_cases i <;> first | exact iv | exact ix | exact iy | exact iz
  let (i : Fin 4) : Fact (Irreducible (q i)) := ⟨ir i⟩
  let (i : Fin 4) : FiniteDimensional F (AdjoinRoot (q i)) := (monic₂ (ir i).ne_zero).finite_adjoinRoot
  have odd (i : Fin 3) : (q i.succ).natDegree=2*g i+1 := by fin_cases i <;> first | exact dx | exact dy | exact dz
  have big (i : Fin 3) : 3≤g i := by fin_cases i <;> first | exact xb | exact yb | exact zb
  have rank (i : Fin 4) : finrank F (AdjoinRoot (q i))=(q i).natDegree := finrank_quotient_span_eq_natDegree
  have degree (i : Fin 3) := (rank i.succ).trans (odd i)
  have de : finrank F (AdjoinRoot (q 0))=2*a := (rank 0).trans dv
  have neq (t : P) (h : t.natDegree%2=1) : v≠t := fun eq => by have e := congrArg natDegree eq; omega
  have vx := cop iv ix (neq x (by omega))
  have vy := cop iv iy (neq y (by omega))
  have vz := cop iv iz (neq z (by omega))
  have arr := FieldLocalCapacity.transport _ _ (monic₂ iv.ne_zero)
    (((monic₂ ix.ne_zero).mul (monic₂ iy.ne_zero)).mul (monic₂ iz.ne_zero)) ((vx.mul_right vy).mul_right vz) p
  let u := (QuadraticSeptic.crt (x*y) z ((cop ix iz xz).mul_left (cop iy iz yz))).trans
    ((QuadraticSeptic.crt x y (cop ix iy xy)).prodCongr (RingEquiv.refl (AdjoinRoot z)))
  have product := ExceptionalResidues.via_equiv (four q).symm (ExceptionalResidues.via_equiv ((RingEquiv.refl (AdjoinRoot v)).prodCongr u) arr)
  have total : (∑ i,g i)=b+c+d := by simp [Fin.sum_univ_three,g,add_assoc]
  by_cases octic : a=4
  · have cap := OcticFourFields.bound (K:=fun i => AdjoinRoot (q i)) g big (de.trans (by omega)) degree product
    omega
  by_contra! many
  let n := a+b+c+d+2
  obtain ⟨E,D,law⟩ := product
  have critical : PackA n ((i : Fin 4)→AdjoinRoot (q i)) := from_subspace
    (⊤ : Submodule F (OddAlgebraRelations.V k)) (E.comp (⊤ : Submodule F (OddAlgebraRelations.V k)).subtype) D (fun x y => law x.val y.val)
    (by rw [finrank_top,finrank_fin_fun]; dsimp [n]; omega)
  have single (i : Fin 3) : ¬PackA (g i+1) (AdjoinRoot (q i.succ)) := by
    intro p; have := odd i; have := big i
    have h := FieldLocalCapacity.residue_field (q i.succ) (monic₂ (ir _).ne_zero) (by omega : 4≤g i+1) p
    omega
  have doub (i : Fin 3) := pair (v:=q 0) (t:=q i.succ) dv (odd i) (big i)
  dsimp [n] at critical
  by_cases quad : a=1
  · subst a
    exact QuadraticOddTriple.exclude (K:=fun i => AdjoinRoot (q i)) g (by omega) (by omega) (de.trans (by decide)) degree single
      (fun j => by simpa only [Nat.add_assoc] using doub j) critical
  exact EvenOddTriple.exclude (K:=fun i => AdjoinRoot (q i)) (s:=a+1) g (by omega) (by omega) (by omega)
    (de.trans (by omega)) degree single (fun j => by simpa only [Nat.add_assoc] using doub j) critical

#print axioms bound
end
end FourFactorResidue

import EvenOddTriple
import Degree27Shape

namespace CleanDegree27
noncomputable section
open Module Polynomial LocalAlgebraSplit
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

private theorem repeated {q a t : P} (iq : Irreducible q) (ia : Irreducible a) (it : Irreducible t)
    (dq : q.natDegree=4 ∨ q.natDegree=6) (da : a.natDegree=7)
    (dt : 7≤t.natDegree) (odd : t.natDegree%2=1) (sum : q.natDegree+2*a.natDegree+t.natDegree=27) :
    ¬NonicResidual.Residue 14 (a^2*(q*t)) := by
  intro pack
  have even : CleanOddShapes.EvenFactors q := by
    intro s dv is'
    have same := Polynomial.eq_of_monic_of_associated (monic₂ is'.ne_zero) (monic₂ iq.ne_zero) (is'.associated_of_dvd iq dv)
    rw [same]; omega
  have child : NonicResidual.Residue 7 (q*t) := SquareResidueDescent.descend
    (monic₂ ia.ne_zero) ((monic₂ iq.ne_zero).mul (monic₂ it.ne_zero)) (by omega) pack
  have cap := CleanLocalCapacity.mixed iq.ne_zero even it (by omega) (by omega) (by omega) child
  rw [natDegree_mul iq.ne_zero it.ne_zero] at cap
  omega

/-- A clean degree-27 block without a quadratic factor carries at most thirteen channels. -/
theorem exclude {z : Divisor} (clear : Clear z) (width : wt z=27)
    (no2 : ∀ q : P,q∣z.p → q.natDegree≠2) : ¬NonicResidual.Residue 14 z.p := by
  intro pack
  obtain ⟨v,a,b,c,eq,iv,dv,ia,ib,ic,ba,oa,bb,ob,bc,oc,total⟩ := Degree27Shape.required width clear no2 pack
  have ab : a≠b := by
    rintro rfl; apply repeated iv ia ic dv (by omega) (by omega) (by omega) (by omega)
    rwa [show a^2*(v*c)=v*(a*a*c) by ring,←eq]
  have ac : a≠c := by
    rintro rfl; apply repeated iv ia ib dv (by omega) (by omega) (by omega) (by omega)
    rwa [show a^2*(v*b)=v*(a*b*a) by ring,←eq]
  have be : b≠c := by
    rintro rfl; apply repeated iv ib ia dv (by omega) (by omega) (by omega) (by omega)
    rwa [show b^2*(v*a)=v*(a*b*b) by ring,←eq]
  let q : Fin 4→P := ![v,a,b,c]
  have ir (i : Fin 4) : Irreducible (q i) := by fin_cases i <;> first | exact iv | exact ia | exact ib | exact ic
  have mo (i : Fin 4) := monic₂ (ir i).ne_zero
  letI (i : Fin 4) : Fact (Irreducible (q i)) := ⟨ir i⟩
  letI (i : Fin 4) : FiniteDimensional Apolar.F (AdjoinRoot (q i)) := (mo i).finite_adjoinRoot
  let g (i : Fin 3) := (q i.succ).natDegree/2
  have opt (i : Fin 3) : (q i.succ).natDegree=7 ∨ (q i.succ).natDegree=9 := by
    fin_cases i <;> dsimp [q] <;> omega
  have rankq (i : Fin 4) : finrank Apolar.F (AdjoinRoot (q i))=(q i).natDegree := finrank_quotient_span_eq_natDegree
  have degree (j : Fin 3) : finrank Apolar.F (AdjoinRoot (q j.succ))=2*g j+1 := by
    rw [rankq]; dsimp [g]; rcases opt j with h|h <;> omega
  let s := v.natDegree/2+1
  have smallEven : s=3 ∨ s=4 := by dsimp [s]; omega
  have critical : (∑ i : Fin 3,g i)+s+1=14 := by
    rw [Fin.sum_univ_three]
    change a.natDegree/2+b.natDegree/2+c.natDegree/2+(v.natDegree/2+1)+1=14
    omega
  have single (i : Fin 3) : ¬PackA (g i+1) (AdjoinRoot (q i.succ)) := by
    intro p
    have poss := opt i
    have lo : 4≤g i+1 := by dsimp [g]; omega
    have cap := FieldLocalCapacity.residue_field (q i.succ) (mo i.succ) lo p
    dsimp [g] at cap; omega
  have even : CleanOddShapes.EvenFactors v := by
    intro s sv is'
    have same := Polynomial.eq_of_monic_of_associated (monic₂ is'.ne_zero) (monic₂ iv.ne_zero) (is'.associated_of_dvd iv sv)
    rw [same]; omega
  obtain ⟨t,root⟩ := EvenModulus.root v iv.ne_zero even
  have d0 : finrank Apolar.F (AdjoinRoot (q 0))=2*s-2 := by
    rw [rankq]; change v.natDegree=_; dsimp [s]; omega
  have pair (i : Fin 3) : ¬PackA (g i+s) (AdjoinRoot (q 0)×AdjoinRoot (q i.succ)) := by
    intro p
    let K := AdjoinRoot (q i.succ)
    have off : finrank Apolar.F K=7 ∨ finrank Apolar.F K=9 := by
      change finrank Apolar.F (AdjoinRoot (q i.succ))=7 ∨ finrank Apolar.F (AdjoinRoot (q i.succ))=9
      rw [rankq]; exact opt i
    have cap := PrimeNormDescent.by_frame (A:=AdjoinRoot (q 0)) (K:=K) t root (show finrank Apolar.F K%2=1 by rcases off with h|h <;> rw [h] <;> decide)
      (fun W full => by
        rcases off with d|d
        · exact PrimeNormDescent.frame W (m:=2) d (by decide) (by rw [d]; decide) full
        · exact CompositeNormDescent.small W (Or.inl d) full) p
    have dK : finrank Apolar.F K=2*g i+1 := degree i
    rw [d0,dK] at cap; omega
  apply EvenOddTriple.exclude (K:=fun i => AdjoinRoot (q i)) g smallEven critical (by omega) d0 degree single pair
  have different (p : P) (dp : 7≤p.natDegree) : v≠p := fun e => by have := congrArg natDegree e; omega
  have va := separate iv ia (different _ ba)
  have vb := separate iv ib (different _ bb)
  have vc := separate iv ic (different _ bc)
  rw [eq] at pack
  have arr := FieldLocalCapacity.transport v (a*b*c) (monic₂ iv.ne_zero)
    (((monic₂ ia.ne_zero).mul (monic₂ ib.ne_zero)).mul (monic₂ ic.ne_zero)) ((va.mul_right vb).mul_right vc) pack
  let u := (QuadraticSeptic.crt (a*b) c ((separate ia ic ac).mul_left (separate ib ic be))).trans
    ((QuadraticSeptic.crt a b (separate ia ib ab)).prodCongr (RingEquiv.refl (AdjoinRoot c)))
  exact ExceptionalResidues.via_equiv (four q).symm (ExceptionalResidues.via_equiv ((RingEquiv.refl (AdjoinRoot v)).prodCongr u) arr)

#print axioms exclude
end
end CleanDegree27

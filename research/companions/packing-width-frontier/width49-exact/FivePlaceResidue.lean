import FiveFieldCapacity
import FivePlaceShape

namespace FivePlaceResidue
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37
open IsolatedSeptic (I)

private def two (A : Fin 2→Type) (v : A 0×A 1) : (i : Fin 2)→A i :=
  Fin.cons v.1 (Fin.cons v.2 (fun t => t.elim0))

private def three (A : Fin 3→Type) (v : (A 0×A 1)×A 2) : (i : Fin 3)→A i :=
  Fin.cons v.1.1 (Fin.cons v.1.2 (Fin.cons v.2 (fun t => t.elim0)))

private def split (q : I→P) : ((i : I)→AdjoinRoot (q i)) ≃+*
    (AdjoinRoot (q (.inl 0))×AdjoinRoot (q (.inl 1))) ×
    ((AdjoinRoot (q (.inr 0))×AdjoinRoot (q (.inr 1)))×AdjoinRoot (q (.inr 2))) where
  toFun x := ((x (.inl 0),x (.inl 1)),((x (.inr 0),x (.inr 1)),x (.inr 2)))
  invFun y := Sum.rec (motive:=fun i => AdjoinRoot (q i))
    (two (fun i => AdjoinRoot (q (.inl i))) y.1)
    (three (fun j => AdjoinRoot (q (.inr j))) y.2)
  left_inv x := by funext i; cases i with
                   | inl t => fin_cases t <;> rfl
                   | inr t => fin_cases t <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem exclude {f : P} {a k : ℕ} (small : a=1 ∨ a=2) (shape : FivePlaceShape.Shape f (2*a))
    (channels : k=a+13) : ¬NonicResidual.Residue k f := by
  obtain ⟨u,t,x,y,z,rfl,iu,it,ix,iy,iz,du,dt,dx,dy,dz,ut,xy,xz,yz⟩ := shape
  intro packed
  let q : I→P := Sum.elim (![u,t]) (![x,y,z])
  have ir (i : I) : Irreducible (q i) := by
    cases i with
    | inl j => fin_cases j <;> first | exact iu | exact it
    | inr j => fin_cases j <;> first | exact ix | exact iy | exact iz
  let (i : I) : Fact (Irreducible (q i)) := ⟨ir i⟩
  let (i : I) : FiniteDimensional F (AdjoinRoot (q i)) := (monic₂ (ir i).ne_zero).finite_adjoinRoot
  have rank (i : I) : finrank F (AdjoinRoot (q i))=(q i).natDegree := finrank_quotient_span_eq_natDegree
  have seven (j : Fin 3) : finrank F (AdjoinRoot (q (.inr j)))=7 := by
    rw [rank]; fin_cases j <;> first | exact dx | exact dy | exact dz
  have sep (v w : P) (iv : Irreducible v) (iw : Irreducible w)
      (e : v.natDegree=2*a ∨ v.natDegree=4) (o : w.natDegree=7) : IsCoprime v w :=
    FourFactorResidue.cop iv iw (fun eq => by have := congrArg natDegree eq; omega)
  have lp := ((sep u x iu ix (Or.inl du) dx).mul_right (sep u y iu iy (Or.inl du) dy)).mul_right (sep u z iu iz (Or.inl du) dz)
  have rp := ((sep t x it ix (Or.inr dt) dx).mul_right (sep t y it iy (Or.inr dt) dy)).mul_right (sep t z it iz (Or.inr dt) dz)
  have arr := FieldLocalCapacity.transport _ _ ((monic₂ iu.ne_zero).mul (monic₂ it.ne_zero))
    (((monic₂ ix.ne_zero).mul (monic₂ iy.ne_zero)).mul (monic₂ iz.ne_zero)) (lp.mul_left rp) packed
  let left := QuadraticSeptic.crt u t (FourFactorResidue.cop iu it ut)
  let right := (QuadraticSeptic.crt (x*y) z ((FourFactorResidue.cop ix iz xz).mul_left (FourFactorResidue.cop iy iz yz))).trans
    ((QuadraticSeptic.crt x y (FourFactorResidue.cop ix iy xy)).prodCongr (RingEquiv.refl (AdjoinRoot z)))
  have actual := ExceptionalResidues.via_equiv (split q).symm (ExceptionalResidues.via_equiv (left.prodCongr right) arr)
  exact FiveFieldCapacity.exclude (K:=fun i => AdjoinRoot (q i)) small ((rank (.inl 0)).trans du)
    ((rank (.inl 1)).trans dt) seven channels actual

#print axioms exclude
end
end FivePlaceResidue

import ThreeResidues51
import OcticSplit51

namespace TwoResidues51
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- The degree-31 quotient has now been excluded. Both surviving cases
require seventeen products and the three septics at degree 33. -/
theorem necessary (packing : OriginalTrack.Packing32.PolyRMFE 51 88) :
    ∃ u t a b c : P,NonicResidual.Residue 17 ((u*t)*(a*b*c)) ∧ Irreducible u ∧ Irreducible t ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ u≠t ∧ a≠b ∧ a≠c ∧ b≠c ∧
      a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧
      ((u.natDegree=4 ∧ t.natDegree=8) ∨ (u.natDegree=6 ∧ t.natDegree=6)) := by
  obtain ⟨z,k,u,t,a,b,c,_,critical,pack,eq,iu,it,ia,ib,ic,ut,ab,ac,bc,da,db,dc,degree⟩ := ThreeResidues51.necessary packing
  rw [eq] at pack
  have out (w : wt z=33) (dt : (u.natDegree=4 ∧ t.natDegree=8) ∨ (u.natDegree=6 ∧ t.natDegree=6)) :
      NonicResidual.Residue 17 ((u*t)*(a*b*c)) ∧ Irreducible u ∧ Irreducible t ∧
        Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ u≠t ∧ a≠b ∧ a≠c ∧ b≠c ∧
        a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧
        ((u.natDegree=4 ∧ t.natDegree=8) ∨ (u.natDegree=6 ∧ t.natDegree=6)) :=
    ⟨(show k=17 by omega) ▸ pack,iu,it,ia,ib,ic,ut,ab,ac,bc,da,db,dc,dt⟩
  refine ⟨u,t,a,b,c,?_⟩
  rcases degree with ⟨w,du,dt⟩|⟨w,du,dt⟩|⟨w,du,dt⟩
  · let : Fact (Irreducible u) := ⟨iu⟩
    let : Fact (Irreducible t) := ⟨it⟩
    let : FiniteDimensional F (AdjoinRoot u) := (monic₂ iu.ne_zero).finite_adjoinRoot
    let : FiniteDimensional F (AdjoinRoot t) := (monic₂ it.ne_zero).finite_adjoinRoot
    have degU : finrank F (AdjoinRoot u)=u.natDegree := finrank_quotient_span_eq_natDegree
    have degT : finrank F (AdjoinRoot t)=t.natDegree := finrank_quotient_span_eq_natDegree
    obtain ⟨model⟩ := FiveFieldModel51.necessary (a:=1) (b:=4) iu it ia ib ic ut ab ac bc du dt
      (by decide) (by decide) ⟨Or.inl da,Or.inl db,Or.inl dc⟩ (by omega) pack
    exact (OcticSplit51.quadratic (degU.trans du) (degT.trans dt) model).elim
  · exact out w (Or.inl ⟨du,dt⟩)
  · exact out w (Or.inr ⟨du,dt⟩)

#print axioms necessary
end
end TwoResidues51

import CriticalDegree25

namespace MixedOdd51
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem composite {k : ℕ} {h c : P} (hn : h≠0) (even : CleanOddShapes.EvenFactors h)
    (ic : Irreducible c) (sizes : c.natDegree=25 ∨ c.natDegree=27 ∨ c.natDegree=33)
    (pack : NonicResidual.Residue k (h*c)) : 2*k≤(h*c).natDegree := by
  let mh := monic₂ hn
  let mc := monic₂ ic.ne_zero
  letI : Fact (Irreducible c) := ⟨ic⟩
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot h) := mh.finite_adjoinRoot
  have odd : c.natDegree%2=1 := by omega
  have cop : IsCoprime h c := ic.coprime_iff_not_dvd.mpr (fun dv => by have := even c dv ic; omega) |>.symm
  have split := FieldLocalCapacity.transport h c mh mc cop pack
  obtain ⟨t,root⟩ := EvenModulus.root h hn even
  have deg : finrank F (AdjoinRoot c)=c.natDegree := finrank_quotient_span_eq_natDegree
  have size : finrank F (AdjoinRoot h)=h.natDegree := finrank_quotient_span_eq_natDegree
  have bound : 2*k≤finrank F (AdjoinRoot h)+finrank F (AdjoinRoot c) := by
    apply PrimeNormDescent.by_frame t root (deg.symm ▸ odd) _ split
    intro frame full
    rcases sizes with d|d|d
    · exact CompositeNormDescent.frame (m:=11) (p:=5) (q:=1) frame (deg.trans d) (by decide) full
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact CompositeNormDescent.frame (m:=12) (p:=9) (q:=1) frame (deg.trans d) (by decide) full
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact CompositeNormDescent.frame (m:=15) (p:=3) (q:=11) frame (deg.trans d) (by decide) full
        (by decide) (by decide) (by decide) (by decide +kernel)
  rwa [size,deg,←natDegree_mul hn ic.ne_zero] at bound

#print axioms composite
end
end MixedOdd51

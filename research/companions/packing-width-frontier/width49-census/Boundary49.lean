import FrontierStep

namespace Boundary49
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks

theorem boundary : Hyp 49 83 where
  line := by decide
  minimal d p := by
    have h := FrontierStep.uniform48 49 d (by decide) p
    omega
  earlier k d low p := by
    by_cases early : k<48
    · exact Boundary48.boundary.earlier k d early p
    · have eq : k=48 := by omega
      subst k
      by_contra! narrow
      exact OriginalWidth48.absent (IndependentFrontier.widen p (by omega))

#print axioms boundary
end
end Boundary49

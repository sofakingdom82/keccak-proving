import OriginalWidth51

namespace Boundary52
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks

theorem boundary : Hyp 52 89 where
  line := by decide
  minimal d p := by have h := OriginalWidth51.uniform 52 d (by decide) p; omega
  earlier k d low p := by
    by_cases early : k<51
    · exact Boundary51.boundary.earlier k d early p
    · have eq : k=51 := by omega
      subst k
      by_contra! narrow
      exact OriginalWidth51.absent_pack (IndependentFrontier.widen p (by omega))

end
end Boundary52

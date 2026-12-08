import OriginalWidth46

namespace Boundary47
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks

theorem boundary : Hyp 47 79 where
  line := by decide
  minimal d p := by
    have absent := ConditionalWidth46.absent (fun _ pool fits => SevenQuinticSeptic.exclude pool fits)
    have h := Rate46.propagate absent d 47 (by decide) p
    omega
  earlier k d low p := by
    by_cases early : k<46
    · exact Boundary46.boundary.earlier k d early p
    · have eq : k=46 := by omega
      subst k
      have absent := ConditionalWidth46.absent (fun _ pool fits => SevenQuinticSeptic.exclude pool fits)
      have bound := (ConditionalWidth46.optimal absent d).1 p
      omega
#print axioms boundary
end
end Boundary47

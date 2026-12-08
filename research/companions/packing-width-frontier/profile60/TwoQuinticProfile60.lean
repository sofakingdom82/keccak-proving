import SepticParameters60
import RationalPlaneFlags

namespace TwoQuinticProfile60
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
abbrev profile : Profile 7 := ![0,2,7,6,0,0,0]

theorem exclude {c : Full 60 104} (hyp : DiagonalBlocks.Geometry 60 104 7) (I : Finset (Block c))
    (fit : Fits profile (counts I)) : False := by
  obtain ⟨v,q,s,inj,hq,hs⟩ := SepticParameters60.parameters hyp I profile fit
    (by decide) (by decide) (by decide) 2 7 (by decide) (by decide)
  have sep {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun])
    x.property y.property (fun eq=>ne (Subtype.ext eq))
  exact RationalPlaneFlags.exclude v inj (fun i=>(q i).val) (fun i=>(s i).val)
    (fun i=>(hq i).2.1) (fun i=>(hs i).2.1)
    (fun _ _ ne=>sep (fun e=>ne (q.injective e))) (fun _ _ ne=>sep (fun e=>ne (s.injective e)))
    (fun i j=>sep (by intro e; have w := (hs i).2.1; rw [e,(hq j).2.1] at w; contradiction))
    (fun i=>(hq i).2.2) (fun i=>(hs i).2.2)

#print axioms exclude
end
end TwoQuinticProfile60

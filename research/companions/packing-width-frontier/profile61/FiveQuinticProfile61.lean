import DiagonalCharges
import QuinticSpreadProof
import QuinticSpreadCertificate
import SepticParameters

namespace FiveQuinticProfile61
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

variable {c : Full 61 106} (hyp : DiagonalBlocks.Geometry 61 106 8)
variable (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c)
include hyp in
theorem absent (fit : Fits (![0,5,0,10,0,0,0,0] : Profile 8) (counts A.pool)) : False := by
  obtain ⟨v,q,_,inj,hq,_⟩ := SepticParameters.parameters hyp A.pool _ fit
    (by decide) (by decide) (by decide) 1 2 (by decide) (by decide) 5 0 (by decide) (by decide)
  apply QuinticSpreadProof.exclude QuinticSpread.checked v inj (fun i=>(q i).val) (fun i=>(hq i).2.1) _ (fun i=>(hq i).2.2)
  intro i j ne
  exact DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) (q i).property (q j).property
    (fun h=>ne (q.injective (Subtype.ext h)))

#print axioms absent
end
end FiveQuinticProfile61

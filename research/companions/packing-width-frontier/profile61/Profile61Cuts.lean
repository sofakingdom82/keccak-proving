import MixedShiftParameters
import SepticParameters
import NineSepticFlag
import SepticWordExclusion
import SaturatedSlots
import RationalPlaneFlags

namespace Profile61Cuts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

variable {c : Full 61 106} (hyp : DiagonalBlocks.Geometry 61 106 8)
variable (id : c.bits=LinearMap.id) (A : DiagonalCharges.Assignment c)
include hyp id in
theorem word (p : Profile 8) (fit : Fits p (counts A.pool))
      (mass : total p weight=115) (many : 7<total p (fun _=>1)) (room : 50≤total p (fun i=>i.val+1))
      (a b : ℕ) (qa : a≤p 1) (sb : b≤p 2) (three : 3≤a) (pos : 0<b) (high : 8<b+2*(a-1))
      (shape : 4≤a ∨ (5≤b ∧ total (counts A.pool : Profile 8) (fun i=>i.val+1)+11≤61)) : False := by
    obtain ⟨v,q,s,inj,hq,hs⟩ := SepticParameters.parameters hyp A.pool p fit mass many room 1 2 (by decide) (by decide) a b qa sb
    have sep {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun])
      x.property y.property (fun eq=>ne (Subtype.ext eq))
    refine SepticWordExclusion.exclude v inj (fun i=>(q i).val) (fun i=>(s i).val) three pos high
      (fun i=>(hq i).2.1) (fun i=>(hs i).2.1)
      (fun _ _ ne=>sep (fun e=>ne (q.injective e))) (fun _ _ ne=>sep (fun e=>ne (s.injective e)))
      (fun i j=>sep (by intro e; have w := (hs i).2.1; rw [e,(hq j).2.1] at w; contradiction))
      (fun i=>(hq i).2.2) (fun i=>(hs i).2.2) ?_
    rcases shape with cap|⟨five,row⟩
    · exact Or.inl cap
    · exact Or.inr ⟨five,fun j=>SaturatedSlots.unique_at hyp id A row (s j)⟩

include hyp in
theorem rational (p : Profile 8) (fit : Fits p (counts A.pool))
    (mass : total p weight=115) (many : 7<total p (fun _=>1)) (room : 50≤total p (fun i=>i.val+1))
    (a b : ℕ) (qa : a≤p 1) (sb : b≤p 2) (case : (a=2 ∧ b=7) ∨ (a=1 ∧ b=9)) : False := by
  obtain ⟨v,q,s,inj,hq,hs⟩ := SepticParameters.parameters hyp A.pool p fit mass many room 1 2 (by decide) (by decide) a b qa sb
  have sep {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun])
    x.property y.property (fun eq=>ne (Subtype.ext eq))
  rcases case with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact RationalPlaneFlags.exclude v inj (fun i=>(q i).val) (fun i=>(s i).val)
      (fun i=>(hq i).2.1) (fun i=>(hs i).2.1)
      (fun _ _ ne=>sep (fun e=>ne (q.injective e))) (fun _ _ ne=>sep (fun e=>ne (s.injective e)))
      (fun i j=>sep (by intro e; have w := (hs i).2.1; rw [e,(hq j).2.1] at w; contradiction))
      (fun i=>(hq i).2.2) (fun i=>(hs i).2.2)
  · exact NineSepticFlag.exclude v inj (q 0).val (fun i=>(s i).val) (hq 0).2.1
      (fun i=>(hs i).2.1) (fun _ _ ne=>sep (fun e=>ne (s.injective e)))
      (fun i=>sep (by intro e; have w := (hs i).2.1; rw [e,(hq 0).2.1] at w; contradiction))
      (hq 0).2.2 (fun i=>(hs i).2.2)

include hyp in
theorem no0 (row : (counts A.pool : Profile 8)=![0,0,6,7,0,1,0,0]) : False := by
  exact MixedShiftParameters.exclude hyp A.pool ![0,0,6,7,0,1,0,0] (by rw [row]; decide) 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

include hyp in
theorem no2 (row : (counts A.pool : Profile 8)=![0,1,9,4,1,0,0,0]) : False := by
  exact rational hyp A ![0,1,9,4,1,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide) 1 9 (by decide) (by decide) (by decide)

include hyp in
theorem no4 (row : (counts A.pool : Profile 8)=![0,2,7,5,1,0,0,0]) : False := by
  exact rational hyp A ![0,2,7,5,1,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide) 2 7 (by decide) (by decide) (by decide)

include hyp id in
theorem no7 (row : (counts A.pool : Profile 8)=![0,3,5,6,1,0,0,0]) : False := by
  exact word hyp id A ![0,3,5,6,1,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide) 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide,by rw [row]; decide⟩)

include hyp id in
theorem no10 (row : (counts A.pool : Profile 8)=![0,4,3,7,1,0,0,0]) : False := by
  exact word hyp id A ![0,4,3,7,1,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide) 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

include hyp id in
theorem no16 (row : (counts A.pool : Profile 8)=![0,5,3,7,1,0,0,0]) : False := by
  exact word hyp id A ![0,4,3,7,1,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide) 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

#print axioms no2
end
end Profile61Cuts

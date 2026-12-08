import ThreeProfiles60
import SepticWordExclusion

namespace Grid60
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

theorem absent : ¬Pack 60 105 := by
  intro pack
  obtain ⟨c,id⟩ := standard pack
  obtain ⟨A⟩ := DiagonalCharges.exists_assignment Profile60.geometry id
  have rule (p : Profile 7) (fit : Fits p (counts A.pool))
      (mass : total p weight=113) (many : 7<total p (fun _=>1)) (room : 49≤total p (fun i=>i.val+1))
      (a b : ℕ) (qa : a≤p 1) (sb : b≤p 2) (three : 3≤a) (pos : 0<b) (high : 8<b+2*(a-1))
      (shape : 4≤a ∨ (5≤b ∧ (counts A.pool : Profile 7)=FourProfiles60.endpoint 1)) : False := by
    obtain ⟨v,q,s,inj,hq,hs⟩ := SepticParameters60.parameters Profile60.geometry A.pool p fit mass many room a b qa sb
    have sep {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c Profile60.geometry (by rw [finrank_fin_fun])
      x.property y.property (fun eq=>ne (Subtype.ext eq))
    refine SepticWordExclusion.exclude v inj (fun i=>(q i).val) (fun i=>(s i).val) three pos high
      (fun i=>(hq i).2.1) (fun i=>(hs i).2.1)
      (fun _ _ ne=>sep (fun e=>ne (q.injective e))) (fun _ _ ne=>sep (fun e=>ne (s.injective e)))
      (fun i j=>sep (by intro e; have w := (hs i).2.1; rw [e,(hq j).2.1] at w; contradiction))
      (fun i=>(hq i).2.2) (fun i=>(hs i).2.2) ?_
    rcases shape with cap|⟨five,row⟩
    · exact Or.inl cap
    · exact Or.inr ⟨five,fun j=>FourProfiles60.unique_site id A row (s j)⟩
  obtain ⟨i,row⟩ := ThreeProfiles60.necessary id A
  fin_cases i
  · exact rule ![0,3,5,7,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide)
      3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide,row⟩)
  · exact rule ![0,4,3,8,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide)
      4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  · exact rule ![0,4,3,8,0,0,0] (by rw [row]; decide) (by decide) (by decide) (by decide)
      4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

theorem lower60 (d : ℕ) (h : Pack 60 d) : 106≤d := by
  by_contra! small
  exact absent (IndependentFrontier.widen h (by omega))

#print axioms lower60
end
end Grid60

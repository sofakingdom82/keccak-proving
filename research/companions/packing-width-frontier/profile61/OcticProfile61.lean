import FourteenSepticLines
import DiagonalParameters

namespace OcticProfile61
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

theorem absent {c : Full 61 106} (hyp : DiagonalBlocks.Geometry 61 106 8)
    (I : Finset (Block c)) (fit : Fits (![0,0,14,2,0,0,0,0] : Profile 8) (counts I)) : False := by
  classical
  let p : Profile 8 := ![0,0,14,2,0,0,0,0]
  have mass : total p weight=116 := by decide
  have many : 8<total p (fun _=>1) := by decide
  have room : 50≤total p (fun i=>i.val+1) := by decide
  obtain ⟨J,sub,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _=>1) (fun _=>1) (fun _ _ _ _=>rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=8) hyp 4 J
    (by rw [weight_sum jr,mass]) (by rw [deficit_sum jr]; exact room) (by rw [cnt]; exact many)
  have pick (i : Fin 8) (t0 : ℕ) (le : t0≤p i) :
      ∃ e : Fin t0 ↪ Block c,∀ t,e t∈J ∧ wt (e t).val=weight i := by
    let U := classSet c J (weight i)
    have count : t0≤Fintype.card ↥U := by rw [Fintype.card_coe]; exact le.trans (jr.numbers i).ge
    let ix := (Fin.castLEEmb count).trans (Fintype.equivFin ↥U).symm.toEmbedding
    exact ⟨⟨fun t=>(ix t).val,fun _ _ eq=>ix.injective (Subtype.ext eq)⟩,fun t=>Finset.mem_filter.mp (ix t).property⟩
  obtain ⟨s,hs⟩ := pick 2 14 (by decide)
  have w (i : Fin 14) : wt (s i).val=7 := (hs i).2
  apply FourteenSepticLines.exclude v inj (fun i=>(s i).val) w
  · intro i j ne
    exact DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) (s i).property (s j).property
      (fun eq=>ne (s.injective (Subtype.ext eq)))
  · intro i
    have rank := ranks (⟨s i,(hs i).1⟩ : J) (by change wt (s i).val≤8; rw [w]; decide)
    change 4-(wt (s i).val-fee c (s i).val)≤finrank F ((multiples 8 (s i).val).comap v) at rank
    have eq := (s i).property.1.2.2
    change 2*fee c (s i).val=wt (s i).val+1 at eq
    rw [w] at rank eq
    change 1≤finrank F ((multiples 8 (s i).val).comap v)
    omega

#print axioms absent
end
end OcticProfile61

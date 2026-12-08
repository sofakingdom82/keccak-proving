import DiagonalParameters

namespace SepticParameters
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

/-- Project the tight quintic and septic blocks into a common four-dimensional
parameter space at degree seven. The selected blocks remain in the original
pool, so properties of their marked sites are available in the parameter proof. -/
theorem parameters {k n h : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n h)
    (I : Finset (Block c)) (p : Profile h) (fit : Fits p (counts I))
    (mass : total p weight=n+9) (many : 7<total p (fun _=>1)) (room : n+1-k+4≤total p (fun i=>i.val+1))
    (qi si : Fin h) (wqi : weight qi=5) (wsi : weight si=7) (a b : ℕ) (quints : a≤p qi) (septs : b≤p si) :
    ∃ (v : (Fin 4→F)→ₗ[F] D 7) (q : Fin a ↪ Block c) (s : Fin b ↪ Block c),
      Function.Injective v ∧ (∀ i,q i∈I ∧ wt (q i).val=5 ∧ 2≤finrank F ((multiples 7 (q i).val).comap v)) ∧
      (∀ j,s j∈I ∧ wt (s j).val=7 ∧ 1≤finrank F ((multiples 7 (s j).val).comap v)) := by
  classical
  obtain ⟨J,sub,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _=>1) (fun _=>1) (fun _ _ _ _=>rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=7) hyp 4 J
    (by rw [weight_sum jr,mass]) (by rw [deficit_sum jr]; exact room) (by rw [cnt]; exact many)
  have pick (i : Fin h) (t0 : ℕ) (le : t0≤p i) :
      ∃ e : Fin t0 ↪ Block c,∀ t,e t∈J ∧ wt (e t).val=weight i := by
    let U := classSet c J (weight i)
    have count : t0≤Fintype.card ↥U := by rw [Fintype.card_coe]; exact le.trans (jr.numbers i).ge
    let ix := (Fin.castLEEmb count).trans (Fintype.equivFin ↥U).symm.toEmbedding
    exact ⟨⟨fun t=>(ix t).val,fun _ _ eq=>ix.injective (Subtype.ext eq)⟩,fun t=>Finset.mem_filter.mp (ix t).property⟩
  obtain ⟨q,hq⟩ := pick qi a quints
  obtain ⟨s,hs⟩ := pick si b septs
  have rank (d : Block c) (hd : d∈J) (small : wt d.val≤7) :
      4-(wt d.val-fee c d.val)≤finrank F ((multiples 7 d.val).comap v) := ranks ⟨d,hd⟩ small
  refine ⟨v,q,s,inj,?_,?_⟩
  · intro i
    have w : wt (q i).val=5 := (hq i).2.trans wqi
    have h := rank _ (hq i).1 (by omega)
    have eq := (q i).property.1.2.2
    change 2*fee c (q i).val=wt (q i).val+1 at eq
    exact ⟨sub (hq i).1,w,by omega⟩
  · intro i
    have w : wt (s i).val=7 := (hs i).2.trans wsi
    have h := rank _ (hs i).1 w.le
    have eq := (s i).property.1.2.2
    change 2*fee c (s i).val=wt (s i).val+1 at eq
    exact ⟨sub (hs i).1,w,by omega⟩

end
end SepticParameters

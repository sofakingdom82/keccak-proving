import TwoCubicQuintics

namespace TwoCubicProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

theorem exclude {k n s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (I : Finset (Block c)) (p : Profile s) (fit : Fits p (counts I)) (a b : Fin s)
    (wa : weight a=3) (wb : weight b=5) (na : 2≤p a) (nb : 2≤p b)
    (weightEq : total p weight=n+10) (many : 8<total p (fun _=>1))
    (room : n+1-k+4≤total p (fun j=>j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=8) hyp 4 J
    (by rw [weight_sum jr,weightEq]) (by rw [deficit_sum jr]; exact room) (by omega)
  have pick (i : Fin s) (h : 2≤p i) : ∃ f : Fin 2 → Block c,Function.Injective f ∧ ∀ j,f j∈J ∧ wt (f j).val=weight i := by
    let T := classSet c J (weight i)
    have enough : 2≤Fintype.card ↥T := by rw [Fintype.card_coe]; exact (jr.numbers i).symm ▸ h
    let z := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥T).symm.toEmbedding
    exact ⟨fun j=>(z j).val,Subtype.val_injective.comp z.injective,fun j=>Finset.mem_filter.mp (z j).property⟩
  obtain ⟨C,ci,cc⟩ := pick a na
  obtain ⟨Q,qi,qc⟩ := pick b nb
  have wC (i) : wt (C i).val=3 := (cc i).2.trans wa
  have wQ (i) : wt (Q i).val=5 := (qc i).2.trans wb
  have apart {x y : Block c} (diff : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.property y.property (fun e=>diff (Subtype.ext e))
  have rank (x : Block c) (hx : x∈J) (lo : wt x.val≤8) := ranks ⟨x,hx⟩ lo
  apply TwoCubicQuintics.obstruction v inj (fun i=>(C i).val) (fun i=>(Q i).val) wC wQ
  · exact fun i j ne=>apart (fun e=>ne (ci e))
  · exact fun i j ne=>apart (fun e=>ne (qi e))
  · intro i j
    apply apart
    intro e; have w := wC i; rw [e,wQ] at w; omega
  · intro i
    have w := wC i
    have h := rank (C i) (cc i).1 (by omega)
    have e := (C i).property.1.2.2
    change 2*fee c (C i).val=wt (C i).val+1 at e
    change 4-(wt (C i).val-fee c (C i).val)≤_ at h
    exact le_trans (by omega) h
  · intro i
    have w := wQ i
    have h := rank (Q i) (qc i).1 (by omega)
    have e := (Q i).property.1.2.2
    change 2*fee c (Q i).val=wt (Q i).val+1 at e
    change 4-(wt (Q i).val-fee c (Q i).val)≤_ at h
    exact le_trans (by omega) h

#print axioms exclude
end
end TwoCubicProfile

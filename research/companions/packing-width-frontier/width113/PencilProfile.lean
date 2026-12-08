import BinaryPencils
import DiagonalParameters

namespace PencilProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
variable {k n s : ℕ} {c : Full k n}

/-- A set of four quintic coordinates forces three finite quintics. Their
affine multiples cannot all fit in the four-dimensional space of degree-six
parameters given by the interpolation model. -/
theorem exclude (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (Block c))
    (p : Profile s) (fit : Fits p (counts I)) (i : Fin s) (w5 : weight i=5) (four : 4≤p i)
    (weightEq : total p weight=n+8) (many : 6<total p (fun _=>1))
    (room : n+1-k+4≤total p (fun j => j.val+1)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=6) hyp 4 J
    (by rw [weight_sum jr,weightEq])
    (by rw [deficit_sum jr]; exact room) (by omega)
  let S := range ((D 6).subtype.comp v)
  have size : finrank F S=4 := by
    rw [show S=range ((D 6).subtype.comp v) from rfl,finrank_range_of_inj (f:=((D 6).subtype.comp v)) ((D 6).subtype_injective.comp inj),finrank_fin_fun]
  let Q := classSet c J 5
  let T := Q.filter fun b => b.val.e=0
  let inf := Q.filter fun b => b.val.e≠0
  have infSize : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have dis := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) a.property b.property (fun e => ne (Subtype.ext e))
    exact dis.2.elim (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have enough : 3≤Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have count := jr.numbers i
    rw [w5] at count
    have split := Finset.card_filter_add_card_filter_not (s:=Q) (p:=fun b => b.val.e=0)
    change T.card+inf.card=Q.card at split
    change Q.card=p i at count
    omega
  let ix : Fin 3 ↪ ↥T := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥T).symm.toEmbedding
  let b (j : Fin 3) := (ix j).val.val
  let g (j : Fin 3) := (b j).p
  have part (t : T) := Finset.mem_filter.mp t.property
  have wt5 (j : Fin 3) : wt (b j)=5 := (Finset.mem_filter.mp (part (ix j)).1).2
  have inJ (j : Fin 3) : (ix j).val∈J := (Finset.mem_filter.mp (part (ix j)).1).1
  have fin (j : Fin 3) : (b j).e=0 := (part (ix j)).2
  have deg (j : Fin 3) : (g j).natDegree=5 := by
    have h := wt5 j
    change (g j).natDegree+(b j).e=5 at h
    rw [fin,Nat.add_zero] at h
    exact h
  have dis {i j : Fin 3} (ne : i≠j) : Apart (b i) (b j) :=
    DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) (ix i).val.property (ix j).val.property
      (fun h => ne (ix.injective (Subtype.ext (Subtype.ext h))))
  have distinct {i j : Fin 3} (ne : i≠j) : g i≠g j := by
    intro eq
    apply ne
    apply ix.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Divisor.ext eq ((fin i).trans (fin j).symm)
  have all (j : Fin 3) : multiples 6 (b j)≤range v := by
    let B := multiples 6 (b j)
    have le : (B.comap v).map v≤B := Submodule.map_comap_le _ _
    have r := ranks (⟨(ix j).val,inJ j⟩ : J) (by change wt (b j)≤6; rw [wt5]; decide)
    have eq := (ix j).val.property.1.2.2
    change 2*fee c (b j)=wt (b j)+1 at eq
    change 4-(wt (b j)-fee c (b j))≤finrank F (B.comap v) at r
    have d : finrank F B=2 := by rw [show B=multiples 6 (b j) from rfl, DivisorAmbient.rank _ (by rw [wt5]; decide),wt5]
    have m := (Submodule.equivMapOfInjective v inj (B.comap v)).finrank_eq
    have w := wt5 j
    have full := Submodule.eq_of_le_of_finrank_le le (by omega)
    rw [show multiples 6 (b j)=B from rfl,←full]
    exact LinearMap.map_le_range
  have contains (j : Fin 3) (u : BinaryPencils.A) : g j*(u:P)∈S := by
    have small : (u:P).natDegree≤1 := memD.mp (show (u:P)∈D 1 from u.property)
    let t : D 6 := ⟨g j*(u:P),memD.mpr ((natDegree_mul_le ..).trans (by rw [deg]; omega))⟩
    have live : t∈multiples 6 (b j) := by
      change ∃ q : D (6-wt (b j)),(times (b j).p (6-wt (b j))) q=t.val
      rw [wt5]
      exact ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := all j live
    exact ⟨x,congrArg Subtype.val hx⟩
  have one : (1:P)∈BinaryPencils.A := memD.mpr (by simp)
  have X1 : (X:P)∈BinaryPencils.A := memD.mpr (by simp)
  apply BinaryPencils.exclude S (le_of_eq size) (m:=5) (by decide) (deg 0) (deg 1) (deg 2)
    (monic₂ (b 0).nz) (monic₂ (b 1).nz) (monic₂ (b 2).nz) (dis (by decide : (0:Fin 3)≠1)).1
    (distinct (by decide : (2:Fin 3)≠0)) (distinct (by decide : (2:Fin 3)≠1)) (contains 0) (contains 1)
  · simpa only [mul_one] using contains 2 ⟨1,one⟩
  · simpa only [mul_comm (g 2) X] using contains 2 ⟨X,X1⟩

#print axioms exclude
end
end PencilProfile

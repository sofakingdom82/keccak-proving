import DiagonalParameters

namespace AffineFlagCount
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
set_option maxHeartbeats 90000
abbrev V4 := Fin 4 → F

private theorem two_points {X : Type*} (a b : X) (ab : a≠b) (P : X→Prop) (pa : P a) (pb : P b) :
    ∃ g : Fin 2 → X, Function.Injective g ∧ ∀ i,P (g i) := by
  let g (i : Fin 2) := if i=0 then a else b
  refine ⟨g,?_,?_⟩
  · intro i j h
    by_cases hi : i=0 <;> by_cases hj : j=0
    · exact hi.trans hj.symm
    · exact (ab (by simpa only [g,ite_eq_left hi,ite_eq_right hj] using h)).elim
    · exact (ab (by simpa only [g,ite_eq_left hj,ite_eq_right hi] using h.symm)).elim
    · apply Fin.ext
      have ni : i.val≠0 := fun e=>hi (Fin.ext e)
      have nj : j.val≠0 := fun e=>hj (Fin.ext e)
      omega
  · intro i
    by_cases hi : i=0
    · simpa only [g,ite_eq_left hi] using pa
    · simpa only [g,ite_eq_right hi] using pb

private theorem kernel_word (top : V4 →ₗ[F] F) (B : Submodule F V4)
    (d : 2≤finrank F B) : ∃ z : V4, z∈B ∧ top z=0 ∧ z≠0 := by
  classical
  let f (b : B) : F := top b.val
  have card : Fintype.card B=2^finrank F B := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F B).equivFun.toEquiv
  have no : ¬Function.Injective f := by
    intro fi
    have le := Fintype.card_le_of_injective f fi
    rw [card,ZMod.card] at le
    have high := Nat.pow_le_pow_right (by decide : 0<2) d
    omega
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a,b,same,diff⟩ := no
  refine ⟨a.val-b.val,B.sub_mem a.property b.property,?_,?_⟩
  · change top a.val=top b.val at same
    rw [map_sub,same,sub_self]
  · intro e; exact diff (Subtype.ext (sub_eq_zero.mp e))

private theorem two_outside (top : V4 →ₗ[F] F) (B : Submodule F V4)
    (d : 2 ≤ finrank F B) (escape : ¬B ≤ ker top) :
    ∃ g : Fin 2 → V4, Function.Injective g ∧ ∀ i, g i ∈ B ∧ top (g i) ≠ 0 := by
  classical
  have ex : ∃ x,x∈B ∧ x∉ker top := by
    by_contra! no
    exact escape no
  obtain ⟨x,hx,out⟩ := ex
  obtain ⟨z,hz,zero,nz⟩ := kernel_word top B d
  have diff : x≠x+z := fun e=>nz (add_left_cancel ((add_zero x).trans e)).symm
  apply two_points x (x+z) diff (fun y=>y∈B ∧ top y≠0) ⟨hx,out⟩
  exact ⟨B.add_mem hx hz,by rw [map_add,zero,add_zero]; exact out⟩

/-- The nonzero coefficient half contains at most eight words. If any two
small kernels span the parameter space, at most one stays in its zero half. -/
theorem count {n h : ℕ} (f : Fin n→V4) (fi : Function.Injective f) (top : V4→ₗ[F] F)
    (hit : ∀ i,top (f i)≠0) (pos : 0<n) (B : Fin h→Submodule F V4)
    (dims : ∀ j,2≤finrank F (B j)) (span : Pairwise fun i j=>B i⊔B j=⊤)
    (separate : 2<h → Pairwise fun i j=> B i⊓B j=⊥)
    (miss : ∀ i j,f i∉B j) : n+2*(h-1)≤8 := by
  classical
  let H := ker top
  let A := (Finset.univ : Finset (Fin h)).filter (fun i=>B i≤H)
  let C := (Finset.univ : Finset (Fin h)).filter (fun i=>¬B i≤H)
  have one : A.card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have le := sup_le (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    rw [span ne] at le
    exact hit ⟨0,pos⟩ (le (Submodule.mem_top : f ⟨0,pos⟩ ∈ (⊤ : Submodule F V4)))
  have avail : h-1≤Fintype.card ↥C := by
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin h))) (p:=fun i=>B i≤H)
    change A.card+C.card=_ at split
    rw [Finset.card_univ,Fintype.card_fin] at split
    rw [Fintype.card_coe]; omega
  let pick : Fin (h-1) ↪ ↥C := (Fin.castLEEmb avail).trans (Fintype.equivFin ↥C).symm.toEmbedding
  choose g gi gm using (fun i : Fin (h-1)=>two_outside top (B (pick i).val) (dims _) (Finset.mem_filter.mp (pick i).property).2)
  let O := {x : V4 // x∉H}
  let send : Fin n ⊕ (Fin (h-1) × Fin 2) → O :=
    Sum.elim (fun i=>⟨f i,hit i⟩) (fun p=>⟨g p.1 p.2,(gm p.1 p.2).2⟩)
  have inject : Function.Injective send := by
    rintro (i|⟨i,a⟩) (j|⟨j,b⟩) e
    · exact congrArg Sum.inl (fi (congrArg Subtype.val e))
    · have eq : f i=g j b := congrArg Subtype.val e
      exact (miss i (pick j).val (eq ▸ (gm j b).1)).elim
    · have eq : g i a=f j := congrArg Subtype.val e
      exact (miss j (pick i).val (eq ▸ (gm i a).1)).elim
    · have eq : g i a=g j b := congrArg Subtype.val e
      by_cases ij : i=j
      · subst j
        have ab := gi i eq
        subst b; rfl
      · have more : 2<h := by
          have a := i.isLt; have b := j.isLt
          have ne : i.val≠j.val := fun e=>ij (Fin.ext e)
          omega
        have diff : (pick i).val≠(pick j).val := fun e=>ij (pick.injective (Subtype.ext e))
        have mem : g i a∈B (pick i).val⊓B (pick j).val := ⟨(gm i a).1,eq ▸ (gm j b).1⟩
        rw [separate more diff,Submodule.mem_bot] at mem
        exact ((gm i a).2 (by rw [mem,map_zero])).elim
  have size := top.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at size
  have small := Submodule.finrank_le (range top)
  rw [Module.finrank_self] at small
  have low : 3≤finrank F H := by change 3≤finrank F (ker top); omega
  have hc : Fintype.card H=2^finrank F H := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F H).equivFun.toEquiv
  have cap := Fintype.card_le_of_injective send inject
  change _≤Fintype.card {x : V4 // x∉H} at cap
  rw [Fintype.card_subtype_compl] at cap
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at cap
  have big := Nat.pow_le_pow_right (by decide : 0<2) low
  change n+(h-1)*2≤16-Fintype.card H at cap
  omega

end
end AffineFlagCount

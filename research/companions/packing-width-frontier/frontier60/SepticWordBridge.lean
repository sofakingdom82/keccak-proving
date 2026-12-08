import SepticWordCheck
import DiagonalParameters

namespace SepticWordBridge
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
open SepticWordCheck HomogeneousWords
attribute [local instance] Classical.propDecidable
abbrev V := Fin 4→F
variable (v : V→ₗ[F] D 7)
abbrev enc := (D 7).subtype.comp v
def words : Finset ℕ := (Finset.range 256).filter (fun w=>form 8 w∈range (enc v))
theorem mem_words {x : Nat} : x∈words v ↔ x<256 ∧ form 8 x∈range (enc v) := by
  simp [words]
theorem count : (words v).card≤16 := by
  classical
  have pick (x : ↥(words v)) : ∃ z : V,enc v z=form 8 x.val := ((mem_words v).mp x.property).2
  choose s h using pick
  have inj : Function.Injective s := by
    intro x y eq
    exact Subtype.ext (HomogeneousWords.inj ((mem_words v).mp x.property).1 ((mem_words v).mp y.property).1
      ((h x).symm.trans ((congrArg (enc v) eq).trans (h y))))
  have h := Fintype.card_le_of_injective s inj
  simp only [Fintype.card_coe,V,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  norm_num at h
  exact h

theorem add_words {x y : Nat} (left : x∈words v) (right : y∈words v) : x^^^y∈words v := by
  have a := (mem_words v).mp left
  have b := (mem_words v).mp right
  apply (mem_words v).mpr
  exact ⟨Nat.xor_lt_two_pow (n:=8) a.1 b.1,HomogeneousWords.sum 8 x y ▸ (range (enc v)).add_mem a.2 b.2⟩

theorem key_for (q : Divisor) (w : wt q=5) (free : ∀ j,¬factor (R j) q) :
    ∃ k : Key,form 6 (key k)=q.p := by
  have low : q.p∈D 5 := memD.mpr (by change q.p.natDegree+q.e=5 at w; omega)
  obtain ⟨x,h⟩ := represent low
  have valid (j : Fin 3) : PlaceMaskModel.divides 5 x ⟨j.val,by omega⟩=false := by
    by_contra! ne
    have fac := (PlaceMaskModel.divides_iff w x.isLt h ⟨j.val,by omega⟩).mp (Bool.eq_true_of_not_eq_false ne)
    apply free j
    fin_cases j <;> exact fac
  obtain ⟨k,hk⟩ := classify x valid
  exact ⟨k,hk ▸ h⟩

theorem line_for (inj : Function.Injective v) (q : Divisor) (w : wt q=5) (k : Key) (rep : form 6 (key k)=q.p)
    (d : 2≤finrank F ((multiples 7 q).comap v)) :
    ∃ l : Line,∀ x∈pencil k l,x∈words v := by
  classical
  let K := (multiples 7 q).comap v
  let T := {x : K // x≠0}
  have size : Fintype.card K=2^finrank F K := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv
  have two : 2≤Fintype.card T := by
    change 2≤Fintype.card {x : K // x≠0}
    rw [Fintype.card_subtype_compl,size,Fintype.card_unique]
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤finrank F K from d)
    omega
  let ix := (Fin.castLEEmb two).trans (Fintype.equivFin T).symm.toEmbedding
  have multiplier (i : Fin 2) : ∃ u : Fin 8,q.p*form 3 u=enc v (ix i).val.val := by
    obtain ⟨m,hm⟩ := (ix i).val.property
    have low : m.val∈D 2 := memD.mpr ((memD.mp m.property).trans (by omega))
    obtain ⟨u,hu⟩ := represent low
    exact ⟨u,by change form 3 u=m.val at hu; rw [hu]; exact hm⟩
  choose u hu using multiplier
  have ei : Function.Injective (enc v) := (D 7).subtype_injective.comp inj
  have nz (i : Fin 2) : u i≠0 := by
    intro z
    have h := hu i
    rw [z] at h
    change q.p*val (bits 3 0)=enc v (ix i).val.val at h
    rw [val_zero_bits,mul_zero] at h
    exact (ix i).property (Subtype.ext (ei (h.symm.trans (map_zero _).symm)))
  have diff : u 0≠u 1 := by
    intro eq
    have e := (hu 0).symm.trans (eq ▸ hu 1)
    have j : (0 : Fin 2)=1 := ix.injective (Subtype.ext (Subtype.ext (ei e)))
    contradiction
  obtain ⟨l,all⟩ := pts _ _ (nz 0) (nz 1) diff
  refine ⟨l,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have small := row_small l a ha
  apply (mem_words v).mpr
  refine ⟨mul_bound 5 2 _ _ (key_small k) small,?_⟩
  rw [show form 8 (mult k a)=q.p*form 3 a from (mul_form 5 2 _ _ (key_small k) small).trans (by rw [rep])]
  have inR (i : Fin 2) : q.p*form 3 (u i)∈range (enc v) := ⟨_,(hu i).symm⟩
  rcases all a ha with rfl|h|h|h
  · change q.p*val (bits 3 0)∈_
    rw [val_zero_bits,mul_zero]; exact Submodule.zero_mem _
  · rw [h]; exact inR 0
  · rw [h]; exact inR 1
  · rw [h,HomogeneousWords.sum,mul_add]; exact (range (enc v)).add_mem (inR 0) (inR 1)

theorem grid_subset (a b : Key) (l r : Line)
    (left : ∀ x∈pencil a l,x∈words v) (right : ∀ y∈pencil b r,y∈words v) :
    (grid a b l r).toFinset⊆words v := by
  intro z hz
  obtain ⟨x,hx,t⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
  exact add_words v (left x hx) (right y hy)

end
end SepticWordBridge

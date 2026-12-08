import ThreePlanes51
import SepticWords51

namespace MarkedCubic51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51
open NineQuintics RelativeCuts DivisorAmbient
open PlaneEndpoint51 (Model)
open PlaneWords49 (points)
open PlaceMaskModel (slots sole Site)
open HomogeneousWords (form)
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)

private theorem survivor {a b c : Nat} (hp : PlaneWords50.fivePlane a b c=true) :
    (a=6 ∧ b=18 ∧ c=41) ∨ (a=10 ∧ b=18 ∧ c=37) ∨ (a=12 ∧ b=18 ∧ c=37) := by
  simp only [PlaneWords50.fivePlane,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hp
  rcases hp with ⟨⟨ha,hb⟩,hc⟩|⟨⟨h,hb⟩,hc⟩
  · exact Or.inl ⟨ha,hb,hc⟩
  · rcases h with h|h
    · exact Or.inr (Or.inl ⟨h,hb,hc⟩)
    · exact Or.inr (Or.inr ⟨h,hb,hc⟩)

theorem cubic_septic {x y z : Nat} (p : Model 1 5 x y z) (pl : PlaneWords50.fivePlane x y z=true) :
    let b := p.pick (.inr (.inl 0))
    wt b.val=7 := by
  classical
  let B (j : Fin 6) := p.pick (.inr (.inr j))
  let I := Finset.univ.image B
  let M := classSet p.c p.a.pool 5 ∪ classSet p.c p.a.pool 9
  have options : ∀ j : Fin 16,0<ProfileReduction51.retained 1 j → weight j=5 ∨ weight j=7 ∨ weight j=9 := by decide +kernel
  have choices (j : Slot) : wt (p.pick j).val=1 ∨ wt (p.pick j).val=5 ∨ wt (p.pick j).val=7 ∨ wt (p.pick j).val=9 := by
    rcases weights Boundary51.boundary (p.pick j) with h|⟨i,w⟩
    · exact Or.inl h
    have pos := positive_count p.a (p.hp j).1 i w
    rw [p.row] at pos
    rw [w]; exact Or.inr (options i pos)
  have none := PlaneEndpoint51.no_septic p (QuadraticPlane50.covers pl p.v p.inj p.listed)
  have inc : I⊆M := by
    rintro _ h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have atj := p.hp (.inr (.inr j))
    have paid := factor_wt atj.2
    change wt (H j)≤wt (B j).val at paid
    rw [wH] at paid
    rcases choices (.inr (.inr j)) with w|w|w|w
    · change wt (B j).val=1 at w; omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨atj.1,w⟩)
    · exact (none j w).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨atj.1,w⟩)
  have bi : Function.Injective B := fun _ _ eq => Sum.inr.inj (Sum.inr.inj (p.pi eq))
  have six : I.card=6 := by simp [I,Finset.card_image_of_injective _ bi]
  have five : (classSet p.c p.a.pool 5).card=4 := congrFun p.row (1:Fin 16)
  have nine : (classSet p.c p.a.pool 9).card=2 := congrFun p.row (3:Fin 16)
  have cap := Finset.card_union_le (classSet p.c p.a.pool 5) (classSet p.c p.a.pool 9)
  change M.card≤(classSet p.c p.a.pool 5).card+(classSet p.c p.a.pool 9).card at cap
  have all : I=M := Finset.eq_of_subset_of_card_le inc (by omega)
  let s : Slot := .inr (.inl 0)
  have outside : p.pick s∉M := by
    rw [←all]
    intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    have bad : (Sum.inr (Sum.inr j) : Slot)=Sum.inr (Sum.inl 0) := p.pi eq
    cases bad
  have lc := factor_wt (p.hp s).2
  change wt (Cb 0)≤wt (p.pick s).val at lc
  rw [wC] at lc
  change wt (p.pick s).val=7
  rcases choices s with w|w|w|w
  · omega
  · exact (outside (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(p.hp s).1,w⟩))).elim
  · exact w
  · exact (outside (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(p.hp s).1,w⟩))).elim

theorem catalogued {x y z : Nat} (p : Model 1 5 x y z) (pl : PlaneWords50.fivePlane x y z=true) :
    ∃ (j : ↥p.J) (i : Fin 4),wt j.val.val=7 ∧ SepticWords51.modulus i=j.val.val.p ∧
       4≤(p.a.readers j.val).card := by
  classical
  let sl : Slot := .inr (.inl 0)
  let b := p.pick sl
  have w : wt b.val=7 := cubic_septic p pl
  have hit := p.hp sl
  have common : classSet p.c p.J 7=classSet p.c p.a.pool 7 := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset_filter _ p.sub) (p.allBlocks.numbers (2 : Fin 16)).ge
  have mem : b∈classSet p.c p.a.pool 7 := Finset.mem_filter.mpr ⟨hit.1,w⟩
  rw [←common] at mem
  let j : ↥p.J := ⟨b,(Finset.mem_filter.mp mem).1⟩
  have four := SaturatedSeptic51.four Boundary51.boundary p.id p.a p.low p.tight b hit.1 w ⟨sl,hit.2⟩
  obtain ⟨f,hf⟩ := represent (show b.val.p∈D 7 from memD.mpr (by have : b.val.p.natDegree+b.val.e=wt b.val := rfl; omega))
  have marker : factor (place (slots (3:Site))) b.val := hit.2
  have specific := PlaceMaskModel.sole_of w f.isLt hf (3:Site) marker (p.unique b hit.1)
  have fourTypes : ∀ f : Fin 256,sole 7 f (3:Site)=true → ∃ i : Fin 4,SepticWords51.catalog i=f.val := by decide +kernel
  obtain ⟨i,eq⟩ := fourTypes f specific
  refine ⟨j,i,w,?_,four.ge⟩
  change form 8 (SepticWords51.catalog i)=b.val.p
  rw [eq]; exact hf

theorem basis_words {x y z : Nat} (p : Model 1 5 x y z) (pl : PlaneWords50.fivePlane x y z=true) :
    ∃ s : Fin 3,∀ j : Fin 3,∃ t : Space,(p.v t).val=form 7 ((![![6,18,41],![10,18,37],![12,18,37]] : Fin 3→Fin 3→Nat) s j) := by
  classical
  let S := (Finset.univ : Finset Space).erase 0
  let f (t : Space) := word (p.v t)
  have fi : Function.Injective f := BinaryPlaneBasis.injective.comp p.inj
  have inc : S.image f⊆(points x y z).toFinset := by
    rintro _ h; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr ((p.listed t).mp (Finset.mem_erase.mp ht).1)
  have cardS : S.card=7 := by simp [S,FourQuinticCubic.Space,F,ZMod.card]
  have eq : S.image f=(points x y z).toFinset := by
    apply Finset.eq_of_subset_of_card_le inc
    rw [Finset.card_image_of_injective _ fi,cardS]
    exact List.toFinset_card_le (points x y z)
  have choose (u : Nat) (hu : u∈points x y z) : ∃ t : Space,(p.v t).val=form 7 u := by
    obtain ⟨t,_,et⟩ := Finset.mem_image.mp (eq.symm ▸ List.mem_toFinset.mpr hu)
    have pad := HomogeneousWords.pad (n:=6) (m:=7) (by decide) (BinaryPlaneBasis.bound (p.v t))
    exact ⟨t,by rw [←et]; exact (BinaryPlaneBasis.decode _).symm.trans pad.symm⟩
  rcases survivor pl with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨0,fun j => choose _ ((by decide +kernel : ∀ j : Fin 3,(![6,18,41] : Fin 3→Nat) j∈points 6 18 41) j)⟩
  · exact ⟨1,fun j => choose _ ((by decide +kernel : ∀ j : Fin 3,(![10,18,37] : Fin 3→Nat) j∈points 10 18 37) j)⟩
  · exact ⟨2,fun j => choose _ ((by decide +kernel : ∀ j : Fin 3,(![12,18,37] : Fin 3→Nat) j∈points 12 18 37) j)⟩

#print axioms catalogued
#print axioms basis_words
end
end MarkedCubic51

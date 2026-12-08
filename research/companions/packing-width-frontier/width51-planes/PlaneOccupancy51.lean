import OccupiedSites51
import QuinticSlots51

namespace PlaneOccupancy51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51
open PlaceMaskModel (Site slots)
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open PlaneWords49 (points bits)
open PlaneWords50 (eligible permitted)

def large (i : Fin 16) : Nat := if 9≤weight i then 1 else 0

theorem large_count {c : Full 51 87} (hyp : Hyp 51 87) (I : Finset (BoundaryBlocks.Block c)) :
    (I.filter fun b => 9≤wt b.val).card=total (counts I) large := by
  classical
  rw [←sum_allowance]
  have eq : (∑ b∈I,allowance large (wt b.val))=∑ b∈I,if 9≤wt b.val then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    rcases weights hyp b with one|⟨i,w⟩
    · simp [one]
    · rw [w,at_weight]; rfl
  rw [eq,←Finset.sum_filter]; simp

theorem quintic_members {c : Full 51 87} {J I : Finset (BoundaryBlocks.Block c)}
    (sub : J⊆I) (full : Realizes J (counts I : Profile 16)) {b : BoundaryBlocks.Block c}
    (hb : b∈I) (w : wt b.val=5) : b∈J := by
  have inc : classSet c J 5⊆classSet c I 5 := Finset.filter_subset_filter _ sub
  have same : classSet c J 5=classSet c I 5 := Finset.eq_of_subset_of_card_le inc (full.numbers (1 : Fin 16)).ge
  have mem : b∈classSet c I 5 := Finset.mem_filter.mpr ⟨hb,w⟩
  rw [←same] at mem
  exact (Finset.mem_filter.mp mem).1

def quinticSite (j : Fin 6) : Site := ⟨5+j.val,by omega⟩
private theorem identifies (j : Fin 6) : slots (quinticSite j)=.inr (.inr j) := by fin_cases j <;> rfl
private theorem top_bit (j : Fin 6) : (2016:Nat).testBit (quinticSite j).val=true := by revert j; decide +kernel

theorem necessary {m x y z : Nat} (mdeg : m=5 ∨ m=6 ∨ m=7) {c : Full 51 87}
    (hyp : Hyp 51 87) (a : Assignment c) (J : Finset (BoundaryBlocks.Block c)) (sub : J⊆a.pool)
    (full : Realizes J (counts a.pool : Profile 16))
    (v : Space→ₗ[F] D m) (inj : Function.Injective v) (listed : ∀ t : Space,t≠0 ↔ word (v t)∈points x y z)
    (unique : ∀ b∈a.pool,∀ s t : Slot,factor (place s) b.val → factor (place t) b.val → s=t)
    (pick : Slot→BoundaryBlocks.Block c) (pi : Function.Injective pick) (hp : ∀ j,pick j∈a.pool ∧ factor (place j) (pick j).val)
    (bound : ∀ i : ↥J,wt i.val.val≤m →
      3-(wt i.val.val-fee c i.val.val)≤finrank F ((multiples m i.val.val).comap v)) :
    permitted (eligible m x y z) (counts a.pool (0:Fin 16)) (counts a.pool (1:Fin 16))
      (total (counts a.pool) large)=true := by
  classical
  let block (j : Fin 6) := pick (.inr (.inr j))
  let S := (Finset.univ : Finset (Fin 6)).filter fun j => wt (block j).val=5
  have occ := QuinticSlots51.occupied hyp a unique pick pi hp
  change 6≤S.card+1+(a.pool.filter fun b => 9≤wt b.val).card at occ
  rw [large_count hyp] at occ
  let e := eligible m x y z
  have allowed (j : Fin 6) (hj : j∈S) : (e.2 &&& 2016).testBit (quinticSite j).val=true := by
    have atBlock := hp (.inr (.inr j))
    have w : wt (block j).val=5 := (Finset.mem_filter.mp hj).2
    have member := quintic_members sub full atBlock.1 w
    have k := bound ⟨block j,member⟩ (by change wt (block j).val≤m; omega)
    have f := (block j).property.1.2.2
    change 2*fee c (block j).val=wt (block j).val+1 at f
    have mark : factor (place (slots (quinticSite j))) (block j).val := by rw [identifies]; exact atBlock.2
    have hit := OccupiedSites50.witnesses mdeg (Or.inr rfl) w (quinticSite j) mark
      (unique _ atBlock.1) v inj listed (by
        change 3-(wt (block j).val-fee c (block j).val)≤finrank F ((multiples m (block j).val).comap v) at k
        omega)
    simp only [Nat.testBit_and,top_bit,Bool.and_true]
    exact hit
  have mapIn : S.image quinticSite⊆Finset.univ.filter (fun i : Site => (e.2 &&& 2016).testBit i.val=true) := by
    rintro _ h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,allowed _ hj⟩
  have size := Finset.card_le_card mapIn
  have injective : Function.Injective quinticSite := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp [quinticSite] at this; exact this
  rw [Finset.card_image_of_injective _ injective,←PlaneMaskCounts.card] at size
  have fits := OccupiedSites51.admits_blocks hyp mdeg J v inj listed (fun b h => unique _ (sub h)) bound
  have cub := full.numbers (0 : Fin 16)
  have quin := full.numbers (1 : Fin 16)
  change (classSet c J 3).card=_ at cub
  change (classSet c J 5).card=_ at quin
  rw [cub,quin] at fits
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true (by change 6≤PlaneWords49.bits (e.2 &&& 2016)+1+total (counts a.pool) large; omega),fits⟩

#print axioms necessary
end
end PlaneOccupancy51

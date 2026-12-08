import QuinticSlots50
import MarkedPlane51
import MiddleCharges50
import OccupiedSites49

namespace QuinticSlots51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open AssignedReaders51 LowSepticPlaces44 NonicFactors

theorem occupied {c : Full 51 87} (hyp : Hyp 51 87) (a : Assignment c)
    (unique : ∀ b∈a.pool,∀ s t : Slot,factor (place s) b.val → factor (place t) b.val → s=t)
    (pick : Slot→BoundaryBlocks.Block c) (inj : Function.Injective pick) (hp : ∀ i,pick i∈a.pool ∧ factor (place i) (pick i).val) :
    let block := fun j : Fin 6 => pick (.inr (.inr j))
    6≤((Finset.univ : Finset (Fin 6)).filter fun j => wt (block j).val=5).card+1+
      (a.pool.filter fun b => 9≤wt b.val).card := by
  classical
  let B (j : Fin 6) := pick (.inr (.inr j))
  change 6≤((Finset.univ : Finset (Fin 6)).filter fun j => wt (B j).val=5).card+1+_
  have hB (j : Fin 6) : B j∈a.pool ∧ factor (H j) (B j).val := hp _
  have bi : Function.Injective B := fun _ _ h => Sum.inr.inj (Sum.inr.inj (inj h))
  let S := (Finset.univ : Finset (Fin 6)).filter fun i => wt (B i).val=7
  have one : S.card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have apart := separate c hyp (by rw [finrank_fin_fun]) (by decide) (B i).property (B j).property
      (fun eq => ne (bi (Subtype.ext eq)))
    have here (x) (hx : x∈S) := QuinticSlots50.septic (Finset.mem_filter.mp hx).2 x (hB x).2 (unique _ (hB x).1)
    have zero := both_zero apart (here i hi) (here j hj)
    simpa using zero
  let T := (Finset.univ : Finset (Fin 6)).filter fun j => 9≤wt (B j).val
  have big : T.card≤(a.pool.filter fun b => 9≤wt b.val).card := by
    have inc : T.image B⊆a.pool.filter fun b => 9≤wt b.val := by
      rintro _ hh; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨(hB _).1,(Finset.mem_filter.mp hj).2⟩
    simpa only [Finset.card_image_of_injective _ bi] using Finset.card_le_card inc
  let V := (Finset.univ : Finset (Fin 6)).filter fun i => wt (B i).val=5
  have inc : Finset.univ⊆V∪S∪T := by
    intro j _
    have lower := factor_wt (hB j).2
    rw [wH] at lower
    have fee := (B j).property.1.2.2
    have choice : wt (B j).val=5 ∨ wt (B j).val=7 ∨ 9≤wt (B j).val := by omega
    simpa [V,S,T,or_assoc] using choice
  have lim := Finset.card_le_card inc
  have p := Finset.card_union_le V S
  have q := Finset.card_union_le (V∪S) T
  rw [Finset.card_univ,Fintype.card_fin] at lim
  change 6≤V.card+1+_
  omega

#print axioms occupied
end
end QuinticSlots51

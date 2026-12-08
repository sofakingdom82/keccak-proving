import DiagonalCharges
namespace SaturatedSlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {k n s : ℕ} {c : Full k n}


open DiagonalCharges NineQuintics RelativeCuts

/-- If the reader bound uses all eleven marked slots, a single divisor
cannot use two of them. Discarding either slot would still cover every
marked divisor and would decrease the capacity by one. -/
theorem unique_at (edge : DiagonalBlocks.Geometry k n s) (id : c.bits=LinearMap.id)
    (a : Assignment c) (sat : total (counts a.pool) (fun i : Fin s=>i.val+1)+11≤k)
    (b : BoundaryBlocks.Block c) (p q : Slot) (hp : factor (place p) b.val)
    (hq : factor (place q) b.val) : p=q := by
  classical
  by_contra ne
  let S := {j : Slot // j≠q}
  let site (j : S) := place j.val
  have same (t : BoundaryBlocks.Block c) :
      (∃ j,factor (place j) t.val) ↔ ∃ j,factor (site j) t.val := by
    constructor
    · rintro ⟨j,h⟩
      by_cases jq : j=q
      · subst j
        have tb : t=b := by
          by_contra diff
          have apart := DiagonalBlocks.separate c edge (by rw [finrank_fin_fun]) t.property b.property
            (fun h=>diff (Subtype.ext h))
          exact (Nat.ne_of_gt (place_positive q)) (both_zero apart h hq)
        subst t
        exact ⟨⟨p,ne⟩,hp⟩
      · exact ⟨⟨j,jq⟩,h⟩
    · rintro ⟨j,h⟩; exact ⟨j.val,h⟩
  have bound := budget edge a site (fun j=>place_positive j.val) (fun i : Fin s=>i.val+1) (by
    intro b hb
    rw [←same b]
    have cap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have eq := b.property.1.2.2
    rcases weights edge b with w|⟨i,w⟩
    · have hit := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
      omega
    · rw [w,at_weight]
      have deg : wt b.val=2*i.val+3 := w
      by_cases cl : NonicFactors.Clear b.val
      · have lim := edge.smallIndex
        have cap : (a.readers b).card ≤ i.val+1 := by
          by_contra! high
          apply CleanLocalCapacity.exclude b.val (i.val+2) cl (by have := i.isLt; omega) (by omega)
          exact BoundaryReaders.residue c id b cl _ (a.uses b) _ (by omega)
        omega
      · have hit : ∃ j,factor (place j) b.val := by unfold NonicFactors.Clear at cl; push Not at cl; exact cl
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        omega)
  have size : Fintype.card S=10 := by
    change Fintype.card {j : Slot // j≠q}=10
    rw [Fintype.card_subtype_compl]
    simp [Slot]
  rw [size] at bound
  omega

#print axioms unique_at
end
end SaturatedSlots

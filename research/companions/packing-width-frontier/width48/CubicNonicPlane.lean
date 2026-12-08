import QuinticCubicRelations

namespace CubicNonicPlane
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts NineQuintics RelativeCuts ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {c : Full 48 81} (J : Finset (BoundaryBlocks.Block c))

theorem exclude (hyp : Hyp 48 81) (weight : (∑ i∈J,wt i.val)=88)
    (room : 37≤∑ i∈J,(wt i.val-fee c i.val)) (q : Fin 4 ↪ ↥J) (j : ↥J)
    (five : ∀ i,wt (q i).val.val=5) (finite : ∀ i,(q i).val.val.e=0)
    (prime : ∀ i, Irreducible (q i).val.val.p) (three : wt j.val.val=3)
    (r s : Divisor) (wr : wt r=1) (ws : wt s=1) (cr : Apart j.val.val r) (cs : Apart j.val.val s)
    (rs : Apart r s) (left : ∀ i,Apart (q i).val.val r) (right : ∀ i,Apart (q i).val.val s) : False := by
  let b (i : J) := i.val.val
  have apart : Pairwise fun x y => Apart (b x) (b y) := by
    intro x y ne
    exact separate c hyp (by rw [finrank_fin_fun]) (by decide) x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have allowed (i : J) : A i≤Local 81 (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have ambient (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have dim : finrank F H+3≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]
    exact room
  obtain ⟨v,inj,ranks⟩ := SmallRelationPlane.exists_plane b 81 A H allowed ambient dim
  have rk (i : J) := local_rank c (b i) i.val.property.1.2.1
  have feeEq (i : J) : 2*fee c (b i)=wt (b i)+1 := i.val.property.1.2.2
  have total : (∑ i : J,wt (b i))=88 :=
    (Finset.sum_coe_sort J (fun t : BoundaryBlocks.Block c => wt t.val)).trans weight
  apply QuinticCubicRelations.exclude b apart (fun i => i.val.property.1.1) (fun i => i.val.property.1.2.1)
    total v inj q j (fun x y eq => q.injective (Subtype.ext (Subtype.ext eq))) five finite prime three
    _ _ r s wr ws cr cs rs left right
  · intro i
    have le := ranks (q i)
    have d : finrank F (A (q i))=wt (b (q i))-fee c (b (q i)) := rk (q i)
    have eq := feeEq (q i)
    have w : wt (b (q i))=5 := five i
    omega
  · have le := ranks j
    have d : finrank F (A j)=wt (b j)-fee c (b j) := rk j
    have eq := feeEq j
    change wt (b j)=3 at three
    omega

#print axioms exclude
end
end CubicNonicPlane

import ManyBlockPlane
import DiagonalBlocks
import RelationSpace52

namespace DiagonalParameters
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BoundaryReaders BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

theorem parameters {k n m s : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s) (r : ℕ)
    (J : Finset (BoundaryBlocks.Block c)) (weight : (∑ i∈J,wt i.val)=n+m+2)
    (room : n+1-k+r≤∑ i∈J,(wt i.val-fee c i.val)) (many : m<J.card) :
    ∃ v : (Fin r→F) →ₗ[F] D m,Function.Injective v ∧ ∀ i : ↥J,wt i.val.val≤m →
      r-(wt i.val.val-fee c i.val.val)≤finrank F ((multiples m i.val.val).comap v) := by
  classical
  let b (i : J) := i.val.val
  have apart : Pairwise fun x y => Apart (b x) (b y) := fun x y ne =>
    DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have allowed (i : J) : A i≤Local n (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have ambient (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have dim : finrank F H+r≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+r≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]; exact room
  obtain ⟨e,inj,ranks⟩ := RelationSpace52.exists_plane b n A H allowed ambient r dim
  have total := (Finset.sum_coe_sort J (fun i : Block c => wt i.val)).trans weight
  obtain ⟨L,kernel⟩ := ManyBlockPlane.model b apart (fun i => i.val.property.1.1) (fun i => i.val.property.1.2.1)
    total (by rwa [Fintype.card_coe])
  let v := L.symm.toLinearMap.comp e
  refine ⟨v,L.symm.injective.comp inj,?_⟩
  intro i low
  let f := (ProjectiveQuinticBound.atBlock b i).comp e
  have equal : (multiples m (b i)).comap v=ker f := by
    ext x
    change v x∈multiples m (b i) ↔ (e x).val i=0
    rw [←kernel i low]
    change (L (L.symm (e x))).val i=0 ↔ _
    rw [L.apply_symm_apply]
  rw [equal]
  have rank := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin r→F) (V₂:=↥(Local n (b i))) f
  rw [finrank_fin_fun] at rank
  have cost : finrank F (A i)=wt (b i)-fee c (b i) := local_rank c _ i.val.property.1.2.1
  have cap : finrank F (range f)≤finrank F (A i) := ranks i
  change r-(wt (b i)-fee c (b i))≤finrank F (ker f)
  omega

#print axioms parameters
end
end DiagonalParameters

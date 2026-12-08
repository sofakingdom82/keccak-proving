import ProjectivePolynomialModel
import FourQuinticCubic

namespace ManyBlockPlane
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BoundaryReaders BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
/-- Among more than m pairwise disjoint blocks one avoids every degree-m divisor. -/
theorem avoid (t : Divisor) (many : wt t<Fintype.card ι) : ∃ i,Apart (b i) t := by
  classical
  by_contra! miss
  let g := fun i => meet (b i) t
  have disjoint : Pairwise fun i j => Apart (g i) (g j) := fun i j ne =>
    apart_flip (apart_sub (meet_left _ _) (apart_flip (apart_sub (meet_left _ _) (apart ne))))
  have bound := total_factor g disjoint Finset.univ t (fun i _ => meet_right _ _)
  have positive (i) : 1≤wt (g i) := by
    by_contra! zero
    apply miss i
    exact apart_of_zero (by change wt (g i)=0; omega)
  have paid := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => positive i)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at paid
  omega

include apart in
theorem model {m n : ℕ} (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (weight : (∑ i,wt (b i))=n+m+2) (many : m<Fintype.card ι) :
    ∃ L : D m ≃ₗ[F] Relations b n,∀ i,wt (b i)≤m → ∀ t : D m,(L t).val i=0 ↔ t∈multiples m (b i) := by
  obtain ⟨L,vanish⟩ := RelationParameters.exists_model b apart positive small weight
    (fun t nz => avoid b apart _ (by rwa [wt_lift nz t.property]))
  refine ⟨L,?_⟩
  intro i low t
  change t∈ker ((ProjectiveQuinticBound.atBlock b i).comp L.toLinearMap) ↔ _
  rw [RelationBlockKernel.ker_eq b apart small L vanish weight i low]

/-- After shortening to a block profile with at least three relations, their
degree-m parameter plane contains a kernel of dimension at least two at
each cubic and at least one at each quintic. -/
theorem parameters {k n m : ℕ} {c : Full k n} (hyp : Hyp k n) (lim : k≤61)
    (J : Finset (BoundaryBlocks.Block c)) (weight : (∑ i∈J,wt i.val)=n+m+2)
    (room : n+1-k+3≤∑ i∈J,(wt i.val-fee c i.val)) (many : m<J.card) :
    ∃ v : FourQuinticCubic.Space →ₗ[F] D m,Function.Injective v ∧ ∀ i : ↥J,wt i.val.val≤m →
      3-(wt i.val.val-fee c i.val.val)≤finrank F ((multiples m i.val.val).comap v) := by
  classical
  let b (i : J) := i.val.val
  have apart : Pairwise fun x y => Apart (b x) (b y) := fun x y ne =>
    separate c hyp (by rw [finrank_fin_fun]) lim x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have allowed (i : J) : A i≤Local n (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have ambient (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have dim : finrank F H+3≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]; exact room
  obtain ⟨e,inj,ranks⟩ := SmallRelationPlane.exists_plane b n A H allowed ambient dim
  have total := (Finset.sum_coe_sort J (fun i : Block c => wt i.val)).trans weight
  obtain ⟨L,kernel⟩ := model b apart (fun i => i.val.property.1.1) (fun i => i.val.property.1.2.1)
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
  have rank := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin 3→F) (V₂:=↥(Local n (b i))) f
  rw [finrank_fin_fun] at rank
  have cost : finrank F (A i)=wt (b i)-fee c (b i) := local_rank c _ i.val.property.1.2.1
  have cap : finrank F (range f)≤finrank F (A i) := ranks i
  change 3-(wt (b i)-fee c (b i))≤finrank F (ker f)
  omega

#print axioms parameters
end
end ManyBlockPlane

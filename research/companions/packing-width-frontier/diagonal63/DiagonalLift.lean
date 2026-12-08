import PackingFrontierApplications
import RelationSpace52
import DiagonalBlocks

namespace DiagonalLift
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts CountProfiles ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {k n s : ℕ} {c : Code (V k) k n}

def price (r : ℕ) (i : Block c) := 2^(r-(wt i.val-fee c i.val))-1

private theorem finite_bound (hyp : DiagonalBlocks.Geometry k n s) (J T : Finset (Block c)) (sub : T⊆J)
    (fin : ∀ i∈T, i.val.e=0) (r : ℕ)
    (excess : n+1<∑ i∈J,wt i.val) (eligible : ∀ i∈T,(∑ j∈J,wt j.val)≤n+2+wt i.val)
    (room : n+1-k+(r+1)≤∑ i∈J,(wt i.val-fee c i.val)) : (∑ i∈T,price (r+1) i)≤2^r := by
  classical
  let b (i : J) := i.val.val
  have apart : Pairwise fun i j => Apart (b i) (b j) := by
    intro i j ne
    exact DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun])
      i.val.property j.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  let idx : ↥T ↪ ↥J := ⟨fun j => ⟨j.val,sub j.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
  have total : (∑ i : J,wt (b i))=∑ i∈J,wt i.val := Finset.sum_coe_sort J (fun t : Block c => wt t.val)
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have inLocal (i : J) : A i≤Local n (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have amb (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have dimensions : finrank F H+(r+1)≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+(r+1)≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]
    exact room
  obtain ⟨v,inj,ranks⟩ := RelationSpace52.exists_plane b n A H inLocal amb (r+1) dimensions
  have budget := ProjectiveLiftBudget.budget b apart r n (fun i => i.val.property.1.1)
    (fun i => i.val.property.1.2.1) (total.symm ▸ excess) idx (fun i => fin i.val i.property)
    (fun i => by rw [total]; exact eligible i.val i.property) v inj
  have lower (i : ↥T) : price (r+1) i.val≤2^(finrank F (ker ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)))-1 := by
    have d : finrank F (A (idx i))=wt (b (idx i))-fee c (b (idx i)) :=
      local_rank c _ (idx i).val.property.1.2.1
    have cap := ranks (idx i)
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin (r+1)→F) (V₂:=↥(Local n (b (idx i)))) ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)
    rw [finrank_fin_fun] at eq
    change finrank F (A (idx i))=wt i.val.val-fee c i.val.val at d
    apply Nat.sub_le_sub_right
    apply Nat.pow_le_pow_right (by decide : 0<2)
    omega
  have le := (Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => lower i)).trans budget
  rwa [Finset.sum_coe_sort T (price (r+1))] at le

theorem count (hyp : DiagonalBlocks.Geometry k n s) (J T : Finset (Block c)) (sub : T⊆J) (r M : ℕ)
    (excess : n+1<∑ i∈J,wt i.val) (eligible : ∀ i∈T,(∑ j∈J,wt j.val)≤n+2+wt i.val)
    (room : n+1-k+(r+1)≤∑ i∈J,(wt i.val-fee c i.val))
    (maxPrice : ∀ i∈T,price (r+1) i≤M) : (∑ i∈T,price (r+1) i)≤2^r+M := by
  classical
  let inf := T.filter fun i => i.val.e≠0
  let fin := T.filter fun i => i.val.e=0
  have one : inf.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have apart := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.property y.property (fun e => ne (Subtype.ext e))
    exact apart.2.elim (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have infbound := Finset.sum_le_sum (s:=inf) (f:=price (r+1)) (g:=fun _ => M) (fun i hi => maxPrice i (Finset.mem_filter.mp hi).1)
  simp only [Finset.sum_const,smul_eq_mul] at infbound
  have im := Nat.mul_le_mul_right M one
  have fb := finite_bound hyp J fin (fun i hi => sub (Finset.mem_filter.mp hi).1)
    (fun i hi => (Finset.mem_filter.mp hi).2) r excess (fun i hi => eligible i (Finset.mem_filter.mp hi).1) room
  have split := Finset.sum_filter_add_sum_filter_not (s:=T) (p:=fun i => i.val.e=0) (f:=price (r+1))
  change (∑ i∈fin,price (r+1) i)+(∑ i∈inf,price (r+1) i)=_ at split
  omega

#print axioms count
end
end DiagonalLift

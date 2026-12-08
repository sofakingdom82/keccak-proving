import PackingFrontierApplications
import RelationSpace52
import EdgeBlocks

namespace EdgeSepticBudget
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts CountProfiles ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {k n : ℕ} {c : Code (V k) k n}

/-- Bound the number of finite weight-seven blocks when the relation space has
dimension at least four and removing any one septic leaves weight at most n+2. -/
theorem eight (hyp : EdgeBlocks.Edge k n) (J T : Finset (Block c)) (sub : T⊆J)
    (seven : ∀ i∈T, wt i.val=7) (fin : ∀ i∈T, i.val.e=0)
    (excess : n+1<∑ i∈J,wt i.val) (eligible : (∑ i∈J,wt i.val)≤n+9)
    (room : n+1-k+4≤∑ i∈J,(wt i.val-fee c i.val)) : T.card≤8 := by
  classical
  let b (i : J) := i.val.val
  have apart : Pairwise fun i j => Apart (b i) (b j) := by
    intro i j ne
    exact EdgeBlocks.separate c hyp (by rw [finrank_fin_fun])
      i.val.property j.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  let idx : ↥T ↪ ↥J := ⟨fun j => ⟨j.val,sub j.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
  have w (i : T) : wt (b (idx i))=7 := seven i.val i.property
  have total : (∑ i : J,wt (b i))=∑ i∈J,wt i.val := Finset.sum_coe_sort J (fun t : Block c => wt t.val)
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have inLocal (i : J) : A i≤Local n (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have amb (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have dimensions : finrank F H+4≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+4≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]
    exact room
  obtain ⟨v,inj,ranks⟩ := RelationSpace52.exists_plane b n A H inLocal amb 4 dimensions
  have budget := ProjectiveLiftBudget.budget b apart 3 n (fun i => i.val.property.1.1)
    (fun i => i.val.property.1.2.1) (total.symm ▸ excess) idx (fun i => fin i.val i.property)
    (fun i => by rw [total,w]; omega) v inj
  have lower (i : ↥T) : 1≤2^(finrank F (ker ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)))-1 := by
    have d : finrank F (A (idx i))=wt (b (idx i))-fee c (b (idx i)) :=
      local_rank c _ (idx i).val.property.1.2.1
    have h := (idx i).val.property.1.2.2
    change 2*fee c (b (idx i))=wt (b (idx i))+1 at h
    have w := w i
    have cap := ranks (idx i)
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin 4→F) (V₂:=↥(Local n (b (idx i)))) ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)
    rw [finrank_fin_fun] at eq
    have high : 1≤finrank F (ker ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)) := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) high
    omega
  have le := (Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => lower i)).trans budget
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_coe] at le
  omega

#print axioms eight
end
end EdgeSepticBudget

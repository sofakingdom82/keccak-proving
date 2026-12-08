import DiagonalBlocks

namespace DiagonalZeros
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
open NineQuintics DivisorAmbient
open MirrorChecks (localCheck sumIn sumIn_val check_sum ambient_dim local_rank)
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {k m n s : ℕ} (c : Code U m n)

theorem zero_budget (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k)
    (I : Finset (Block c)) (x : ∀ i : I,localCheck c i.val.val) (zero : (∑ i,(x i).val)=0) (nz : x≠0) :
    (∑ i : I,@ite ℕ (x i=0) (Classical.propDecidable _) (wt i.val.val) 0)≤(∑ i : I,wt i.val.val)-(n+2) := by
  classical
  let active : Finset I := Finset.univ.filter fun i => x i≠0
  let f (i : I) : Module.Dual F (D n) := (x i).val
  have lim : n+2≤∑ i∈active,wt i.val.val := by
    by_contra! short
    have apart : Pairwise fun i j : I => Apart i.val.val j.val.val := by
      intro i j neq
      have ne : i.val.val≠j.val.val := fun h => neq (Subtype.ext (Subtype.ext h))
      exact DiagonalBlocks.separate c hyp dim i.val.property j.val.property ne
    have kills (i : I) : multiples n i.val.val≤ker (f i) := by
      intro y hy
      exact ((range c.enc⊔multiples n i.val.val : Submodule F (D n)).mem_dualAnnihilator _).mp
        (x i).property y ((le_sup_right : multiples n i.val.val≤range c.enc⊔multiples n i.val.val) hy)
    have sum (y : D n) : (∑ i∈active,f i y)=0 := by
      have restrict : (∑ i∈active,f i y)=∑ i,f i y := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        have eq : x j=0 := by by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simp [f,eq])
      rw [restrict]
      have h := LinearMap.congr_fun zero y
      simpa only [f,LinearMap.sum_apply,LinearMap.zero_apply] using h
    apply nz
    funext i
    by_contra ne
    have hit : i∈active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    have van := FullInterpolation.independent (fun j : I => j.val.val) apart
      (fun j => j.val.property.1.1) (fun j => j.val.property.1.2.1) active (by omega) f (fun j _ => kills j) sum i hit
    exact ne (Subtype.ext van)
  have split := Finset.sum_filter_add_sum_filter_not (s:=(Finset.univ : Finset I)) (p:=fun t => x t=0) (f:=fun t => wt t.val.val)
  change _+(∑ i∈active,wt i.val.val)=_ at split
  let absent := (Finset.univ : Finset I).filter fun i => x i=0
  have eq : (∑ i : I,@ite ℕ (x i=0) (Classical.propDecidable _) (wt i.val.val) 0)=∑ i∈absent,wt i.val.val := by
    dsimp only [absent]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases z : x i=0 <;> simp [z]
  rw [eq]
  apply Nat.le_sub_of_add_le
  exact (Nat.add_le_add_left lim _).trans (le_of_eq split)

theorem count (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k) (I : Finset (Block c)) (r : ℕ)
    (many : n+1-k+r≤∑ i∈I,(wt i.val-fee c i.val)) :
    (∑ i∈I,(2^(r-(wt i.val-fee c i.val))-1)*wt i.val)≤(2^r-1)*((∑ i∈I,wt i.val)-(n+2)) := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have room : finrank F H+r≤∑ i : I,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+r≤∑ i : I,finrank F (localCheck c i.val.val)
    rwa [ambient_dim c dim,check_sum c I]
  have result := WeightedZeroCount.count (ι:=I) (H:=↥H) (A:=fun i => ↥(A i)) r
    (sumIn A H incl) (fun i : I => wt i.val.val) ((∑ i : I,wt i.val.val)-(n+2)) room (by
      intro x z nz
      have sum := (sumIn_val A H incl x).symm.trans (congrArg Subtype.val z)
      exact zero_budget c hyp dim I x sum nz)
  rw [←Finset.sum_coe_sort I (fun i : Block c => (2^(r-(wt i.val-fee c i.val))-1)*wt i.val),
      ←Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
  have dims (i : I) : finrank F (A i)=wt i.val.val-fee c i.val.val :=
    local_rank c i.val.val i.val.property.1.2.1
  simpa only [dims] using result

#print axioms count
end
end DiagonalZeros

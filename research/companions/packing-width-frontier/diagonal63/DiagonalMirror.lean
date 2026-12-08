import DiagonalBlocks

namespace DiagonalMirror
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37
open NineQuintics RelativeCuts DivisorAmbient BoundaryBlocks
open DisjointDivisorChecks (accumulate multiple_anti)
variable {k m n s : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable (c : Code U m n)

theorem independent_two (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k)
    (I : Finset (Block c)) (x : ∀ i : I,localCheck c i.val.val)
    (s t : I) (diff : s≠t) (xs : x s=0) (xt : x t=0)
    (zero : (∑ i : I,(x i).val)=0)
    (cap : (∑ i : I,wt i.val.val)≤n+1+wt s.val.val+wt t.val.val) : x=0 := by
  classical
  let f (i : I) : Module.Dual F (D n) := (x i).val
  have zs : f s=0 := congrArg Subtype.val xs
  have zt : f t=0 := congrArg Subtype.val xt
  have sum (y : D n) : (∑ i : I,f i y)=0 := by
    have h := LinearMap.congr_fun zero y
    simpa only [LinearMap.zero_apply,LinearMap.sum_apply] using h
  have kill (i : I) : multiples n i.val.val≤ker (f i) := by
    intro y hy
    exact ((range c.enc⊔multiples n i.val.val : Submodule F (D n)).mem_dualAnnihilator _).mp (x i).property y
      ((le_sup_right : multiples n i.val.val≤range c.enc⊔multiples n i.val.val) hy)
  have apart : Pairwise fun i j : I => Apart i.val.val j.val.val := by
    intro i j neq
    have diff : i.val.val≠j.val.val := fun eq => neq (Subtype.ext (Subtype.ext eq))
    exact DiagonalBlocks.separate c hyp dim i.val.property j.val.property diff
  funext i
  apply Subtype.ext
  exact FullInterpolation.two_zero (fun i : I => i.val.val) apart f (fun i => i.val.property.1.1) (fun i => i.val.property.1.2.1) kill sum s t diff zs zt cap i

theorem count (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k) (r : ℕ)
    (I T : Finset (Block c)) (sub : T⊆I) (many : n+1-k+r≤∑ i∈I,(wt i.val-fee c i.val))
    (pair : ∀ i∈T,∀ j∈T,i≠j → (∑ t∈I,wt t.val)≤n+1+wt i.val+wt j.val) :
    1+(∑ t∈T,(2^(r-(wt t.val-fee c t.val))-1))≤2^r := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  let idx (i : T) : I := ⟨i.val,sub i.property⟩
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  rw [←Finset.sum_coe_sort T (fun t : Block c => 2^(r-(wt t.val-fee c t.val))-1)]
  apply WeightedMirror.count_spaces r idx A H incl (fun t : T => wt t.val.val-fee c t.val.val)
  · intro t; exact local_rank c t.val.val t.val.property.1.2.1
  · change finrank F (range c.enc).dualAnnihilator+r≤∑ i : I,finrank F (localCheck c i.val.val)
    rwa [ambient_dim c dim,check_sum c I]
  · intro s t ne x z hs ht
    have diff : idx s≠idx t := fun eq => ne (Subtype.ext (congrArg (fun v : I => v.val) eq))
    apply DiagonalMirror.independent_two c hyp dim I x (idx s) (idx t) diff hs ht z
    rw [Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
    exact pair s.val s.property t.val t.property (fun e => ne (Subtype.ext e))

#print axioms count
end
end DiagonalMirror


namespace DiagonalMirror
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {k n s : ℕ} {c : Code (PackingReduction.V k) k n}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : DiagonalBlocks.Geometry k n s) (I : Finset (Block c)) (r : ℕ) (p q : Profile s)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : n+1-k+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤n+1+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤n+1+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : n+1-k+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := DiagonalMirror.count c hyp (by rw [finrank_fin_fun]) r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  omega


#print axioms mirror
end
end DiagonalMirror

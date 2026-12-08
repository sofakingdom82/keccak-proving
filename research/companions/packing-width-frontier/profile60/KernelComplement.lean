import DiagonalParameters

namespace KernelComplement
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Module LinearMap
abbrev V (r : ℕ) := Fin r→F

private theorem size {r : ℕ} (K : Submodule F (V r)) [Fintype K] : Fintype.card K=2^finrank F K := by
  classical
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv

/-- Pairwise disjoint kernels compete for the vectors outside a fixed subspace.
A bound on each intersection deducts only the vectors that can lie inside it. -/
theorem budget {r : ℕ} {ι : Type*} [Fintype ι] (H : Submodule F (V r))
    (K : ι→Submodule F (V r)) (dis : Pairwise fun i j=>K i⊓K j=⊥) :
    (∑ i,(2^finrank F (K i)-2^finrank F ↥(K i⊓H)))≤2^r-2^finrank F H := by
  classical
  let S (i) := {x : K i // x.val∉H}
  let out := {x : V r // x∉H}
  let f (x : (i : ι) × S i) : out := ⟨x.2.val.val,x.2.property⟩
  have inject : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : x.val.val=y.val.val := congrArg Subtype.val eq
    by_cases ij : i=j
    · subst j; have xy : x=y := Subtype.ext (Subtype.ext same); subst y; rfl
    · have both : x.val.val∈K i⊓K j := ⟨x.val.property,same ▸ y.val.property⟩
      rw [dis ij,Submodule.mem_bot] at both
      exact (x.property (both.symm ▸ H.zero_mem)).elim
  have card (i) : Fintype.card (S i)=2^finrank F (K i)-2^finrank F ↥(K i⊓H) := by
    let e : {x : K i // x.val∈H} ≃ ↥(K i⊓H) := {
      toFun := fun x=>⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x=>⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
    change Fintype.card {x : K i // x.val∉H}=_
    rw [Fintype.card_subtype_compl,Fintype.card_congr e,size,size]
  have cap := Fintype.card_le_of_injective f inject
  change Fintype.card ((i : ι) × S i)≤Fintype.card {x : V r // x∉H} at cap
  rw [Fintype.card_sigma,Fintype.card_subtype_compl,size] at cap
  simpa only [card,V,Fintype.card_fun,Fintype.card_fin,ZMod.card] using cap

end
end KernelComplement

import KernelComplement

namespace TwoPlanesOutside
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
attribute [local instance] Classical.propDecidable
abbrev V := Fin 4→F

private theorem size (K : Submodule F V) [Fintype K] : Fintype.card K=2^finrank F K := by
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv

/-- Points outside a hyperplane compete with the two points supplied by
each binary plane that crosses the hyperplane. -/
theorem count {n : ℕ} (H : Submodule F V) (big : 3≤finrank F H) (Q : Fin 2→Submodule F V)
    (rank : ∀ i,2≤finrank F (Q i)) (dis : Pairwise fun i j=>Q i⊓Q j=⊥)
    (p : Fin n→V) (different : Function.Injective p) (out : ∀ i,p i∉H)
    (miss : ∀ i j,p i∉Q j) :
    n+(if Q 0≤H then 0 else 2)+(if Q 1≤H then 0 else 2)≤8 := by
  classical
  let A (j : Fin 2) := {x : Q j // x.val∉H}
  let f : Fin n ⊕ ((j : Fin 2) × A j)→{x : V // x∉H} := Sum.elim
    (fun i=>⟨p i,out i⟩) (fun a=>⟨a.2.val.val,a.2.property⟩)
  have inj : Function.Injective f := by
    rintro (i|⟨i,x⟩) (j|⟨j,y⟩) eq
    · exact congrArg Sum.inl (different (congrArg Subtype.val eq))
    · have e : p i=y.val.val := congrArg Subtype.val eq
      exact (miss i j (e ▸ y.val.property)).elim
    · have e : x.val.val=p j := congrArg Subtype.val eq
      exact (miss j i (e ▸ x.val.property)).elim
    · have e : x.val.val=y.val.val := congrArg Subtype.val eq
      by_cases ij : i=j
      · subst j
        have same : x=y := Subtype.ext (Subtype.ext e)
        subst y; rfl
      · have both : x.val.val∈Q i⊓Q j := ⟨x.val.property,e ▸ y.val.property⟩
        rw [dis ij,Submodule.mem_bot] at both
        exact (x.property (both ▸ H.zero_mem)).elim
  have each (j : Fin 2) : (if Q j≤H then 0 else 2)≤Fintype.card (A j) := by
    by_cases contained : Q j≤H
    · simp only [ite_eq_left contained,Nat.zero_le]
    rw [ite_eq_right contained]
    let e : {x : Q j // x.val∈H} ≃ ↥(Q j⊓H) := {
      toFun := fun x=>⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x=>⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
    change 2≤Fintype.card {x : Q j // x.val∉H}
    rw [Fintype.card_subtype_compl,Fintype.card_congr e,size,size]
    have strict : Q j⊓H<Q j := lt_of_le_of_ne inf_le_left (fun eq=>contained (eq ▸ inf_le_right))
    have lower := Submodule.finrank_lt_finrank_of_lt strict
    have dim := rank j
    have exp := Nat.pow_le_pow_right (by decide : 0<2) (show finrank F ↥(Q j⊓H)≤finrank F (Q j)-1 by omega)
    have high := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤finrank F (Q j)-1 by omega)
    have eq : 2^finrank F (Q j)=2^(finrank F (Q j)-1)*2 := by
      rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have target : Fintype.card {x : V // x∉H} = 16-2^finrank F H := by
    rw [Fintype.card_subtype_compl,size H]
    simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  have cap := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fin.sum_univ_two,target] at cap
  have lower := Nat.pow_le_pow_right (by decide : 0<2) big
  have a := each 0
  have b := each 1
  change n+_≤16-2^finrank F H at cap
  omega

#print axioms count
end
end TwoPlanesOutside

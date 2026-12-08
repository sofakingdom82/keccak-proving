import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

namespace FourKernels
noncomputable section
open Module LinearMap
abbrev F := ZMod 2

private theorem size (W : Type*) [AddCommMonoid W] [Module F W] [Module.Finite F W] [Fintype W] :
      Fintype.card W=2^finrank F W := by
    let : AddCommGroup W := Module.addCommMonoidToAddCommGroup F
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F W).equivFun.toEquiv

/-- Four binary subspaces of codimension at most two, with trivial pairwise
intersections, leave at most three nonzero points outside their union. -/
theorem obstruction {V : Type*} [AddCommMonoid V] [Module F V] [Module.Finite F V]
    (K : Fin 4→Submodule F V) (dims : ∀ i,finrank F V≤finrank F (K i)+2)
    (dis : Pairwise fun i j=>K i⊓K j=⊥) (p : Fin 4→V) (inj : Function.Injective p)
    (miss : ∀ i j,p i∉K j) : False := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup F
  let : Fintype V := Fintype.ofEquiv _ (Module.finBasis F V).equivFun.toEquiv.symm
  let S (i : Fin 4) := {x : K i // x≠0}
  let f : Fin 4 ⊕ ((i : Fin 4) × S i) → {x : V // x≠0} := Sum.elim
    (fun i=>⟨p i,fun eq=>miss i 0 (eq ▸ (K 0).zero_mem)⟩)
    (fun a=>⟨a.2.val.val,fun eq=>a.2.property (Subtype.ext eq)⟩)
  have inject : Function.Injective f := by
    rintro (i|⟨i,x⟩) (j|⟨j,y⟩) eq
    · exact congrArg Sum.inl (inj (congrArg Subtype.val eq))
    · have e : p i=y.val.val := congrArg Subtype.val eq
      exact (miss i j (e ▸ y.val.property)).elim
    · have e : x.val.val=p j := congrArg Subtype.val eq
      exact (miss j i (e ▸ x.val.property)).elim
    · have e : x.val.val=y.val.val := congrArg Subtype.val eq
      by_cases ij : i=j
      · subst j
        have same : x=y := Subtype.ext (Subtype.ext e)
        subst y; rfl
      · have both : x.val.val∈K i⊓K j := ⟨x.val.property,e ▸ y.val.property⟩
        rw [dis ij,Submodule.mem_bot] at both
        exact (x.property (Subtype.ext both)).elim
  have sizeS (i : Fin 4) : Fintype.card (S i)=2^finrank F (K i)-1 := by
    change Fintype.card {x : K i // x≠0}=_
    rw [Fintype.card_subtype_compl,size (K i)]
    simp
  have card := Fintype.card_le_of_injective f inject
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.card_subtype_compl,size V] at card
  simp only [sizeS,Fintype.card_unique] at card
  let d := finrank F V
  have hi := Nat.pow_le_pow_right (by decide : 0<2) (show d≤d-2+2 by omega)
  rw [pow_add] at hi
  have lo (i : Fin 4) : 2^(d-2)-1≤2^finrank F (K i)-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_of_le_add (dims i))) 1
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lo i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change 4+_≤2^d-1 at card
  have pos := Nat.two_pow_pos (d-2)
  norm_num at hi
  omega

#print axioms obstruction
end
end FourKernels

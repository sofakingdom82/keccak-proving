import FieldColumnSubsets

namespace FieldSubsetCoordinates
noncomputable section
open Module LinearMap OddAlgebraRelations FieldColumnSubsets
variable {ι : Type} {K : ι→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]

def one (j : ι) : Part K (fun i => i=j) ≃+* K j where
  toFun x := x ⟨j,rfl⟩
  invFun x i := i.property.symm ▸ x
  left_inv x := by funext ⟨i,h⟩; subst i; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def two (j t : ι) (ne : j≠t) : Part K (fun i => i=j ∨ i=t) ≃+* (K j×K t) := by
  classical
  let atJ : {i : ι // i=j ∨ i=t} := ⟨j,Or.inl rfl⟩
  let atT : {i : ι // i=j ∨ i=t} := ⟨t,Or.inr rfl⟩
  have diff : atJ≠atT := fun h => ne (congrArg Subtype.val h)
  exact {
    toFun := fun x => (x atJ,x atT)
    invFun := fun z => Pi.single atJ z.1 + Pi.single atT z.2
    left_inv := by
      intro x; funext i
      obtain ⟨i,hi⟩ := i
      rcases hi with h|h
      · subst i; change (Pi.single atJ (x atJ)+Pi.single atT (x atT) : Part K (fun i => i=j ∨ i=t)) atJ=_
        simp [Pi.single_eq_of_ne diff,atJ]
      · subst i; change (Pi.single atJ (x atJ)+Pi.single atT (x atT) : Part K (fun i => i=j ∨ i=t)) atT=_
        simp [Pi.single_eq_of_ne diff.symm,atT]
    right_inv := by intro z; ext <;> simp [Pi.single_eq_of_ne diff,Pi.single_eq_of_ne diff.symm]
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

def linear {R S : Type} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    (e : R ≃+* S) : R ≃ₗ[F] S where
  toLinearMap := e.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

end
end FieldSubsetCoordinates

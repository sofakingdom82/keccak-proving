import GroupSepticPrices

namespace GroupProjectionRank
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit AlgebraGroupImages
variable {J : Fin 3→Type} [∀ j,Field (J j)] [∀ j,Algebra F (J j)] [∀ j,FiniteDimensional F (J j)]
variable {Q : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,J j))
    (D : Q→ₗ[F] V k) (L : (∀ j,J j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
variable (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0)

include law only in
/-- Rank already shared with earlier groups is unavailable for buying additional channels. -/
theorem incremental (j : Fin 3) (g : ℕ) (single : ¬PackA (g+1) (J j))
    (W : Submodule F Q) (cross : ∀ x∈image E pick j,∀ y∈W,D (x*y)=0) :
    finrank F (group pick j)+finrank F W ≤ g+finrank F (W⊔image E pick j : Submodule F Q) := by
  let S := group pick j
  let Z : Submodule F Q := W⊔image E pick j
  let prev : Submodule F Z := W.comap Z.subtype
  let e : S→ₗ[F] Z := (E.comp S.subtype).codRestrict Z (fun x =>
    (le_sup_right : image E pick j≤Z) ⟨x.val,x.property,rfl⟩)
  let proj := prev.mkQ.comp e
  let U := S ⊓ W.comap E
  let lift : ker proj →ₗ[F] U := (S.subtype.comp (ker proj).subtype).codRestrict U (by
    intro x
    refine ⟨x.val.property,?_⟩
    exact (Submodule.Quotient.mk_eq_zero prev).mp (show prev.mkQ (e x.val)=0 from x.property))
  have li : Function.Injective lift := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) h))
  have lower := finrank_le_finrank_of_injective li
  have bound : finrank F U≤g := by
    by_contra! high
    apply single
    apply from_subspace U (((LinearMap.proj j).comp P).comp U.subtype) (L.comp (LinearMap.single F J j)) _ (by omega)
    intro x y
    have h := GroupSepticPrices.local_law E P D L law pick only j x.val y.val x.property.1
    have nil := cross (E x.val) ⟨x.val,x.property.1,rfl⟩ (E y.val) y.property.2
    change (L.comp (LinearMap.single F J j)) (P x.val j*P y.val j)=x.val*y.val
    simpa only [nil,zero_add] using h
  let inc : W→ₗ[F] prev := ((W.inclusion (le_sup_left : W≤Z))).codRestrict prev (fun x => x.property)
  have ii : Function.Injective inc := fun x y h => Subtype.ext (congrArg (fun z : prev => z.val.val) h)
  have iw := finrank_le_finrank_of_injective ii
  have r := Submodule.finrank_le (range proj)
  have rn := proj.finrank_range_add_finrank_ker
  have qq := prev.finrank_quotient_add_finrank
  change finrank F S+finrank F W≤g+finrank F Z
  omega

include law only in
/-- The shared component's encoder must carry the sum of all three groups'
excess channels beyond their respective single-field capacities. -/
theorem bound (g : Fin 3→ℕ) (single : ∀ j,¬PackA (g j+1) (J j)) :
    k≤(∑ j,g j)+finrank F (range E) := by
  classical
  let T := image E pick
  have cr (i j : Fin 3) (ne : i≠j) (x : Q) (hx : x∈T i) (y : Q) (hy : y∈T j) : D (x*y)=0 :=
    AlgebraGroupImages.cross E P D L law pick only ne hx hy
  have h0 := AlgebraGroupImages.price E P D L law pick only 0 (g 0) (single 0)
  have h1 := incremental E P D L law pick only 1 (g 1) (single 1) (T 0) (cr 1 0 (by decide))
  have h2 := incremental E P D L law pick only 2 (g 2) (single 2) (T 0⊔T 1) (by
    intro x hx y hy
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add,map_add,cr 2 0 (by decide) x hx v hv,cr 2 1 (by decide) x hx w hw,add_zero])
  have sub (j : Fin 3) : T j≤range E := by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  have cap := Submodule.finrank_mono (sup_le (sup_le (sub 0) (sub 1)) (sub 2))
  have tot : (∑ j,finrank F (group pick j))=k := by
    trans ∑ j : Fin 3,(Finset.univ.filter fun i => pick i=j).card
    · exact Finset.sum_congr rfl (fun j _ => ResidualCoordinates.dim (fun i => pick i=j))
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset (Fin 3))) (g:=pick)
  change finrank F (group pick 0)≤g 0+finrank F (T 0) at h0
  change finrank F (group pick 1)+finrank F (T 0)≤g 1+finrank F (T 0⊔T 1 : Submodule F Q) at h1
  change finrank F (group pick 2)+finrank F (T 0⊔T 1 : Submodule F Q)≤g 2+finrank F ((T 0⊔T 1)⊔T 2 : Submodule F Q) at h2
  rw [Fin.sum_univ_three] at tot ⊢
  omega

#print axioms bound
end
end GroupProjectionRank

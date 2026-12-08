import SmallProductTransform
import OddCaps51
import GroupProjectionRank

namespace DodecicLines51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit AlgebraGroupImages CoordinatePartition
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- The fourth Frobenius fixed space, regarded as an algebra so that its
multiplication can be used as the shared component of a local packing. -/
def quartic (K : Type) [Field K] [Algebra F K] : Subalgebra F K where
  carrier := (FrobeniusReadRatios.fixed K 4 : Set K)
  add_mem' := (FrobeniusReadRatios.fixed K 4).add_mem
  mul_mem' := by intro x y hx hy; exact (mul_pow x y 16).trans (congrArg₂ (·*·) hx hy)
  zero_mem' := (FrobeniusReadRatios.fixed K 4).zero_mem
  one_mem' := one_pow _
  algebraMap_mem' := by
    intro x
    have bits : ∀ x : F,x=0 ∨ x=1 := by decide
    rcases bits x with rfl|rfl
    · rw [map_zero]; exact (FrobeniusReadRatios.fixed K 4).zero_mem
    · rw [map_one]; exact one_pow _

theorem dim : finrank F (quartic K)≤4 := FrobeniusReadRatios.dim_fixed (K:=K) 4 (by decide)

theorem root (degree : finrank F K=12) : ∃ w : quartic K,w*w+w+1=0 := by
  obtain ⟨w,eq⟩ := EvenDegreeScalar.field_root K (s:=6) degree
  have cube : w^3=1 := by linear_combination (w-1)*eq
  have mem : w∈quartic K := by
    change w^16=w
    rw [show 16=3*5+1 by decide,pow_succ,pow_mul,cube,one_pow,one_mul]
  exact ⟨⟨w,mem⟩,Subtype.ext eq⟩

/-- Eight input dimensions and a five-dimensional decoder kernel force
each nonzero side of a split into a scaled quartic line. -/
theorem line (U V W : Submodule F K) (degree : finrank F K=12)
    (high : 8≤finrank F U+finrank F V) (thin : finrank F W≤5)
    (pu : U≠⊥) (pv : V≠⊥) (products : ∀ x∈U,∀ y∈V,x*y∈W) :
    ∃ a : K,a≠0 ∧ ∀ x∈U,a⁻¹*x∈quartic K := by
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pu
  obtain ⟨b,hb,bn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pv
  have flip (y) (hy : y∈V) (x) (hx : x∈U) : y*x∈W := mul_comm x y ▸ products x hx y hy
  have lu := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj U W bn (flip _ hb))
  have lv := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj V W an (products _ ha))
  have cop : Nat.Coprime (2^(4+1)-1) (2^(finrank F K)-1) := by rw [degree]; decide
  have nu : finrank F U≠5 := by
    intro eq
    have cap := SmallProductTransform.full_side U V W (eq.symm ▸ cop) (by omega) flip
    omega
  have nv : finrank F V≠5 := by
    intro eq
    have cap := SmallProductTransform.full_side V U W (eq.symm ▸ cop) (by omega) products
    omega
  exact SmallProductTransform.ratios V U W (m:=4) (by decide) (by omega) (by omega) thin cop flip

variable {J : Fin 3→Type} [∀ j,Field (J j)] [∀ j,Algebra F (J j)] [∀ j,FiniteDimensional F (J j)]
variable {k : ℕ} (E : V k→ₗ[F] K) (P : V k→ₗ[F] (∀ j,J j))
    (D : K→ₗ[F] V k) (L : (∀ j,J j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
variable (pick : Fin k→Fin 3) (only : ∀ i j,j≠pick i → P (unit i) j=0)

omit [∀ j,FiniteDimensional F (J j)] in
include law only in
theorem group_line (j : Fin 3) (degree : finrank F K=12) (high : 8≤finrank F (range E))
    (low : finrank F (ker D)≤5) (other : ∃ i,pick i≠j ∧ E (unit i)≠0) :
    ∃ a : K,a≠0 ∧ ∀ x∈image E pick j,a⁻¹*x∈quartic K := by
  classical
  let p := fun i => pick i=j
  let U := image E pick j
  let V' := (space fun i => ¬p i).map E
  by_cases pu : U=⊥
  · exact ⟨1,one_ne_zero,fun x hx => by change x∈U at hx; rw [pu,Submodule.mem_bot] at hx; simp [hx]⟩
  obtain ⟨i,hi,live⟩ := other
  have pv : V'≠⊥ := by
    intro zero
    have v : E (unit i)∈V' := ⟨unit i,SmallFieldGroup.unit_mem hi,rfl⟩
    exact live ((Submodule.mem_bot F).mp (zero ▸ v))
  have cover := SplitSexticGroup.rank_cover p E
  change finrank F (range E)≤finrank F U+finrank F V' at cover
  apply line U V' (ker D) degree (by omega) low pu pv
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have vanish : P x*P y=0 := by
    funext t
    by_cases eq : t=j
    · subst t
      have zero : P y j=0 := by
        apply CoordinatePartition.from_units (fun i => ¬p i) ((LinearMap.proj j).comp P) _ y hy
        intro i hi; exact only i j (Ne.symm hi)
      simp [Pi.mul_apply,zero]
    · simp [Pi.mul_apply,AlgebraGroupImages.outside P pick only eq hx]
  simpa [vanish,CoordinatePartition.mixed p x y hx hy] using law x y

include law only in
theorem price (j : Fin 3) (degree : finrank F K=12) (seven : finrank F (J j)=7)
    (a : K) (an : a≠0) (fixed : ∀ x∈image E pick j,a⁻¹*x∈quartic K) : finrank F (group pick j)≤5 := by
  let S := group pick j
  let enc : S→ₗ[F] quartic K := (((Algebra.lmul F K a⁻¹).comp E).comp S.subtype).codRestrict
    (quartic K).toSubmodule (fun x => fixed _ ⟨x.val,x.property,rfl⟩)
  let dec := D.comp ((Algebra.lmul F K (a*a)).comp (quartic K).val.toLinearMap)
  let T := ((LinearMap.proj j).comp P).comp S.subtype
  let B := L.comp (LinearMap.single F J j)
  have works (x y : S) : dec (enc x*enc y)+B (T x*T y)=x.val*y.val := by
    change D ((a*a)*((a⁻¹*E x.val)*(a⁻¹*E y.val)))+B _=_
    rw [show (a*a)*((a⁻¹*E x.val)*(a⁻¹*E y.val))=E x.val*E y.val by field_simp]
    exact GroupSepticPrices.local_law E P D L law pick only j x.val y.val x.property
  have pack : PackA (finrank F S) (quartic K×J j) := from_subspace S (enc.prod T) (dec.coprod B) works le_rfl
  obtain ⟨t,ht⟩ := root degree
  have cap := OddCaps51.mixed t ht (Or.inl seven) pack
  have bound := dim (K:=K)
  change finrank F S≤5
  omega

#print axioms price
#print axioms group_line
end
end DodecicLines51

import QuadraticAxis50
import OddGroupPrices51
import PackingCriticalFrames

namespace QuadraticAxis51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit AlgebraGroupImages
variable {H : Type} [Field H] [Algebra F H] [FiniteDimensional F H]

/-- The elements fixed by the square of Frobenius form a binary algebra of dimension at most two. -/
def quadratic (H : Type) [Field H] [Algebra F H] : Subalgebra F H where
  carrier := (FrobeniusReadRatios.fixed H 2 : Set H)
  add_mem' := (FrobeniusReadRatios.fixed H 2).add_mem
  mul_mem' := by intro x y hx hy; exact (mul_pow x y 4).trans (congrArg₂ (·*·) hx hy)
  zero_mem' := (FrobeniusReadRatios.fixed H 2).zero_mem
  one_mem' := one_pow _
  algebraMap_mem' := by
    intro x
    have bits : ∀ x : F,x=0 ∨ x=1 := by decide
    rcases bits x with rfl|rfl
    · rw [map_zero]; exact (FrobeniusReadRatios.fixed H 2).zero_mem
    · rw [map_one]; exact one_pow _

theorem dim : finrank F (quadratic H)≤2 := FrobeniusReadRatios.dim_fixed (K:=H) 2 (by decide)

theorem root {b : ℕ} (degree : finrank F H=2*b) : ∃ w : quadratic H,w*w+w+1=0 := by
  obtain ⟨w,eq⟩ := EvenDegreeScalar.field_root H degree
  have cube : w^3=1 := by linear_combination (w-1)*eq
  have member : w∈quadratic H := by change w^4=w; rw [pow_succ,cube,one_mul]
  exact ⟨⟨w,member⟩,Subtype.ext eq⟩

/-- Two binary planes whose mixed products fit in a plane are scalar multiples of the quadratic subfield. -/
theorem plane (U V W : Submodule F H) (u : finrank F U=2) (v : finrank F V=2) (w : finrank F W≤2)
    (prod : ∀ x∈U,∀ y∈V,x*y∈W) : ∃ a : H,a≠0 ∧ ∀ x∈U,a⁻¹*x∈quadratic H := by
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F U))
  let L := SmallFieldProducts.scale V W a (prod a ha)
  have inj : Function.Injective L := SmallFieldProducts.scale_inj V W an (prod a ha)
  have lo := finrank_le_finrank_of_injective inj
  have onto := (injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F V=finrank F W)).mp inj
  refine ⟨a,an,?_⟩
  intro x hx
  by_cases xn : x=0
  · rw [xn,mul_zero]; exact (quadratic H).zero_mem
  have h := SmallFieldProducts.stabilizes V (div_ne_zero xn an) (w:=x/a) (by
    intro y hy
    obtain ⟨z,hz⟩ := onto ⟨x*y,prod x hx y hy⟩
    have az : a*z.val=x*y := congrArg Subtype.val hz
    have rep : x/a*y=z.val := by field_simp; linear_combination -az
    rw [rep]; exact z.property)
  rw [v] at h
  change (a⁻¹*x)^4=a⁻¹*x
  rw [mul_comm,←div_eq_mul_inv,pow_succ,show (x/a)^3=1 from h,one_mul]

variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
variable {J : Fin 3→Type} [∀ j,Field (J j)] [∀ j,Algebra F (J j)] [∀ j,FiniteDimensional F (J j)]
variable {k : ℕ} (A : V k→ₗ[F] K) (C : V k→ₗ[F] H) (P : V k→ₗ[F] (∀ j,J j))
    (D : K→ₗ[F] V k) (M : H→ₗ[F] V k) (L : (∀ j,J j)→ₗ[F] V k)
    (law : ∀ x y,D (A x*A y)+M (C x*C y)+L (P x*P y)=x*y)

include law in
theorem price {b : ℕ} (even : finrank F H=2*b) (pick : Fin k→Fin 3)
    (only : ∀ i j,j≠pick i → P (unit i) j=0) (g : Fin 3→ℕ) (j : Fin 3)
    (dj : finrank F (J j)=2*g j+1) (opt : g j=3 ∨ g j=4 ∨ g j=5)
    (silent : ∀ x∈image (A.prod C) pick j,x.1=0) (a : H) (an : a≠0)
    (line : ∀ x∈image (A.prod C) pick j,a⁻¹*x.2∈quadratic H) : OddGroupPrices51.fee pick g j≤1 := by
  let S := group pick j
  let enc : S→ₗ[F] quadratic H := (((Algebra.lmul F H a⁻¹).comp C).comp S.subtype).codRestrict
    (quadratic H).toSubmodule (fun x => line _ ⟨x.val,x.property,rfl⟩)
  let dec := M.comp ((Algebra.lmul F H (a*a)).comp (quadratic H).val.toLinearMap)
  let T := ((LinearMap.proj j).comp P).comp S.subtype
  let B := L.comp (LinearMap.single F J j)
  have works (x y : S) : dec (enc x*enc y)+B (T x*T y)=x.val*y.val := by
    have h := GroupSepticPrices.local_law (A.prod C) P (D.coprod M) L law pick only j x.val y.val x.property
    have z : A x.val=0 := silent _ ⟨x.val,x.property,rfl⟩
    change D (A x.val*A y.val)+M (C x.val*C y.val)+B (T x*T y)=_ at h
    change M ((a*a)*((a⁻¹*C x.val)*(a⁻¹*C y.val)))+B _=_
    rw [show (a*a)*((a⁻¹*C x.val)*(a⁻¹*C y.val))=C x.val*C y.val by field_simp]
    simpa [z] using h
  have localPack : PackA (finrank F S) (quadratic H×J j) := from_subspace S (enc.prod T) (dec.coprod B) works le_rfl
  obtain ⟨t,ht⟩ := root even
  have bd := OddCaps51.mixed t ht (show finrank F (J j)=7 ∨ finrank F (J j)=9 ∨ finrank F (J j)=11 by omega) localPack
  have qdim := dim (H:=H)
  change finrank F S-g j≤1
  omega

#print axioms price
end
end QuadraticAxis51

import QuarticCriticalShare

namespace QuotientDecoderRank
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem onto : Function.Surjective ((range L).mkQ.comp D) := by
  intro z
  obtain ⟨x,rfl⟩ := (range L).mkQ_surjective z
  refine ⟨E x*E 1,?_⟩
  have h := congrArg (range L).mkQ (law x 1)
  have vanish (r : R) : (range L).mkQ (L r)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,rfl⟩
  rw [map_add,vanish,add_zero,mul_one] at h
  exact h

include law in
theorem ranks : finrank F (ker ((range L).mkQ.comp D))+k=finrank F Q+finrank F (range L) := by
  let T := (range L).mkQ.comp D
  have sur : Function.Surjective T := onto E P D L law
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at h
  have d := (range L).finrank_quotient_add_finrank
  rw [finrank_fin_fun] at d
  change finrank F (ker T)+k=_
  omega

include law in
theorem upper (i : Fin k) (live : E (unit i)≠0) :
    finrank F (range E)≤finrank F (ker ((range L).mkQ.comp D))+1 := by
  classical
  let T := (range L).mkQ.comp D
  let S := range E
  let m := (Algebra.lmul F Q (E (unit i))).comp S.subtype
  let G := T.comp m
  have image : range G≤Submodule.span F {(range L).mkQ (unit i)} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property
    have d := congrArg (range L).mkQ (law (unit i) y)
    have vanish (r : R) : (range L).mkQ (L r)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,rfl⟩
    rw [map_add,vanish,add_zero,
      mul_comm (unit i) y,SmallFieldGroup.supported_mul,map_smul] at d
    change T (E (unit i)*x.val)∈_
    rw [←hy,show T (E (unit i)*E y)=_ from d]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have dimLine : finrank F (Submodule.span F {(range L).mkQ (unit i)})≤1 := by
    by_cases h : (range L).mkQ (unit i)=0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]; decide
    · rw [finrank_span_singleton h]
  have cap := (Submodule.finrank_mono image).trans dimLine
  let embed : ker G→ₗ[F] ker T := (m.comp (ker G).subtype).codRestrict (ker T) (fun x => x.property)
  have inj : Function.Injective embed := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact mul_left_cancel₀ live (congrArg Subtype.val eq)
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  have dim := G.finrank_range_add_finrank_ker
  change finrank F S≤finrank F (ker T)+1
  omega

#print axioms ranks
#print axioms upper
end
end QuotientDecoderRank

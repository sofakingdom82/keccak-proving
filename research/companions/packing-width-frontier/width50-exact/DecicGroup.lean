import OcticGroupAnchor
import PackingCriticalFrames

namespace DecicGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Stabilizing a four-dimensional subspace in a degree-six or degree-ten field forces
a nonzero scalar into the quadratic subfield. -/
theorem fixed_four (degree : finrank F K=6 ∨ finrank F K=10) {S : Submodule F K} (dim : finrank F S=4)
    {w : K} (nz : w≠0) (closed : ∀ x∈S,w*x∈S) : w^3=1 := by
  have a := SmallFieldProducts.stabilizes S nz closed
  have b := SmallFieldProducts.stabilizes (⊤ : Submodule F K) nz (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at b
  rw [dim] at a
  have gcd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)
  rcases degree with eq|eq <;> rw [eq] at gcd <;> exact orderOf_dvd_iff_pow_eq_one.mp (show orderOf w∣3 from gcd)

theorem four_side (P Q W : Submodule F K) (degree : finrank F K=6 ∨ finrank F K=10)
    (dim : finrank F P=4) (small : finrank F W≤4)
    (products : ∀ a∈Q,∀ x∈P,a*x∈W) : finrank F Q≤2 := by
  by_contra! many
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  let L := SmallFieldProducts.scale P W a (products a aq)
  have inj : Function.Injective L := SmallFieldProducts.scale_inj P W an (products a aq)
  have size := LinearMap.finrank_le_finrank_of_injective inj
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F P=finrank F W)).mp inj
  have fixed (b : K) (bq : b∈Q) : (a⁻¹*b)∈FrobeniusReadRatios.fixed K 2 := by
    by_cases bn : b=0
    · rw [bn,mul_zero]; exact Submodule.zero_mem _
    have cube := fixed_four degree dim (div_ne_zero bn an) (w:=b/a) (by
      intro x hx
      obtain ⟨y,hy⟩ := onto ⟨b*x,products b bq x hx⟩
      have ay : a*y.val=b*x := congrArg Subtype.val hy
      have rep : b/a*x=y.val := by field_simp; linear_combination -ay
      rw [rep]; exact y.property)
    change (a⁻¹*b)^4=a⁻¹*b
    rw [mul_comm,←div_eq_mul_inv,pow_succ,cube,one_mul]
  let Z := FrobeniusReadRatios.fixed K 2
  let scale := SmallFieldProducts.scale Q Z a⁻¹ fixed
  have bounded := LinearMap.finrank_le_finrank_of_injective (show Function.Injective scale from
    SmallFieldProducts.scale_inj Q Z (inv_ne_zero an) fixed)
  exact (Nat.not_lt_of_ge (bounded.trans (FrobeniusReadRatios.dim_fixed (K:=K) 2 (by decide)))) many

theorem separate {k : ℕ} (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (Q : V k→ₗ[F] K) (M : K→ₗ[F] V k) (qi : Q (unit i)≠0) (qj : Q (unit j)≠0)
    (degree : finrank F K=10) (high : 7≤finrank F (range Q)) (low : finrank F (ker M)≤4)
    (cross : ∀ u∈space p,∀ v∈space (fun t => ¬p t),M (Q u*Q v)=0) : False := by
  let U := (space p).map Q
  let V' := (space fun t => ¬p t).map Q
  have iu : Q (unit i)∈U := ⟨unit i,SmallFieldGroup.unit_mem pi,rfl⟩
  have jv : Q (unit j)∈V' := ⟨unit j,SmallFieldGroup.unit_mem nj,rfl⟩
  have prod (u) (hu : u∈U) (v) (hv : v∈V') : u*v∈ker M := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact cross x hx y hy
  have flip (v) (hv : v∈V') (u) (hu : u∈U) : v*u∈ker M := mul_comm u v ▸ prod u hu v hv
  have maxU := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj U (ker M) qj (flip _ jv))
  have maxV := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj V' (ker M) qi (prod _ iu))
  have sum : finrank F (range Q)≤finrank F U+finrank F V' := SplitSexticGroup.rank_cover p Q
  by_cases full : finrank F U=4
  · have one := four_side U V' (ker M) (Or.inr degree) full low flip
    omega
  · have one := four_side V' U (ker M) (Or.inr degree) (by omega) low prod
    omega

#print axioms separate
end
end DecicGroup

import QuarticGroupBudget

namespace ThinProductPlanes
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

private theorem included (U T W : Submodule F K) {c : K} (nz : c≠0)
    (fills : finrank F W≤finrank F U) (fu : ∀ x∈U,c*x∈W) (ft : ∀ x∈T,c*x∈W) : T≤U := by
  let L := SmallFieldProducts.scale U W c fu
  have inj : Function.Injective L := SmallFieldProducts.scale_inj U W nz fu
  have eq := Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) fills
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  intro x hx
  obtain ⟨y,ey⟩ := onto ⟨c*x,ft x hx⟩
  have same : y.val=x := mul_left_cancel₀ nz (congrArg Subtype.val ey)
  exact same ▸ y.property

/-- If two groups span decoder-kernel dimension and a third is active,
all three groups lie in the same subspace. -/
theorem collapse (A B C W : Submodule F K) (wa : finrank F W≤finrank F A) (wb : finrank F W≤finrank F B)
    (aNZ : A≠⊥) (cNZ : C≠⊥)
    (ab : ∀ a∈A,∀ b∈B,a*b∈W) (ac : ∀ a∈A,∀ c∈C,a*c∈W) (bc : ∀ b∈B,∀ c∈C,b*c∈W) :
    A=B ∧ C≤A := by
  obtain ⟨c,hc,cn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot cNZ
  have ca (a) (ha : a∈A) : c*a∈W := mul_comm a c ▸ ac a ha c hc
  have cb (b) (hb : b∈B) : c*b∈W := mul_comm b c ▸ bc b hb c hc
  have eq := le_antisymm (included B A W cn wb cb ca) (included A B W cn wa ca cb)
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aNZ
  refine ⟨eq,included A C W an wa (fun x hx => ab a ha x (eq ▸ hx)) (ac a ha)⟩

#print axioms collapse
end
end ThinProductPlanes

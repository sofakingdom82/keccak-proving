import SubalgebraRoots51
import StrongEvidence51

namespace RegularGroups51
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

private theorem unit_mem {U : Submodule F (K×H)} (h : Regular U) : ∃ u : (K×H)ˣ,(u:K×H)∈U := by
  obtain ⟨x,hx,nx,ny⟩ := h
  let u : (K×H)ˣ := ⟨x,(x.1⁻¹,x.2⁻¹),Prod.ext (mul_inv_cancel₀ nx) (mul_inv_cancel₀ ny),
    Prod.ext (inv_mul_cancel₀ nx) (inv_mul_cancel₀ ny)⟩
  exact ⟨u,hx⟩

/-- When another group is regular, a regular group can add at most two
channels to its septic field. -/
theorem price {a b : ℕ} (p : StrongEvidence51.Strong K H W a b)
    (widths : (a=2 ∧ b=4) ∨ (a=3 ∧ b=3)) (dk : finrank F K=2*a) (dh : finrank F H=2*b)
    {i j : Fin 3} (ne : i≠j) (ri : Regular (p.T i)) (rj : Regular (p.T j)) : p.fee i≤2 := by
  let U := p.T i
  let V := rest p.T i
  let Z := ker (p.D.coprod p.M)
  obtain ⟨u,hu⟩ := unit_mem ri
  obtain ⟨v,hv⟩ := unit_mem (reg_mono (other p.T ne.symm) rj)
  have cr := part_cross p.T p.D p.M p.cross i
  have sum := p.joint.trans (size p.T i)
  change a+b+2≤finrank F U+finrank F V at sum
  have thin := p.thin
  change finrank F Z≤a+b-1 at thin
  have k := p.dk; have h := p.dh
  have terminal (d : finrank F Z=5) : finrank F (ProductStabilizer51.stabilizer Z)≤2 :=
    (ProductStabilizer51.five p.D p.M (by omega) (by omega) Z le_rfl d).trans (by decide)
  obtain ⟨S,dim,first,_,inside⟩ := ProductTransform51.subalgebra U V Z u v hu hv (by omega) (by omega) terminal cr
  have root := SubalgebraRoots51.root p.D p.M S dim (u*v) inside (by omega)
  exact p.scaled i S dim root u first

/-- The quartic-octic even pair cannot supply the critical packing. -/
theorem quartic (p : StrongEvidence51.Strong K H W 2 4) (dk : finrank F K=4) (dh : finrank F H=8) : False := by
  obtain ⟨i,j,ne,ri,rj⟩ := OcticAxes51.two_regular (Or.inr rfl) dh p.toData
  have cap (t : Fin 3) : p.fee t≤2 := by
    by_cases rt : Regular (p.T t)
    · by_cases eq : t=i
      · subst t; exact price p (Or.inl ⟨rfl,rfl⟩) dk dh ne ri rj
      · exact price p (Or.inl ⟨rfl,rfl⟩) dk dh eq rt ri
    · have diff : t≠i := fun e => rt (e ▸ ri)
      have dead := OcticAxes51.singular_zero (Or.inr rfl) dh p.toData diff ri rt
      have rank := p.rank t; rw [dead,finrank_bot] at rank; omega
  have total := p.total
  rw [Fin.sum_univ_three] at total
  have := cap 0; have := cap 1; have := cap 2
  omega

#print axioms quartic
end
end RegularGroups51

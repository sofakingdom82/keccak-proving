import OcticAxes51

namespace OcticSplit51
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

theorem losses (U V : Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0) :
    (finrank F (first U)<finrank F U → finrank F (second V)≤finrank F (ker M)) ∧
    (finrank F (second U)<finrank F U → finrank F (first V)≤finrank F (ker D)) := by
  constructor
  · intro h; obtain ⟨x,hx,nz,z⟩ := loss_snd h
    exact singular_snd U V D M cross hx nz z
  · intro h; obtain ⟨x,hx,nz,z⟩ := loss h
    exact singular U V D M cross hx nz z

/-- A quadratic field and an octic field cannot provide the shared
components of the three septic groups at the critical channel count. -/
theorem quadratic (firstDeg : finrank F K=2) (deg : finrank F H=8)
    (p : FiveEvidence50.Data K H W 1 4) : False := by
  obtain ⟨i,j,ne,ri,rj⟩ := OcticAxes51.two_regular (Or.inl rfl) deg p
  let U := p.T i
  let V := rest p.T i
  have rv : Regular V := reg_mono (other p.T ne.symm) rj
  have cr := part_cross p.T p.D p.M p.cross i
  have flip := reverse_cross U V p.D p.M cr
  have bu := regular_bounds U V p.D p.M cr rv
  have bv := regular_bounds V U p.D p.M flip ri
  have ou := losses U V p.D p.M cr
  have ov := losses V U p.D p.M flip
  have total := p.joint.trans (size p.T i)
  change 7≤finrank F U+finrank F V at total
  have dk := p.dk; have dh := p.dh; have thin := p.thin
  have fu := Submodule.finrank_le (first U)
  have fv := Submodule.finrank_le (first V)
  omega

#print axioms quadratic
end
end OcticSplit51

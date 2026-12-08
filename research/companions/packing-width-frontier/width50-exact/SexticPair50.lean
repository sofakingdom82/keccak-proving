import FiveEvidence50
import DecicGroup

namespace SexticPair50
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (D : K→ₗ[F] W) (M : H→ₗ[F] W)

private theorem loss_bounds (U V : Submodule F (K×H))
    (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0) :
    (finrank F (first U)<finrank F U → finrank F (second V)≤finrank F (ker M)) ∧
    (finrank F (second U)<finrank F U → finrank F (first V)≤finrank F (ker D)) := by
  constructor
  · intro h; obtain ⟨x,hx,nz,z⟩ := loss_snd h
    exact singular_snd U V D M cross hx nz z
  · intro h; obtain ⟨x,hx,nz,z⟩ := loss h
    exact singular U V D M cross hx nz z

private theorem four (U V : Submodule F (K×H)) (deg : finrank F H=6)
    (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0)
    (thin : finrank F (ker (D.coprod M))≤4) (dk : finrank F (ker D)≤1) (dh : finrank F (ker M)≤2)
    (liveU : Regular U) (liveV : Regular V) (four : finrank F U=4) (three : 3≤finrank F V) : False := by
  let Z := ker (D.coprod M)
  have flip := reverse_cross U V D M cross
  have bu := regular_bounds U V D M cross liveV
  have bv := regular_bounds V U D M flip liveU
  have ou := loss_bounds D M U V cross
  have ov := loss_bounds D M V U flip
  have fu : finrank F (first U)≤finrank F U := Submodule.finrank_map_le _ _
  have su : finrank F (second U)≤finrank F U := Submodule.finrank_map_le _ _
  have fv : finrank F (first V)≤finrank F V := Submodule.finrank_map_le _ _
  have sv : finrank F (second V)≤finrank F V := Submodule.finrank_map_le _ _
  have du : finrank F (second U)=4 := by omega
  have dv : 3≤finrank F (second V) := by omega
  have wz := (Submodule.finrank_map_le (LinearMap.snd F K H) Z).trans thin
  have cap := DecicGroup.four_side (second U) (second V) (second Z) (Or.inl deg) du wz (by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨y*x,flip y hy x hx,rfl⟩)
  omega

theorem exclusive {a : ℕ} (small : a=1 ∨ a=2) (firstDeg : finrank F K=2*a) (deg : finrank F H=6)
    (p : FiveEvidence50.Data K H W a 3) {i j : Fin 3} (ne : i≠j) (ri : Regular (p.T i)) (rj : Regular (p.T j)) : False := by
  let U := p.T i
  let V := rest p.T i
  have vi : Regular V := reg_mono (other p.T ne.symm) rj
  have cross := part_cross p.T p.D p.M p.cross i
  have flip := reverse_cross U V p.D p.M cross
  have bu := regular_bounds U V p.D p.M cross vi
  have bv := regular_bounds V U p.D p.M flip ri
  have ou := loss_bounds p.D p.M U V cross
  have ov := loss_bounds p.D p.M V U flip
  have total : a+3+2≤finrank F U+finrank F V := p.joint.trans (size p.T i)
  have dk := p.dk
  have dh := p.dh
  have thin := p.thin
  have fu := Submodule.finrank_le (first U)
  have fv := Submodule.finrank_le (first V)
  rcases small with h|h
  · omega
  · by_cases u : finrank F U=4
    · exact four p.D p.M U V deg cross (by omega) (by omega) (by omega) ri vi u (by omega)
    · exact four p.D p.M V U deg flip (by omega) (by omega) (by omega) vi ri (by omega) (by omega)

#print axioms exclusive
end
end SexticPair50

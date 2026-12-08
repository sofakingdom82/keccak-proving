import TwoAxisRanks

namespace TwoAxisPartitions
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

def OnlyFirst (U : Submodule F (K×H)) := ∀ x∈U,x.2=0
def OnlySecond (U : Submodule F (K×H)) := ∀ x∈U,x.1=0

theorem axes (U : Submodule F (K×H)) (h : ¬Regular U) : OnlyFirst U ∨ OnlySecond U := by
  classical
  by_contra! neither
  obtain ⟨x,hx,xh⟩ := show ∃ x∈U,x.2≠0 by simpa [OnlyFirst] using neither.1
  obtain ⟨y,hy,yk⟩ := show ∃ y∈U,y.1≠0 by simpa [OnlySecond] using neither.2
  have xk : x.1=0 := by by_contra nz; exact h ⟨x,hx,nz,xh⟩
  have yh : y.2=0 := by by_contra nz; exact h ⟨y,hy,yk,nz⟩
  exact h ⟨x+y,U.add_mem hx hy,by simpa [xk] using yk,by simpa [yh] using xh⟩

theorem zero_or_first (U : Submodule F (K×H)) (h : OnlyFirst U) (positive : U≠⊥) :
    ∃ x∈U,x.1≠0 ∧ x.2=0 := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot positive
  exact ⟨x,hx,fun z => nz (Prod.ext z (h x hx)),h x hx⟩

theorem zero_or_second (U : Submodule F (K×H)) (h : OnlySecond U) (positive : U≠⊥) :
    ∃ x∈U,x.2≠0 ∧ x.1=0 := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot positive
  exact ⟨x,hx,fun z => nz (Prod.ext (h x hx) z),h x hx⟩

variable (U V : Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
variable (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0)

theorem reverse_cross (h : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0) :
    ∀ y∈V,∀ x∈U,D (y.1*x.1)+M (y.2*x.2)=0 := fun y hy x hx => by simpa [mul_comm] using h x hx y hy

include cross in
/-- A group whose image lies on one axis cannot coexist with a regular
vector in its complement when both field projection ranks exceed half-degree. -/
theorem axis_empty {a b : ℕ} (sa : a≤2) (sb : b≤2)
    (dk : finrank F (ker D)<a) (dh : finrank F (ker M)<b)
    (hiK : a<finrank F (first U)+finrank F (first V))
    (hiH : b<finrank F (second U)+finrank F (second V))
    (regular : Regular V) (sing : ¬Regular U) : U=⊥ := by
  by_contra pos
  have bounds := regular_bounds U V D M cross regular
  obtain fst|snd := axes U sing
  · obtain ⟨x,hx,nz,z⟩ := zero_or_first U fst pos
    have upper := singular U V D M cross hx nz z
    have eq : second U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (fst x hx))
    rw [eq,finrank_bot] at bounds
    have small := Submodule.finrank_map_le (LinearMap.fst F K H) U
    change finrank F (first U)≤finrank F U at small
    omega
  · obtain ⟨x,hx,nz,z⟩ := zero_or_second U snd pos
    have upper := singular_snd U V D M cross hx nz z
    have eq : first U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (snd x hx))
    rw [eq,finrank_bot] at bounds
    have small := Submodule.finrank_map_le (LinearMap.snd F K H) U
    change finrank F (second U)≤finrank F U at small
    omega

private theorem second_pos (U : Submodule F (K×H)) (live : Regular U) : second U≠⊥ := by
  obtain ⟨x,hx,_,nz⟩ := live
  intro eq
  exact nz ((Submodule.mem_bot F).mp (eq ▸ (show x.2∈second U from ⟨x,hx,rfl⟩)))

include cross in
/-- For two quartics, crossing products between two groups with regular
vectors cannot carry a combined encoder rank of five. -/
theorem quartic (deg : finrank F H=4) (thin : finrank F (ker (D.coprod M))≤3)
    (dk : finrank F (ker D)≤1) (dh : finrank F (ker M)≤1)
    (hi : 5≤finrank F U+finrank F V) (u : Regular U) (v : Regular V) : False := by
  let Z := ker (D.coprod M)
  have flip := reverse_cross U V D M cross
  have bu := regular_bounds U V D M cross v
  have bv := regular_bounds V U D M flip u
  have off {P Q : Submodule F (K×H)} (pq : ∀ x∈P,∀ y∈Q,D (x.1*y.1)+M (x.2*y.2)=0) :
      (finrank F (first P)<finrank F P → finrank F (second Q)≤1) ∧
      (finrank F (second P)<finrank F P → finrank F (first Q)≤1) := by
    constructor
    · intro h; obtain ⟨x,hx,nz,z⟩ := loss_snd h
      exact (singular_snd P Q D M pq hx nz z).trans dh
    · intro h; obtain ⟨x,hx,nz,z⟩ := loss h
      exact (singular P Q D M pq hx nz z).trans dk
  have ou := off cross
  have ov := off flip
  have wz : finrank F (second Z)≤3 := (Submodule.finrank_map_le (LinearMap.snd F K H) Z).trans thin
  have cap := SmallFieldProducts.limit (second U) (second V) (second Z) (Or.inl deg)
    (second_pos U u) (second_pos V v) wz (by
      rintro _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
      exact ⟨y*x,flip y hy x hx,rfl⟩)
  omega

#print axioms quartic
end
end TwoAxisPartitions

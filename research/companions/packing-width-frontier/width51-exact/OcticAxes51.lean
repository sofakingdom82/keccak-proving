import SmallProductTransform
import SexticPair50

namespace OcticAxes51
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

theorem small_product (U V Z : Submodule F H) (deg : finrank F H=8)
    (low : finrank F Z≤3) (hu : U≠⊥) (hv : V≠⊥) (prod : ∀ x∈U,∀ y∈V,x*y∈Z) :
    finrank F U+finrank F V≤4 := by
  obtain ⟨u,um,un⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨v,vm,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  have flip (y) (hy : y∈V) (x) (hx : x∈U) : y*x∈Z := mul_comm x y ▸ prod x hx y hy
  have du := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj U Z vn (flip _ vm))
  have dv := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj V Z un (prod _ um))
  by_cases three : finrank F U=3
  · have one := SmallProductTransform.full_side U V Z (by rw [three,deg]; decide) (by omega) flip
    omega
  by_cases threeV : finrank F V=3
  · have one := SmallProductTransform.full_side V U Z (by rw [threeV,deg]; decide) (by omega) prod
    omega
  omega

variable {a : ℕ} (small : a=1 ∨ a=2) (deg : finrank F H=8) (p : FiveEvidence50.Data K H W a 4)
omit [FiniteDimensional F K] [FiniteDimensional F H] in
private theorem first_zero {U : Submodule F (K×H)} (h : OnlySecond U) : first U=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.mem_bot F).mpr (h x hx)


omit [FiniteDimensional F K] [FiniteDimensional F H] in
private theorem mix (U V : Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0) (zero : OnlySecond U) :
    ∀ x∈second U,∀ y∈second V,x*y∈ker M := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  simpa [zero x hx] using cross x hx y hy

omit [FiniteDimensional F K] [FiniteDimensional F H] in
private theorem live_second {U : Submodule F (K×H)} {x : K×H} (hx : x∈U) (nz : x.2≠0) : second U≠⊥ := by
  intro dead
  have mem : x.2∈second U := ⟨x,hx,rfl⟩
  exact nz ((Submodule.mem_bot F).mp (dead ▸ mem))

include small deg in
theorem singular_zero {i j : Fin 3} (ne : i≠j) (reg : Regular (p.T j)) (sing : ¬Regular (p.T i)) : p.T i=⊥ := by
  by_contra live
  let U := p.T i
  let V := rest p.T i
  have rv : Regular V := reg_mono (other p.T ne.symm) reg
  have cross := part_cross p.T p.D p.M p.cross i
  have bounds := regular_bounds U V p.D p.M cross rv
  have dk := p.dk
  have dh := p.dh
  rcases axes U sing with fst|snd
  · obtain ⟨x,hx,nz,z⟩ := zero_or_first U fst live
    have upper := singular U V p.D p.M cross hx nz z
    have eq : second U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (fst x hx))
    rw [eq,finrank_bot] at bounds
    have hi : a<finrank F (first U)+finrank F (first V) := p.firstHigh.trans_le (size_first p.T i)
    have mono : finrank F (first U)≤finrank F U := Submodule.finrank_map_le _ _
    omega
  · obtain ⟨x,hx,nx,_⟩ := zero_or_second U snd live
    obtain ⟨y,hy,_,ny⟩ := rv
    have s := small_product (second U) (second V) (ker p.M) deg (by omega)
      (live_second hx nx) (live_second hy ny) (mix U V p.D p.M cross snd)
    have h := p.secondHigh.trans_le (size_second p.T i)
    change 4<finrank F (second U)+finrank F (second V) at h
    omega

include small deg in
theorem all_axes (sing : ∀ i,¬Regular (p.T i)) : False := by
  classical
  have dk := p.dk
  have dh := p.dh
  have firstPair (i j : Fin 3) (ne : i≠j) (ui : OnlyFirst (p.T i)) (uj : OnlyFirst (p.T j)) :
      p.fee i+p.fee j≤a := by
    have ri := p.rank i; have rj := p.rank j
    by_cases zi : p.T i=⊥
    · rw [zi,finrank_bot] at ri; have := (p.axis j).1 uj; omega
    by_cases zj : p.T j=⊥
    · rw [zj,finrank_bot] at rj; have := (p.axis i).1 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_first (p.T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_first (p.T j) uj zj
    have bi := singular _ _ p.D p.M (p.cross j i ne.symm) hy ny zy
    have bj := singular _ _ p.D p.M (p.cross i j ne) hx nx zx
    rw [SingularImagePrices.first_eq ui] at bi; rw [SingularImagePrices.first_eq uj] at bj; omega
  have secondPair (i j : Fin 3) (ne : i≠j) (ui : OnlySecond (p.T i)) (uj : OnlySecond (p.T j)) :
      p.fee i+p.fee j≤4 := by
    have ri := p.rank i; have rj := p.rank j
    by_cases zi : p.T i=⊥
    · rw [zi,finrank_bot] at ri; have := (p.axis j).2 uj; omega
    by_cases zj : p.T j=⊥
    · rw [zj,finrank_bot] at rj; have := (p.axis i).2 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_second (p.T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_second (p.T j) uj zj
    have lim := small_product (second (p.T i)) (second (p.T j)) (ker p.M) deg (by omega)
      (live_second hx nx) (live_second hy ny) (mix _ _ p.D p.M (p.cross i j ne) ui)
    rw [SingularImagePrices.second_eq ui,SingularImagePrices.second_eq uj] at lim
    omega
  have total := p.total
  rw [Fin.sum_univ_three] at total
  have a0 := p.axis 0; have a1 := p.axis 1; have a2 := p.axis 2
  have p01 := firstPair 0 1 (by decide); have p02 := firstPair 0 2 (by decide); have p12 := firstPair 1 2 (by decide)
  have q01 := secondPair 0 1 (by decide); have q02 := secondPair 0 2 (by decide); have q12 := secondPair 1 2 (by decide)
  rcases axes (p.T 0) (sing 0) with h0|h0 <;> rcases axes (p.T 1) (sing 1) with h1|h1 <;>
    rcases axes (p.T 2) (sing 2) with h2|h2
  · have := p01 h0 h1; have := p02 h0 h2; have := p12 h1 h2; omega
  · have := p01 h0 h1; have := a2.2 h2; omega
  · have := p02 h0 h2; have := a1.2 h1; omega
  · have := q12 h1 h2; have := a0.1 h0; omega
  · have := p12 h1 h2; have := a0.2 h0; omega
  · have := q02 h0 h2; have := a1.1 h1; omega
  · have := q01 h0 h1; have := a2.1 h2; omega
  · have h := p.firstHigh
    change a<finrank F (((p.T 0⊔p.T 1)⊔p.T 2 : Submodule F (K×H)).map (LinearMap.fst F K H)) at h
    rw [Submodule.map_sup,Submodule.map_sup,show (p.T 0).map (LinearMap.fst F K H)=⊥ from first_zero h0,
      show (p.T 1).map (LinearMap.fst F K H)=⊥ from first_zero h1,
      show (p.T 2).map (LinearMap.fst F K H)=⊥ from first_zero h2,sup_idem,sup_idem,finrank_bot] at h
    omega


include small deg in
/-- With an octic component and a quadratic or quartic component, at least
two different groups must have nonzero projections on both fields. -/
theorem two_regular : ∃ i j : Fin 3,i≠j ∧ Regular (p.T i) ∧ Regular (p.T j) := by
  classical
  by_contra! none
  by_cases live : ∃ i,Regular (p.T i)
  · obtain ⟨i,hi⟩ := live
    have others (j : Fin 3) (ne : j≠i) : p.fee j=0 := by
      have zero := singular_zero small deg p ne hi (none i j ne.symm hi)
      have r := p.rank j; rw [zero,finrank_bot] at r; omega
    have total := p.total
    rw [Finset.sum_eq_single i (fun j _ h => others j h) (by simp)] at total
    have cap := p.cap i
    omega
  · exact all_axes small deg p (fun i r => live ⟨i,r⟩)

#print axioms two_regular
end
end OcticAxes51

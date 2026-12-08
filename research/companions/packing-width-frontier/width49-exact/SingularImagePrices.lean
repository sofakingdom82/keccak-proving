import ThreeImagePartitions

namespace SingularImagePrices
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (T : Fin 3→Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (cross : ∀ i j : Fin 3,i≠j → ∀ x∈T i,∀ y∈T j,D (x.1*y.1)+M (x.2*y.2)=0)

theorem first_eq {U : Submodule F (K×H)} (only : OnlyFirst U) : finrank F (first U)=finrank F U := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  by_contra! h
  obtain ⟨x,hx,nz,_⟩ := loss_snd h
  exact nz (only x hx)

theorem second_eq {U : Submodule F (K×H)} (only : OnlySecond U) : finrank F (second U)=finrank F U := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  by_contra! h
  obtain ⟨x,hx,nz,_⟩ := loss h
  exact nz (only x hx)

include cross in
theorem bound {a b : ℕ} (sa : a≤2) (sb : b≤2) (dk : finrank F (ker D)<a) (dh : finrank F (ker M)<b)
    (fee : Fin 3→ℕ) (rank : ∀ i,fee i≤finrank F (T i))
    (axis : ∀ i,(OnlyFirst (T i) → fee i≤a) ∧ (OnlySecond (T i) → fee i≤b))
    (sing : ∀ i,¬Regular (T i)) : (∑ i,fee i)≤a+b+1 := by
  classical
  have firstPair (i j : Fin 3) (ne : i≠j) (ui : OnlyFirst (T i)) (uj : OnlyFirst (T j)) :
      fee i+fee j≤a := by
    have ri := rank i; have rj := rank j
    by_cases zi : T i=⊥
    · rw [zi,finrank_bot] at ri; have := (axis j).1 uj; omega
    by_cases zj : T j=⊥
    · rw [zj,finrank_bot] at rj; have := (axis i).1 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_first (T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_first (T j) uj zj
    have bi := singular _ _ D M (cross j i ne.symm) hy ny zy
    have bj := singular _ _ D M (cross i j ne) hx nx zx
    rw [first_eq ui] at bi; rw [first_eq uj] at bj; omega
  have secondPair (i j : Fin 3) (ne : i≠j) (ui : OnlySecond (T i)) (uj : OnlySecond (T j)) :
      fee i+fee j≤b := by
    have ri := rank i; have rj := rank j
    by_cases zi : T i=⊥
    · rw [zi,finrank_bot] at ri; have := (axis j).2 uj; omega
    by_cases zj : T j=⊥
    · rw [zj,finrank_bot] at rj; have := (axis i).2 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_second (T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_second (T j) uj zj
    have bi := singular_snd _ _ D M (cross j i ne.symm) hy ny zy
    have bj := singular_snd _ _ D M (cross i j ne) hx nx zx
    rw [second_eq ui] at bi; rw [second_eq uj] at bj; omega
  rw [Fin.sum_univ_three]
  have a0 := axis 0; have a1 := axis 1; have a2 := axis 2
  have p01 := firstPair 0 1 (by decide); have p02 := firstPair 0 2 (by decide); have p12 := firstPair 1 2 (by decide)
  have q01 := secondPair 0 1 (by decide); have q02 := secondPair 0 2 (by decide); have q12 := secondPair 1 2 (by decide)
  rcases axes (T 0) (sing 0) with h0|h0 <;> rcases axes (T 1) (sing 1) with h1|h1 <;>
    rcases axes (T 2) (sing 2) with h2|h2
  · have := p01 h0 h1; have := p02 h0 h2; have := p12 h1 h2; omega
  · have := p01 h0 h1; have := a2.2 h2; omega
  · have := p02 h0 h2; have := a1.2 h1; omega
  · have := q12 h1 h2; have := a0.1 h0; omega
  · have := p12 h1 h2; have := a0.2 h0; omega
  · have := q02 h0 h2; have := a1.1 h1; omega
  · have := q01 h0 h1; have := a2.1 h2; omega
  · have := q01 h0 h1; have := q02 h0 h2; have := q12 h1 h2; omega

#print axioms bound
end
end SingularImagePrices

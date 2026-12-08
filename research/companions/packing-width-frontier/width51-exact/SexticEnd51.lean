import SexticAxes51
import RegularGroups51

namespace SexticEnd51
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (p : StrongEvidence51.Strong K H W 3 3)
theorem all_axes (sing : ∀ i,¬Regular (p.T i)) : False := by
  classical
  have dk := p.dk
  have dh := p.dh
  have firstPair (i j : Fin 3) (ne : i≠j) (ui : OnlyFirst (p.T i)) (uj : OnlyFirst (p.T j)) :
      p.fee i+p.fee j≤4 := by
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
    have bi := singular_snd _ _ p.D p.M (p.cross j i ne.symm) hy ny zy
    have bj := singular_snd _ _ p.D p.M (p.cross i j ne) hx nx zx
    rw [SingularImagePrices.second_eq ui] at bi; rw [SingularImagePrices.second_eq uj] at bj; omega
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
  · have := q01 h0 h1; have := q02 h0 h2; have := q12 h1 h2; omega

include p in
theorem exclude (dk : finrank F K=6) (dh : finrank F H=6) : False := by
  classical
  by_cases active : ∃ r,Regular (p.T r)
  · obtain ⟨r,rr⟩ := active
    have total := p.total
    rw [Fin.sum_univ_three] at total
    have singularPrice (i : Fin 3) (si : ¬Regular (p.T i)) : p.fee i≤1 := by
      by_cases dead : p.T i=⊥
      · have h := p.rank i; rw [dead,finrank_bot] at h; omega
      · exact (SexticAxes51.constrained p (show i≠r from fun eq => si (eq ▸ rr)) rr si dead).1
    by_cases another : ∃ j,j≠r ∧ Regular (p.T j)
    · obtain ⟨j,jr,rj⟩ := another
      have bound (i : Fin 3) : p.fee i≤2 := by
        by_cases ri : Regular (p.T i)
        · by_cases ir : i=r
          · subst i; exact RegularGroups51.price p (Or.inr ⟨rfl,rfl⟩) dk dh jr.symm rr rj
          · exact RegularGroups51.price p (Or.inr ⟨rfl,rfl⟩) dk dh ir ri rr
        · have := singularPrice i ri; omega
      have := bound 0; have := bound 1; have := bound 2; omega
    · have bound (i j : Fin 3) (ij : i≠j) (ir : i≠r) (jr : j≠r) : p.fee r+p.fee i+p.fee j≤7 := by
        have si : ¬Regular (p.T i) := fun h => another ⟨i,ir,h⟩
        have sj : ¬Regular (p.T j) := fun h => another ⟨j,jr,h⟩
        have bi := singularPrice i si; have bj := singularPrice j sj
        have br := p.cap r
        by_cases zi : p.T i=⊥
        · have h := p.rank i; rw [zi,finrank_bot] at h; omega
        by_cases zj : p.T j=⊥
        · have h := p.rank j; rw [zj,finrank_bot] at h; omega
        have := SexticAxes51.two_singular p ij ir jr rr si sj zi zj
        omega
      fin_cases r
      · have h : p.fee 0+p.fee 1+p.fee 2≤7 := bound 1 2 (by decide) (by decide) (by decide); omega
      · have h : p.fee 1+p.fee 0+p.fee 2≤7 := bound 0 2 (by decide) (by decide) (by decide); omega
      · have h : p.fee 2+p.fee 0+p.fee 1≤7 := bound 0 1 (by decide) (by decide) (by decide); omega
  · exact all_axes p (fun i hi => active ⟨i,hi⟩)

#print axioms exclude
end
end SexticEnd51

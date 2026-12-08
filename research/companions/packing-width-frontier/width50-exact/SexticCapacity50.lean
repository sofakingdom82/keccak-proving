import SexticSingular50

namespace SexticCapacity50
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

theorem exclude {a : ℕ} (small : a=1 ∨ a=2) (firstDeg : finrank F K=2*a) (deg : finrank F H=6)
    (p : FiveEvidence50.Data K H W a 3) : False := by
  classical
  by_cases has : ∃ r,Regular (p.T r)
  · obtain ⟨r,reg⟩ := has
    have allSing (i) (ir : i≠r) : ¬Regular (p.T i) :=
      fun ri => SexticPair50.exclusive small firstDeg deg p ir ri reg
    have fee (i) (ir : i≠r) : p.fee i≤1 := by
      by_cases z : p.T i=⊥
      · have eq := p.rank i; rw [z,finrank_bot] at eq; omega
      exact (SexticSingular50.singular_side small p ir reg (allSing i ir) z).1
    have zero (i j : Fin 3) (ij : i≠j) (ir : i≠r) (jr : j≠r) : p.fee i=0 ∨ p.fee j=0 := by
      by_contra! pos
      have z (t : Fin 3) (nz : p.fee t≠0) : p.T t≠⊥ := by
        intro dead; have h := p.rank t; rw [dead,finrank_bot] at h; omega
      exact SexticSingular50.at_most_one small p ij ir jr reg (allSing i ir) (allSing j jr) (z i (by omega)) (z j (by omega))
    have lim := p.cap r
    have total := p.total
    rw [Fin.sum_univ_three] at total
    fin_cases r
    · change p.fee 0≤a+3 at lim
      have := fee 1 (by decide); have := fee 2 (by decide); have := zero 1 2 (by decide) (by decide) (by decide); omega
    · change p.fee 1≤a+3 at lim
      have := fee 0 (by decide); have := fee 2 (by decide); have := zero 0 2 (by decide) (by decide) (by decide); omega
    · change p.fee 2≤a+3 at lim
      have := fee 0 (by decide); have := fee 1 (by decide); have := zero 0 1 (by decide) (by decide) (by decide); omega
  · exact SexticSingular50.all_axes small p (fun i hi => has ⟨i,hi⟩)

#print axioms exclude
end
end SexticCapacity50

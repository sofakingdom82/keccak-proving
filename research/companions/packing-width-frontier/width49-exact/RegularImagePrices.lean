import SingularImagePrices

namespace RegularImagePrices
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (T : Fin 3→Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (cross : ∀ i j : Fin 3,i≠j → ∀ x∈T i,∀ y∈T j,D (x.1*y.1)+M (x.2*y.2)=0)

include cross in
theorem bound {a : ℕ} (small : a=1 ∨ a=2) (quart : finrank F H=4)
    (dk : finrank F (ker D)<a) (dh : finrank F (ker M)<2) (thin : finrank F (ker (D.coprod M))≤a+1)
    (hi : a+2<finrank F (ThreeImagePartitions.all T))
    (hiK : a<finrank F (first (ThreeImagePartitions.all T))) (hiH : 2<finrank F (second (ThreeImagePartitions.all T)))
    (fee : Fin 3→ℕ) (rank : ∀ i,fee i≤finrank F (T i)) (caps : ∀ i,fee i≤a+2)
    (existsReg : ∃ i,Regular (T i)) : (∑ i,fee i)≤a+3 := by
  classical
  have split := part_cross T D M cross
  have empty (i j : Fin 3) (ne : i≠j) (ri : Regular (T i)) (sj : ¬Regular (T j)) : fee j=0 := by
    have live := reg_mono (other T ne) ri
    have eq := axis_empty (T j) (rest T j) D M (split j) (a:=a) (b:=2) (by omega) (by decide) dk dh
      (hiK.trans_le (size_first T j)) (hiH.trans_le (size_second T j)) live sj
    have r := rank j; rw [eq,finrank_bot] at r; omega
  have paired (i j : Fin 3) (ne : i≠j) (ri : Regular (T i)) (rj : Regular (T j)) :
      a=1 ∧ finrank F (T i)=2 ∧ finrank F (rest T i)=2 := by
    have live := reg_mono (other T ne.symm) rj
    have sz := hi.trans_le (size T i)
    have bu := regular_bounds (T i) (rest T i) D M (split i) live
    have bv := regular_bounds (rest T i) (T i) D M (reverse_cross _ _ D M (split i)) ri
    rcases small with one|two
    · exact ⟨one,by omega,by omega⟩
    · exact (quartic _ _ D M (split i) quart (by omega) (by omega) (by omega) (by omega) ri live).elim
  have noThree : ¬(Regular (T 0) ∧ Regular (T 1) ∧ Regular (T 2)) := by
    rintro ⟨r0,r1,r2⟩
    have p0 := paired 0 1 (by decide) r0 r1
    have p1 := paired 1 0 (by decide) r1 r0
    have p2 := paired 2 0 (by decide) r2 r0
    have e1 := Submodule.eq_of_le_of_finrank_eq (other T (by decide : (1 : Fin 3)≠0)) (p1.2.1.trans p0.2.2.symm)
    have e2 := Submodule.eq_of_le_of_finrank_eq (other T (by decide : (2 : Fin 3)≠0)) (p2.2.1.trans p0.2.2.symm)
    have e0 := Submodule.eq_of_le_of_finrank_eq (other T (by decide : (0 : Fin 3)≠1)) (p0.2.1.trans p1.2.2.symm)
    have e2' := Submodule.eq_of_le_of_finrank_eq (other T (by decide : (2 : Fin 3)≠1)) (p2.2.1.trans p1.2.2.symm)
    have total : ThreeImagePartitions.all T=T 2 := by
      rw [ThreeImagePartitions.all,e0.trans e2'.symm,e1.trans e2.symm,sup_idem,sup_idem]
    rw [total,p2.2.1] at hi; omega
  have pairFee (i j : Fin 3) (ne : i≠j) (ri : Regular (T i)) (rj : Regular (T j)) : a=1 ∧ fee i≤2 ∧ fee j≤2 := by
    have s := paired i j ne ri rj; have t := paired j i ne.symm rj ri
    have bi := rank i; have bj := rank j
    exact ⟨s.1,by omega,by omega⟩
  have some : Regular (T 0) ∨ Regular (T 1) ∨ Regular (T 2) := by
    obtain ⟨j,h⟩ := existsReg
    fin_cases j <;> tauto
  have p01 := pairFee 0 1 (by decide); have p02 := pairFee 0 2 (by decide); have p12 := pairFee 1 2 (by decide)
  have e01 := empty 0 1 (by decide); have e02 := empty 0 2 (by decide); have e12 := empty 1 2 (by decide)
  have e10 := empty 1 0 (by decide); have e20 := empty 2 0 (by decide); have e21 := empty 2 1 (by decide)
  have c0 := caps 0; have c1 := caps 1; have c2 := caps 2
  rw [Fin.sum_univ_three]
  by_cases h0 : Regular (T 0) <;> by_cases h1 : Regular (T 1) <;> by_cases h2 : Regular (T 2)
  · exact (noThree ⟨h0,h1,h2⟩).elim
  · obtain ⟨v,i,j⟩ := p01 h0 h1; have := e02 h0 h2; omega
  · obtain ⟨v,i,j⟩ := p02 h0 h2; have := e01 h0 h1; omega
  · have := e01 h0 h1; have := e02 h0 h2; omega
  · obtain ⟨v,i,j⟩ := p12 h1 h2; have := e10 h1 h0; omega
  · have := e10 h1 h0; have := e12 h1 h2; omega
  · have := e20 h2 h0; have := e21 h2 h1; omega
  · exact (some.elim h0 (fun h => h.elim h1 h2)).elim

#print axioms bound
end
end RegularImagePrices

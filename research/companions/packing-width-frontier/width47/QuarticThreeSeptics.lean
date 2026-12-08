import QuarticCriticalShare
import QuarticGroupBudget
import FieldSubsetCoordinates

namespace QuarticThreeSeptics
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FieldColumnSubsets FieldSubsetCoordinates
abbrev J := Fin 4
variable {K : J→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]

/-- Thirteen binary channels cannot be supported by a quartic field and three septic fields. -/
theorem exclude (fourDim : finrank F (K 0)=4) (seven : ∀ j : Fin 3,finrank F (K j.succ)=7)
    (single : ∀ j : Fin 3,¬PackA 4 (K j.succ))
    (root : ∃ t : K 0,t*t+t+1=0) : ¬PackA 13 (∀ j,K j) := by
  classical
  rintro ⟨U,B,law⟩
  let Q := K 0
  let A := (j : Fin 3)→K j.succ
  let E := (LinearMap.proj (0 : J)).comp U
  let P : V 13→ₗ[F] A := LinearMap.pi fun j => (LinearMap.proj j.succ).comp U
  let D := B.comp (LinearMap.single F K 0)
  let embed : A→ₗ[F] (∀ j,K j) := LinearMap.pi (Fin.cases 0 (fun j => LinearMap.proj j))
  let L := B.comp embed
  have recover (x y) : D (E x*E y)+L (P x*P y)=x*y := by
    change B _+B _=_
    rw [←map_add,←law]; congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [embed,E,P,Pi.mul_apply]
    · simp [embed,E,P,Pi.single_eq_of_ne (Fin.succ_ne_zero i),Pi.mul_apply]
      rfl
  have degA : finrank F A=21 := by
    change finrank F ((i : Fin 3)→K i.succ)=_
    simp [finrank_pi_fintype,seven]
  have size : finrank F (∀ i,K i)+1=2*13 := by
    rw [finrank_pi_fintype,Fin.sum_univ_succ,fourDim]
    simp [seven]
  have triple : ¬PackA 11 A := ThreeOddFields.exclude (K:=fun i => K i.succ) (fun _ => 3)
    seven single (by decide) (by decide)
  have bounds := FactorRankBounds.bounds E P D L recover (n:=10) triple
  have rankD := D.finrank_range_add_finrank_ker
  obtain ⟨t,rt⟩ := root
  have pair (j : Fin 3) : ¬PackA 6 (Q×K j.succ) := by
    intro pack
    have h := PrimeNormDescent.by_frame t rt (show finrank F (K j.succ)%2=1 by rw [seven])
      (fun W full => PrimeNormDescent.frame W (m:=2) (seven j) (by decide) (by rw [seven]; decide) full) pack
    rw [fourDim,seven] at h
    omega
  have no_all (a : Fin 13) : ¬∀ j,P (unit a) j≠0 := by
    intro all
    by_cases zero : E (unit a)=0
    · apply QuarticCriticalShare.misses E P D L recover fourDim degA triple a zero
      intro x y eq; funext j; exact mul_left_cancel₀ (all j) (congrFun eq j)
    · have full : ∀ j,U (unit a) j≠0 := Fin.cases zero all
      have stop := FieldProductColumns.bound U B law size a full
      simp [J] at stop
  have at_most (a : Fin 13) (j : Fin 3) (zero : P (unit a) j=0)
      (others : ∀ i,i≠j → P (unit a) i≠0) : False := by
    by_cases off : E (unit a)=0
    · let h := FieldSubsetCoordinates.two (K:=K) 0 j.succ (Fin.succ_ne_zero j).symm
      have dim := (linear h).finrank_eq
      rw [Module.finrank_prod,fourDim,seven] at dim
      have col : ∀ i : J,(i=0 ∨ i=j.succ) ↔ U (unit a) i=0 := by
        refine Fin.cases (by simp [show U (unit a) 0=0 from off]) (fun l => ?_)
        by_cases eq : l=j
        · subst l; simp [show U (unit a) j.succ=0 from zero]
        · simp [Fin.succ_ne_zero,eq,show U (unit a) l.succ≠0 from others l eq]
      exact pair j (ExceptionalResidues.via_equiv h (missing U B law size a _ col 5 (by omega)))
    · let h := FieldSubsetCoordinates.one (K:=K) j.succ
      have dim := (linear h).finrank_eq
      rw [seven] at dim
      have col : ∀ i : J,i=j.succ ↔ U (unit a) i=0 := by
        refine Fin.cases (by simp [(Fin.succ_ne_zero j).symm,show U (unit a) 0≠0 from off]) (fun l => ?_)
        by_cases eq : l=j
        · subst l; simp [show U (unit a) j.succ=0 from zero]
        · simp [eq,show U (unit a) l.succ≠0 from others l eq]
      exact single j (ExceptionalResidues.via_equiv h (missing U B law size a _ col 3 (by omega)))
  have pure (a : Fin 13) : ∃ j : Fin 3,∀ i,i≠j → P (unit a) i=0 := by
    let S := (Finset.univ : Finset (Fin 3)).filter fun i => P (unit a) i≠0
    obtain ⟨j,dead⟩ := not_forall.mp (no_all a)
    have z : P (unit a) j=0 := not_not.mp dead
    have one : S.card≤1 := by
      by_contra! many
      have inc : S⊆Finset.univ.erase j := fun i hi => Finset.mem_erase.mpr
        ⟨fun eq => (Finset.mem_filter.mp hi).2 (eq ▸ z),Finset.mem_univ _⟩
      have eq := Finset.eq_of_subset_of_card_le inc (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]; omega)
      exact at_most a j z (fun i ne => (Finset.mem_filter.mp (show i∈S from
        eq ▸ Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)).2)
    by_cases any : S.Nonempty
    · obtain ⟨j,hj⟩ := any
      exact ⟨j,fun i ne => by by_contra nz; exact ne (Finset.card_le_one.mp one i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩) j hj)⟩
    · exact ⟨0,fun i _ => by by_contra nz; exact any ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩⟩
  choose pick only using pure
  obtain ⟨center,silent⟩ := ThinDecoderGroups.anchor E P D L recover (by omega) (by omega) pick only
  have limit := QuarticGroupBudget.count E P D L recover pick only single pair center silent
  omega

#print axioms exclude
end
end QuarticThreeSeptics

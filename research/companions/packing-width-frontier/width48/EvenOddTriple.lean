import EvenFieldCriticalShare
import TwoDimensionalGroups
import PairedGroupBudget
import FieldSubsetCoordinates

namespace EvenOddTriple
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FieldColumnSubsets FieldSubsetCoordinates
abbrev J := Fin 4
variable {K : J→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]

/-- Exclude a critical packing in a quartic or sextic field times three odd
fields using their individual and mixed-pair capacities. -/
theorem exclude {k s : ℕ} (g : Fin 3→ℕ) (smallEven : s=3 ∨ s=4)
    (critical : (∑ i,g i)+s+1=k) (large : 7<(∑ i,g i)+2)
    (even : finrank F (K 0)=2*s-2) (degrees : ∀ j : Fin 3,finrank F (K j.succ)=2*g j+1)
    (single : ∀ j,¬PackA (g j+1) (K j.succ)) (pair : ∀ j,¬PackA (g j+s) (K 0×K j.succ)) :
    ¬PackA k (∀ j,K j) := by
  classical
  rintro ⟨U,B,law⟩
  let Q := K 0
  let A := (j : Fin 3)→K j.succ
  let E := (LinearMap.proj (0 : J)).comp U
  let P : V k→ₗ[F] A := LinearMap.pi fun j => (LinearMap.proj j.succ).comp U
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
  have oddSum : (∑ i : Fin 3,(2*g i+1))=2*(∑ i,g i)+3 := by
    simp [Finset.sum_add_distrib,←Finset.mul_sum]
  have degA : finrank F A=2*(∑ i,g i)+3 := by
    change finrank F ((i : Fin 3)→K i.succ)=_
    rw [finrank_pi_fintype]; simpa only [degrees] using oddSum
  have size : finrank F (∀ i,K i)+1=2*k := by
    rw [finrank_pi_fintype,Fin.sum_univ_succ,even]
    simp only [degrees,oddSum]; omega
  have dimR : finrank F A=2*(k-s)+1 := by omega
  have target : (∑ i : Fin 3,g i)+2=k-s+1 := by omega
  have triple : ¬PackA (k-s+1) A := ThreeOddFields.exclude (K:=fun i => K i.succ) g degrees single (by omega) target
  have small : ¬PackA s Q := by
    intro packing
    have cap := FieldLocalCapacity.elementary (r:=s-1) ((show s-1+1=s by omega).symm ▸ packing)
    change 2*(s-1+1)≤finrank F (K 0)+1 at cap
    omega
  have bounds := FactorRankBounds.bounds E P D L recover triple
  have rankD := D.finrank_range_add_finrank_ker
  change finrank F (range D)+finrank F (ker D)=finrank F (K 0) at rankD
  have no_all (a : Fin k) : ¬∀ j,P (unit a) j≠0 := by
    intro all
    by_cases zero : E (unit a)=0
    · apply EvenFieldCriticalShare.misses E P D L recover (s:=s) (by omega) (by omega) even dimR small triple a zero
      intro x y eq; funext j; exact mul_left_cancel₀ (all j) (congrFun eq j)
    · have full : ∀ j,U (unit a) j≠0 := Fin.cases zero all
      have stop := FieldProductColumns.bound U B law size a full
      simp [J] at stop; omega
  have at_most (a : Fin k) (j : Fin 3) (zero : P (unit a) j=0)
      (others : ∀ i,i≠j → P (unit a) i≠0) : False := by
    by_cases off : E (unit a)=0
    · let h := FieldSubsetCoordinates.two (K:=K) 0 j.succ (Fin.succ_ne_zero j).symm
      have dim := (linear h).finrank_eq
      rw [Module.finrank_prod,even,degrees] at dim
      have col : ∀ i : J,(i=0 ∨ i=j.succ) ↔ U (unit a) i=0 := by
        refine Fin.cases (by simp [show U (unit a) 0=0 from off]) (fun l => ?_)
        by_cases eq : l=j
        · subst l; simp [show U (unit a) j.succ=0 from zero]
        · simp [Fin.succ_ne_zero,eq,show U (unit a) l.succ≠0 from others l eq]
      have witness := ExceptionalResidues.via_equiv h (missing U B law size a _ col (g j+s-1) (by omega))
      rw [show g j+s-1+1=g j+s by omega] at witness
      exact pair j witness
    · let h := FieldSubsetCoordinates.one (K:=K) j.succ
      have dim := (linear h).finrank_eq
      rw [degrees] at dim
      have col : ∀ i : J,i=j.succ ↔ U (unit a) i=0 := by
        refine Fin.cases (by simp [(Fin.succ_ne_zero j).symm,show U (unit a) 0≠0 from off]) (fun l => ?_)
        by_cases eq : l=j
        · subst l; simp [show U (unit a) j.succ=0 from zero]
        · simp [eq,show U (unit a) l.succ≠0 from others l eq]
      exact single j (ExceptionalResidues.via_equiv h (missing U B law size a _ col (g j) (by omega)))
  have pure (a : Fin k) : ∃ j : Fin 3,∀ i,i≠j → P (unit a) i=0 := by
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
  have anchor : ∃ j : Fin 3,∀ i,pick i≠j → E (unit i)=0 := by
    rcases smallEven with three|four
    · exact ThinDecoderGroups.anchor E P D L recover (by omega) (by omega) pick only
    · exact TwoDimensionalGroups.anchor E P D L recover g single (by omega) (by omega) (by omega) pick only
  obtain ⟨j,silent⟩ := anchor
  have lim := PairedGroupBudget.count E P D L recover g (s-1) pick only j silent single (fun j => by
    rw [show g j+(s-1)+1=g j+s by omega]; exact pair j)
  change k≤(∑ j : Fin 3,g j)+(s-1) at lim
  omega

#print axioms exclude
end
end EvenOddTriple

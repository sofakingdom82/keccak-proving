import EvenFieldCriticalShare
import DecicGroupAnchor
import GroupProjectionRank
import PairedGroupBudget
import FieldSubsetCoordinates

namespace DecicFourFields
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FieldColumnSubsets FieldSubsetCoordinates
abbrev J := Fin 4
variable {K : J→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]

/-- A degree-ten field and three odd fields with individual half-degree caps
cannot realize the critical extra channel, even with arbitrary linear mixing. -/
theorem critical {k : ℕ} (g : Fin 3→ℕ)
    (critical : (∑ i,g i)+7=k) (large : 7<(∑ i,g i)+2)
    (even : finrank F (K 0)=10) (degrees : ∀ j : Fin 3,finrank F (K j.succ)=2*g j+1)
    (single : ∀ j,¬PackA (g j+1) (K j.succ)) (pair : ∀ j,¬PackA (g j+6) (K 0×K j.succ)) :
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
  have dimR : finrank F A=2*(k-6)+1 := by omega
  have target : (∑ i : Fin 3,g i)+2=k-6+1 := by omega
  have triple : ¬PackA (k-6+1) A := ThreeOddFields.exclude (K:=fun i => K i.succ) g degrees single (by omega) target
  have small : ¬PackA 6 Q := by
    intro packing
    have cap := FieldLocalCapacity.elementary (r:=6-1) ((show 6-1+1=6 by omega).symm ▸ packing)
    change 2*(6-1+1)≤finrank F (K 0)+1 at cap
    omega
  have bounds := FactorRankBounds.bounds E P D L recover triple
  have rankD := D.finrank_range_add_finrank_ker
  change finrank F (range D)+finrank F (ker D)=finrank F (K 0) at rankD
  have no_all (a : Fin k) : ¬∀ j,P (unit a) j≠0 := by
    intro all
    by_cases zero : E (unit a)=0
    · apply EvenFieldCriticalShare.misses E P D L recover (s:=6) (by omega) (by omega) even dimR small triple a zero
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
      have witness := ExceptionalResidues.via_equiv h (missing U B law size a _ col (g j+6-1) (by omega))
      rw [show g j+6-1+1=g j+6 by omega] at witness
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
  have marginal := GroupProjectionRank.bound E P D L recover pick only g single
  obtain ⟨j,silent⟩ := DecicGroupAnchor.anchor E P D L recover even (by omega) (by omega) pick only
  have lim := PairedGroupBudget.count E P D L recover g 5 pick only j silent single (fun j => by
    rw [show g j+5+1=g j+6 by omega]; exact pair j)
  change k≤(∑ j : Fin 3,g j)+5 at lim
  omega

/-- The single- and two-field tests follow from the field column and
zero-ideal splitting bounds. This application follows the reduction in
playfaculty's PR 254 companion, FourLanes.capOdd and FourLanes.capPair. -/
theorem bound {k : ℕ} (g : Fin 3→ℕ) (big : ∀ j,3≤g j)
    (decic : finrank F (K 0)=10) (degree : ∀ j : Fin 3,finrank F (K j.succ)=2*g j+1)
    (pack : PackA k (∀ j,K j)) : k≤(∑ j,g j)+6 := by
  classical
  have atOdd (j : Fin 3) : ¬PackA (g j+1) (K j.succ) := by
    rintro ⟨E,D,h⟩
    let i : Fin (g j+1) := 0
    have live : E (unit i)≠0 := by
      intro off
      have recover := congrFun (h (unit i) (unit i)) i
      simp [off,unit] at recover
    let encode : V (g j+1)→ₗ[F] (Unit→K j.succ) := LinearMap.pi fun _ => E
    let decode := D.comp (LinearMap.proj () : (Unit→K j.succ)→ₗ[F] K j.succ)
    have dim : finrank F (Unit→K j.succ)+1=2*(g j+1) := by rw [finrank_pi_fintype]; simp [degree]; omega
    have few := FieldProductColumns.bound encode decode (fun x y => h x y) dim i (fun _ => live)
    simp at few
    have ge := big j
    omega
  have atDecic : ¬PackA 6 (K 0) := by
    intro p
    have cap := FieldLocalCapacity.elementary (r:=5) p
    omega
  have atPair (j : Fin 3) : ¬PackA (g j+6) (K 0×K j.succ) := by
    have gj := big j
    apply SplitAtEquality.separate (a:=5) (b:=g j) (⊥ : Submodule F (K 0)) _ _ (by omega) (by omega) atDecic (atOdd j)
    · rw [finrank_prod,decic,degree]; omega
    · intro x hx y _; rw [(Submodule.mem_bot F).mp hx,zero_mul]
    · intro x hx; exact isUnit_iff_ne_zero.mpr (fun h => hx ((Submodule.mem_bot F).mpr h))
  by_contra! tooMany
  have large : 7<(∑ i : Fin 3,g i)+2 := by
    rw [Fin.sum_univ_three]; have := big 0; have := big 1; have := big 2; omega
  apply critical g rfl large decic degree atOdd atPair
  obtain ⟨E,D,law⟩ := pack
  exact from_subspace (⊤ : Submodule F (V k)) (E.comp (⊤ : Submodule F (V k)).subtype)
    D (fun x y => law x.val y.val) (by rw [finrank_top,finrank_fin_fun]; omega)

#print axioms bound
#print axioms critical
end
end DecicFourFields

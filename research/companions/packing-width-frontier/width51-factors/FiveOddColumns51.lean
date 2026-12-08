import IsolatedOdd51
import FiveSepticColumns

namespace FiveOddColumns51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
open IsolatedSeptic (I)
open FiveSepticCaps (Odd)
variable {k a b : ℕ} {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
variable (U : V k→ₗ[F] (∀ j,K j)) (B : (∀ j,K j)→ₗ[F] V k)
variable (law : ∀ x y,B (U x*U y)=x*y)

open FiveSepticColumns

include law in
theorem assign (dk : finrank F (K (.inl 0))=2*a) (dh : finrank F (K (.inl 1))=2*b)
    (smallA : 1≤a ∧ a≤4) (smallB : 1≤b ∧ b≤4) (g : Fin 3→ℕ)
    (degrees : ∀ j,finrank F (K (.inr j))=2*g j+1) (small : ∀ j,g j=3 ∨ g j=4 ∨ g j=5)
    (channels : k=a+b+(∑ j,g j)+2) : ∃ pick : Fin k→Fin 3,∀ i j,j≠pick i → odd U (unit i) j=0 := by
  classical
  let d : Fin 2→ℕ := ![a,b]
  have ds (j : Fin 2) : finrank F (K (.inl j))=2*d j := by fin_cases j <;> first | exact dk | exact dh
  have size : finrank F (∀ j,K j)+1=2*k := by
    rw [finrank_pi_fintype,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,dk,dh]
    rw [degrees,degrees,degrees]; rw [Fin.sum_univ_three] at channels; omega
  have dOdd : finrank F (Odd K)=2*(∑ j,g j)+3 := by
    change finrank F ((j : Fin 3)→K (.inr j))=_
    rw [finrank_pi_fintype,Fin.sum_univ_three,Fin.sum_univ_three,degrees,degrees,degrees]; omega
  have leftCap : ¬PackA (k-b) (K (.inl 0)×Odd K) := by
    rw [show k-b=(∑ j,g j)+a+2 by omega]; exact OddCaps51.four_cap g degrees small 0 dk smallA
  have rightCap : ¬PackA (k-a) (K (.inl 1)×Odd K) := by
    rw [show k-a=(∑ j,g j)+b+2 by omega]; exact OddCaps51.four_cap g degrees small 1 dh smallB
  have oddCap : ¬PackA (k-(a+b)) (Odd K) := by rw [show k-(a+b)=(∑ j,g j)+2 by omega]; exact OddCaps51.triple g degrees small
  have totalOdd : 9≤∑ j,g j := by
    rw [Fin.sum_univ_three]; have := small 0; have := small 1; have := small 2; omega
  have noAll (i : Fin k) (all : ∀ j,odd U (unit i) j≠0) : False := by
    have ev := SepticLiveColumn.both (even U 0) (even U 1) (odd U) (evenRead B 0) (evenRead B 1) (oddRead B)
      (recover U B law) dk dh (by omega) (by omega) leftCap rightCap oddCap i
      (fun x y eq => funext fun j => mul_left_cancel₀ (all j) (congrFun eq j))
    have un (j : I) : U (unit i) j≠0 := by
      cases j with
      | inl t => fin_cases t <;> first | exact ev.1 | exact ev.2
      | inr t => exact all t
    have stop := FieldProductColumns.bound U B law size i un
    simp [I] at stop
    omega
  have tagged (i : Fin k) : ∃ j : Fin 3,∀ t,t≠j → odd U (unit i) t=0 := by
    let S := (Finset.univ : Finset (Fin 3)).filter fun j => odd U (unit i) j≠0
    obtain ⟨j,zj⟩ := not_forall.mp (noAll i)
    have z : odd U (unit i) j=0 := not_not.mp zj
    have one : S.card≤1 := by
      by_contra! big
      have sub : S⊆Finset.univ.erase j := fun t ht => Finset.mem_erase.mpr
        ⟨fun eq => (Finset.mem_filter.mp ht).2 (eq ▸ z),Finset.mem_univ _⟩
      have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]; omega)
      exact IsolatedOdd51.excludes U B law size d ds g degrees small i j z (fun t ne => (Finset.mem_filter.mp (show t∈S from
        eq ▸ Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)).2)
    by_cases any : S.Nonempty
    · obtain ⟨j,hj⟩ := any
      exact ⟨j,fun t ne => by by_contra nz; exact ne (Finset.card_le_one.mp one t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩) j hj)⟩
    · exact ⟨0,fun t _ => by by_contra nz; exact any ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩⟩
  exact Classical.axiomOfChoice tagged

#print axioms assign
end
end FiveOddColumns51

import SaturatedPlaces
import PackingQuarticPlaces

namespace SaturatedQuintics
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 ExactBlocks Polynomial
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
/-- When all eleven sites are used, a septic carrying a quintic also consumes
the unique quadratic. At most one further quintic can sit in the only nonic. -/
theorem four (h : Fin 6→ι) (inj : Function.Injective h)
    (hit : ∀ i,factor (H i) (b (h i))) (noRat : ∀ i j,¬factor (R j) (b (h i)))
    (shapes : ∀ i,wt (b (h i))=5 ∨ wt (b (h i))=7 ∨ wt (b (h i))=9)
    (oneNine : ∀ i j,wt (b (h i))=9 → wt (b (h j))=9 → i=j) :
    ∃ q : Fin 4 ↪ Fin 6,∀ i,b (h (q i))=H (q i) := by
  classical
  let S (w : ℕ) := Finset.univ.filter fun i => wt (b (h i))=w
  have pays (i) (seven : wt (b (h i))=7) : factor Q (b (h i)) := by
    obtain ⟨z,e,d⟩ := LowSepticPlaces44.complement (hit i)
    have weight := congrArg wt e
    rw [seven,wt_mul,wH] at weight
    rcases LowSepticPlaces44.two (a:=z) (by omega) with ⟨j,r⟩|q
    · exact (noRat i j (factor_trans r d)).elim
    · exact factor_trans q d
  have seven : (S 7).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have sep := apart (fun e => ne (inj e))
    have zero := both_zero sep (pays i (Finset.mem_filter.mp hi).2) (pays j (Finset.mem_filter.mp hj).2)
    rw [wQ] at zero
    contradiction
  have nine : (S 9).card≤1 := Finset.card_le_one.mpr fun i hi j hj =>
    oneNine i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have cover : Finset.univ ⊆ S 5 ∪ (S 7 ∪ S 9) := by
    intro i _
    simpa [S] using shapes i
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have upper := Finset.card_union_le (S 7) (S 9)
  simp only [Finset.card_univ,Fintype.card_fin] at total
  have enough : 4≤Fintype.card ↥(S 5) := by rw [Fintype.card_coe]; omega
  let f : Fin 4 ↪ ↥(S 5) := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥(S 5)).symm.toEmbedding
  let q : Fin 4 ↪ Fin 6 := f.trans (Function.Embedding.subtype _)
  refine ⟨q,?_⟩
  intro i
  have size : wt (b (h (q i)))=5 := (Finset.mem_filter.mp (f i).property).2
  exact (factor_eq (hit (q i)) ((wH _).trans size.symm)).symm

#print axioms four
end
end SaturatedQuintics

import PackingWidth42

namespace CubicNonicSelection
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles
variable {c : Full 48 81}

theorem choose (I : Finset (BoundaryBlocks.Block c)) (three : (classSet c I 3).card=1)
    (five : (classSet c I 5).card=4) (seven : (classSet c I 7).card=8) (nine : (classSet c I 9).card=1) :
    ∃ J⊆I,(∑ b∈J,wt b.val)=88 ∧ (∑ b∈J,(wt b.val-fee c b.val))=37 ∧
      (∀ b∈I,wt b.val=3 ∨ wt b.val=5 → b∈J) := by
  classical
  let p : Profile 4 := ![1,4,8,1]
  have exactCounts (i : Fin 4) : (classSet c I (weight i)).card=p i := by
    fin_cases i
    · exact three
    · exact five
    · exact seven
    · exact nine
  obtain ⟨J,sub,real⟩ := realize I p (fun i => (exactCounts i).symm.le)
  refine ⟨J,sub,(weight_sum real).trans (by decide),(deficit_sum real).trans (by decide),?_⟩
  have equal (i : Fin 4) : classSet c J (weight i)=classSet c I (weight i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      have h := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨sub h.1,h.2⟩
    · rw [exactCounts,real.numbers]
  intro b hb h
  have includeWeight (i : Fin 4) (w : wt b.val=weight i) : b∈J := by
    have mem : b∈classSet c I (weight i) := Finset.mem_filter.mpr ⟨hb,w⟩
    rw [←equal i] at mem
    exact (Finset.mem_filter.mp mem).1
  exact h.elim (includeWeight 0) (includeWeight 1)

#print axioms choose
end
end CubicNonicSelection

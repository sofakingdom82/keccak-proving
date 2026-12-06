import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BinaryHankelDirections

/-- A binary rank-one Hankel matrix on at least three monomials has just
three possible nonzero directions: the first, the last and the constant row. -/
theorem classify {n : ℕ} (large : 2 ≤ n) (b : ℕ→ZMod 2)
    (hankel : ∀ i j p q,i ≤ n → j ≤ n → p ≤ n → q ≤ n → i+j=p+q → b i*b j=b p*b q) :
    (∀ i,i ≤ n → b i=1) ∨ (∀ i : ℕ, 0 < i → i  ≤  n → b i = 0) ∨ (∀ i : ℕ, i < n → b i = 0) := by
  have bits (x : ZMod 2) : x=0 ∨ x=1 := by revert x; decide
  have neighbors {i : ℕ} (lo : 0 < i) (hi : i < n) (one : b i=1) : b (i-1)=1 ∧ b (i+1)=1 := by
    have h := hankel i i (i-1) (i+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [one,one_mul] at h
    rcases bits (b (i-1)) with z|l
    · simp [z] at h
    · exact ⟨l,by simpa [l] using h.symm⟩
  by_cases inside : ∃ i,0 < i ∧ i < n ∧ b i=1
  · obtain ⟨i,il,ih,bi⟩ := inside
    have down (d : ℕ) (hd : d ≤ i) : b (i-d)=1 := by
      induction d with
      | zero => simpa using bi
      | succ d step =>
        have pre := step (by omega)
        have h := (neighbors (i:=i-d) (by omega) (by omega) pre).1
        simpa only [Nat.sub_sub,Nat.add_one] using h
    have up (d : ℕ) (hd : i+d ≤ n) : b (i+d)=1 := by
      induction d with
      | zero => simpa using bi
      | succ d step =>
        exact (neighbors (i:=i+d) (by omega) (by omega) (step (by omega))).2
    refine Or.inl (fun j hj => ?_)
    by_cases lower : j ≤ i
    · simpa [show i-(i-j)=j by omega] using down (i-j) (by omega)
    · simpa [show i+(j-i)=j by omega] using up (j-i) (by omega)
  · have middle (i : ℕ) (lo : 0 < i) (hi : i < n) : b i=0 :=
      (bits _).resolve_right (fun h => inside ⟨i,lo,hi,h⟩)
    have last := hankel 0 n 1 (n-1) (by omega) le_rfl (by omega) (by omega) (by omega)
    rw [middle 1 (by omega) (by omega),zero_mul] at last
    rcases mul_eq_zero.mp last with first|endval
    · exact Or.inr (Or.inr (fun i hi => by by_cases z : i=0; exact z ▸ first; exact middle i (by omega) hi))
    · exact Or.inr (Or.inl (fun i lo hi => by by_cases z : i=n; exact z ▸ endval; exact middle i lo (by omega)))

#print axioms classify
end BinaryHankelDirections

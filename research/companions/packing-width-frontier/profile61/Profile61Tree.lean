import FifthWitness

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
abbrev Row := Profile 8
structure Certificate where
  p : Row
  e : Evidence 8
  ok : Valid 61 106 p e

def endpoint : Fin 26→Row := ![![0,0,6,7,0,1,0,0],![0,0,15,2,0,0,0,0],![0,1,9,4,1,0,0,0],![0,2,6,7,0,0,0,0],![0,2,7,5,1,0,0,0],![0,3,0,11,0,0,0,0],![0,3,4,8,0,0,0,0],![0,3,5,6,1,0,0,0],![0,4,0,11,0,0,0,0],![0,4,2,9,0,0,0,0],![0,4,3,7,1,0,0,0],![0,4,4,8,0,0,0,0],![0,4,5,7,0,0,0,0],![0,5,0,10,0,0,0,0],![0,5,0,11,0,0,0,0],![0,5,2,9,0,0,0,0],![0,5,3,7,1,0,0,0],![0,5,3,8,0,0,0,0],![0,6,0,10,0,0,0,0],![0,6,0,11,0,0,0,0],![1,3,4,8,0,0,0,0],![1,3,5,6,1,0,0,0],![1,4,2,9,0,0,0,0],![1,5,0,10,0,0,0,0],![2,2,8,5,0,0,0,0],![2,3,6,6,0,0,0,0]]
def upper : Row := ![5,10,16,11,8,6,4,4]
def lower : Row := ![0,0,0,0,0,0,0,0]
def small : Row := ![1,3,3,5,6,7,8,9]
def middle : Row := ![1,3,3,4,6,7,8,9]
def capacity : Row := fun i=>i.val+1

def drop (lo hi : Row) := 11<lo 0+lo 1 ∨ total hi capacity+11<61 ∨ total hi small+6<61 ∨ total hi middle+9<61
instance (lo hi : Row) : Decidable (drop lo hi) := by unfold drop; infer_instance
def put (x : Row) (j : Fin 8) (v : ℕ) : Row := ![if 0=j then v else x 0,if 1=j then v else x 1,if 2=j then v else x 2,if 3=j then v else x 3,if 4=j then v else x 4,if 5=j then v else x 5,if 6=j then v else x 6,if 7=j then v else x 7]

theorem put_apply (x : Row) (j : Fin 8) (v : ℕ) (i : Fin 8) : put x j v i = (if i=j then v else x i) := by
  fin_cases i <;> rfl

inductive Tree where
  | skip
  | bad (w : Certificate)
  | row (i : Fin 26)
  | branch (j : Fin 8) (v : ℕ) (left right : Tree)

def Tree.valid : Tree→Row→Row→Bool
  | .skip,l,h => decide (drop l h)
  | .bad w,l,_ => decide (Fits w.p l)
  | .row i,l,h => decide (Fits (endpoint i) l ∧ Fits h (endpoint i))
  | .branch j v a b,l,h => a.valid l (put h j (v-1)) && b.valid (put l j v) h

theorem Tree.sound (t : Tree) (x : Row) (slots : x 0+x 1≤11) (seats : 61≤total x capacity+11)
    (short : 61≤total x small+6) (mid : 61≤total x middle+9) (safe : ∀ w : Certificate,¬Fits w.p x) :
    ∀ lo hi,t.valid lo hi=true → Fits lo x → Fits x hi → ∃ i,x=endpoint i := by
  induction t with
  | skip =>
    intro lo hi valid low high
    have h : drop lo hi := of_decide_eq_true valid
    have mono (w : Row) : total x w≤total hi w := Finset.sum_le_sum (fun j _=>Nat.mul_le_mul_right _ (high j))
    have a := low 0; have b := low 1
    have u := mono capacity; have v := mono small; have z := mono middle
    rcases h with h|h|h|h <;> omega
  | bad w =>
    intro lo hi valid low _
    have h : Fits w.p lo := of_decide_eq_true valid
    exact (safe w (fun j=>(h j).trans (low j))).elim
  | row i =>
    intro lo hi valid low high
    have h : Fits (endpoint i) lo ∧ Fits hi (endpoint i) := of_decide_eq_true valid
    exact ⟨i,funext fun j=>Nat.le_antisymm ((high j).trans (h.2 j)) ((h.1 j).trans (low j))⟩
  | branch j v l r il ir =>
    intro lo hi valid low high
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases cut : x j<v
    · apply il _ _ hl low
      intro i; by_cases eq : i=j
      · subst i; simp only [put_apply,ite_true]; omega
      · simpa only [put_apply,ite_eq_right eq] using high i
    · apply ir _ _ hr _ high
      intro i; by_cases eq : i=j
      · subst i; simp only [put_apply,ite_true]; omega
      · simpa only [put_apply,ite_eq_right eq] using low i

end
end Profile61

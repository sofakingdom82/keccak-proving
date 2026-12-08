import CensusCuts51

namespace CertifyProfiles51
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction CountProfiles BoundaryBlocks Module
abbrev Row := Profile 16

def loads (x : Row) := total x (![1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17] : Row)
def ignoreBox (lo hi : Row) := 11<lo 0+lo 1 ∨ loads hi<40
instance (lo hi : Row) : Decidable (ignoreBox lo hi) := by unfold ignoreBox; infer_instance

def put (x : Row) (j : Fin 16) (v : ℕ) : Row := fun i => if i=j then v else x i

structure Witness where
  p : Row
  r : ℕ
  q : Row
deriving Inhabited

def Valid (b : Witness) := if b.r=0 then ¬CensusCuts51.Pass (total b.p weight) (total b.p cost) else
    Fits b.q b.p ∧ 37+b.r≤total b.p (fun i => i.val+1) ∧
    2^b.r≤total b.q (fun i => 2^(b.r-(i.val+1))-1) ∧
    ∀ i j,0<b.q i → 0<b.q j → (i=j → 2≤b.q i) → total b.p weight≤88+weight i+weight j
instance (b : Witness) : Decidable (Valid b) := by unfold Valid; split <;> infer_instance

theorem excludes {c : Code (V 51) 51 87} (hyp : Hyp 51 87) (I : Finset (Block c)) (b : Witness)
    (good : Valid b) (fit : Fits b.p (counts I)) : False := by
  unfold Valid at good
  split at good
  · exact good (CensusCuts51.sampled hyp (by rw [finrank_fin_fun]) I b.p fit)
  · exact MirrorAt51.mirror hyp I b.r b.p b.q fit good.1 good.2.1 good.2.2.1 good.2.2.2

inductive Tree (N M : ℕ) where
  | skip
  | bad (i : Fin N)
  | row (i : Fin M)
  | branch (key : Fin 16) (value : ℕ) (left right : Tree N M)

def Tree.valid {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row) : Tree N M → Row → Row → Bool
  | .skip,lo,hi => decide (ignoreBox lo hi)
  | .bad i,lo,_ => decide (Fits (bad i).p lo)
  | .row i,lo,hi => decide (Fits (rows i) lo ∧ Fits hi (rows i))
  | .branch j v l r,lo,hi => l.valid bad rows lo (put hi j (v-1)) && r.valid bad rows (put lo j v) hi

theorem Tree.sound {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row)
    (t : Tree N M) (x : Row) (slots : x 0+x 1≤11) (readers : 40≤loads x)
    (safe : ∀ i,¬Fits (bad i).p x) :
    ∀ lo hi,t.valid bad rows lo hi=true → Fits lo x → Fits x hi → ∃ i,x=rows i := by
  induction t with
  | skip =>
    intro lo hi valid lower upper
    have h : ignoreBox lo hi := of_decide_eq_true valid
    rcases h with h|h
    · have a := lower 0; have b := lower 1; omega
    · have le : loads x≤loads hi := by
        unfold loads total
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (upper i)
      omega
  | bad i =>
    intro lo hi valid lower _
    have h : Fits (bad i).p lo := of_decide_eq_true valid
    exact (safe i (fun j => (h j).trans (lower j))).elim
  | row i =>
    intro lo hi valid lower upper
    have h : Fits (rows i) lo ∧ Fits hi (rows i) := of_decide_eq_true valid
    exact ⟨i,funext fun j => Nat.le_antisymm ((upper j).trans (h.2 j)) ((h.1 j).trans (lower j))⟩
  | branch j v l r left right =>
    intro lo hi valid lower upper
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases test : x j<v
    · apply left _ _ vl lower
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using upper i
    · apply right _ _ vr _ upper
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using lower i

end CertifyProfiles51

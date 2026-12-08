import PlaneWords49

namespace PlaneMaskCounts
open PlaneWords49

private def step (s : Nat×Nat×Nat) (m : Nat) := (s.1 ||| m,s.2.1 ||| (s.1 &&& m),s.2.2 ||| (s.2.1 &&& m))

private def Counts (j n : Nat) (s : Nat×Nat×Nat) : Prop :=
  (s.1.testBit j=true ↔ 1≤n) ∧ (s.2.1.testBit j=true ↔ 2≤n) ∧ (s.2.2.testBit j=true ↔ 3≤n)

private theorem advance {j n : Nat} {s : Nat×Nat×Nat} (ok : Counts j n s) (m : Nat) :
    Counts j (n+if m.testBit j then 1 else 0) (step s m) := by
  obtain ⟨one,two,three⟩ := ok
  cases h : m.testBit j <;> simp [Counts,step,h,one,two,three] <;> omega

private theorem scan (f : Nat→Nat) (j : Nat) (xs : List Nat) (s : Nat×Nat×Nat) (n : Nat) (ok : Counts j n s) :
    Counts j (n+xs.countP (fun x => (f x).testBit j)) (xs.foldl (fun a x => step a (f x)) s) := by
  induction xs generalizing s n with
  | nil => simpa using ok
  | cons x xs ih =>
    have h := ih (step s (f x)) _ (advance ok (f x))
    simpa [List.countP_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem count (f : Nat→Nat) (j : Nat) (xs : List Nat) :
    ((seen f xs).1.testBit j=true ↔ 1≤xs.countP (fun x => (f x).testBit j)) ∧
    ((seen f xs).2.2.testBit j=true ↔ 3≤xs.countP (fun x => (f x).testBit j)) := by
  have h := scan f j xs (0,0,0) 0 (by simp [Counts])
  exact ⟨by simpa [seen,step] using h.1,by simpa [seen,step] using h.2.2⟩

private theorem count_bits : ∀ b : BitVec 11,b.cpop.toNat=
    ((Finset.univ : Finset (Fin 11)).filter fun i => b.toNat.testBit i.val=true).card := by decide +kernel

theorem card (x : Nat) : bits x=((Finset.univ : Finset (Fin 11)).filter fun i => x.testBit i.val=true).card := by
  rw [bits,count_bits]
  congr 1
  apply Finset.filter_congr
  intro j _
  change (x % 2^11).testBit j.val=true ↔ x.testBit j.val=true
  rw [Nat.testBit_mod_two_pow]; simp [j.isLt]

#print axioms card
end PlaneMaskCounts

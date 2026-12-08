import PackingProjectiveRelations

namespace PrimitiveRelation
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
/-- At degree two below the total weight, a nonzero relation uses every
positive factor with its full multiplicity. -/
theorem uses_full_block {n : Nat} (pos : ∀ i,0<wt (b i)) (bounded : ∀ i,wt (b i)≤n)
    (size : (∑ i,wt (b i))=n+2) (H : Relations b n) (live : H≠0) (j : ι)
    (q : Divisor) (sub : factor q (b j)) (positive : 0<wt q) (smaller : wt q<wt (b j)) :
    ¬multiples n q≤ker (H.val j).val := by
  classical
  intro kills
  let d (i : ι) := if i=j then q else b i
  have below (i : ι) : factor (d i) (b i) := by
    by_cases eq : i=j
    · subst i; simpa [d] using sub
    · simp only [d,if_neg eq]; exact ⟨dvd_refl _,le_rfl⟩
  have sep : Pairwise fun x y => Apart (d x) (d y) := fun x y ne =>
    apart_flip (apart_sub (below y) (apart_flip (apart_sub (below x) (apart ne))))
  have positive' (i : ι) : 0<wt (d i) := by by_cases h : i=j <;> simp [d,h,positive,pos]
  have bounded' (i : ι) : wt (d i)≤n := (factor_wt (below i)).trans (bounded i)
  have reduced : (∑ i,wt (d i))≤n+1 := by
    have a := Finset.sum_erase_add (s:=Finset.univ) (fun i => wt (d i)) (Finset.mem_univ j)
    have z := Finset.sum_erase_add (s:=Finset.univ) (fun i => wt (b i)) (Finset.mem_univ j)
    have equal : (∑ i∈Finset.univ.erase j,wt (d i))=∑ i∈Finset.univ.erase j,wt (b i) := by
      apply Finset.sum_congr rfl
      intro i hi; simp [d,(Finset.mem_erase.mp hi).1]
    rw [equal,show d j=q by simp [d]] at a
    omega
  have vanish (i : ι) : multiples n (d i)≤ker (H.val i).val := by
    by_cases eq : i=j
    · subst i; simpa [d] using kills
    · simp only [d,if_neg eq]
      exact fun x hx => ((multiples n (b i)).mem_dualAnnihilator _).mp (H.val i).property x hx
  have sums (x : D n) : ∑ i,(H.val i).val x=0 := by
    have h := LinearMap.congr_fun (show sumLocal b n H.val=0 from H.property) x
    rwa [sum_value] at h
  apply live
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact FullInterpolation.independent d sep positive' bounded' Finset.univ reduced (fun i => (H.val i).val)
    (fun i _ => vanish i) sums i (Finset.mem_univ i)

#print axioms uses_full_block
end
end PrimitiveRelation

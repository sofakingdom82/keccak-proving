import RelationParameters

namespace RelationBlockKernel
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open ProjectiveQuinticBound (atBlock)
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
theorem onto {n : ℕ} (small : ∀ i,wt (b i)≤n) (j : ι) (enough : n+wt (b j)<∑ i,wt (b i)) :
    Function.Surjective (atBlock (n:=n) b j) := by
  classical
  let I := (Finset.univ : Finset ι).erase j
  let bs (i : I) := b i.val
  have sep : Pairwise fun x y => Apart (bs x) (bs y) := fun _ _ ne => apart (fun e => ne (Subtype.ext e))
  have high : n<∑ i : I,wt (bs i) := by
    change n<∑ i : I,wt (b i.val)
    rw [Finset.sum_coe_sort I (fun i => wt (b i))]
    have eq := Finset.sum_erase_add (s:=Finset.univ) (fun i => wt (b i)) (Finset.mem_univ j)
    change (∑ i∈I,wt (b i))+wt (b j)=_ at eq
    omega
  intro a
  obtain ⟨g,eg⟩ := ProjectiveRelations.onto bs sep n (fun i => small i.val) high (-a.val)
  let f (i : ι) : Local n (b i) :=
    if h : i=j then h.symm ▸ a else g ⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  have atJ : f j=a := by simp [f]
  have sum (x : D n) : ∑ i,(f i).val x=0 := by
    rw [←Finset.sum_erase_add (s:=Finset.univ) (fun i => (f i).val x) (Finset.mem_univ j),atJ]
    change (∑ i∈I,(f i).val x)+a.val x=0
    rw [←Finset.sum_coe_sort I (fun i => (f i).val x)]
    have localSum := LinearMap.congr_fun eg x
    rw [sum_value] at localSum
    have each (i : I) : f i.val=g i := dif_neg (Finset.mem_erase.mp i.property).1
    simpa only [each,LinearMap.neg_apply,neg_add_cancel] using
      congrArg (fun z : F => z+a.val x) localSum
  have rel : f∈Relations b n := LinearMap.mem_ker.mpr (LinearMap.ext fun x => (sum_value b n f x).trans (sum x))
  exact ⟨⟨f,rel⟩,atJ⟩

include apart in
theorem ker_eq {n m : ℕ} (small : ∀ i,wt (b i)≤n) (L : D m ≃ₗ[F] Relations b n)
    (vanish : ∀ i (t : D m),wt (b i)≤m → t∈multiples m (b i) → (L t).val i=0)
    (weight : (∑ i,wt (b i))=n+m+2) (j : ι) (low : wt (b j)≤m) :
    ker ((atBlock b j).comp L.toLinearMap)=multiples m (b j) := by
  let T := (atBlock b j).comp L.toLinearMap
  have sub : multiples m (b j)≤ker T := fun t ht => vanish j t low ht
  have sur : Function.Surjective T := (onto b apart small j (by omega)).comp L.surjective
  have dims := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=D m) (V₂:=↥(Local n (b j))) T
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,local_dim n (b j) (small j),dimD] at dims
  apply (Submodule.eq_of_le_of_finrank_le sub _).symm
  rw [DivisorAmbient.rank (b j) low]; omega

#print axioms ker_eq
end
end RelationBlockKernel

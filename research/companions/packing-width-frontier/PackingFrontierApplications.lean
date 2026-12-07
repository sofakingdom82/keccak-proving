/-
A general finite-coordinate bound and the remaining cases for width 110 at 64 channels.
sofakingdom82 with Codex, December 2026.
-/

import OriginalWidth46

namespace LiftableKernelBudget
noncomputable section
open Module LinearMap
abbrev F := ZMod 2

/-- If distinct coordinate kernels only meet at zero and are individually disjoint from
a common hyperplane, all their nonzero vectors must share one affine half-space. -/
theorem bound {ι T : Type} [Fintype ι] [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    {A : ι→Type} [∀ i,AddCommGroup (A i)] [∀ i,Module F (A i)]
    (r : ℕ) (p : ∀ i,(Fin (r+1)→F)→ₗ[F] A i)
    (drop : (Fin (r+1)→F)→ₗ[F] T) (S : Submodule F T) (codim : finrank F (T⧸S)≤1)
    (away : ∀ i x,p i x=0 → drop x∈S → x=0)
    (dis : ∀ i j,i≠j → ∀ x,p i x=0 → p j x=0 → x=0) :
    (∑ i, (2^(finrank F (ker (p i)))-1))≤2^r := by
  classical
  let cut := S.mkQ.comp drop
  let J := ker cut
  have rank := cut.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (range cut)
  rw [finrank_fin_fun] at rank
  have high : r≤finrank F J := by change r≤finrank F (ker cut); omega
  let K (i : ι) := ker (p i)
  let N (i : ι) := {x : K i // x≠0}
  letI (i : ι) : Fintype (K i) := Fintype.ofEquiv _ (Module.finBasis F (K i)).equivFun.toEquiv.symm
  letI (i : ι) : Fintype (N i) := inferInstanceAs (Fintype {x : K i // x≠0})
  have size (i : ι) : Fintype.card (N i)=2^(finrank F (K i))-1 := by
    have card : Fintype.card (K i)=2^(finrank F (K i)) := by
      simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
        Fintype.card_congr (Module.finBasis F (K i)).equivFun.toEquiv
    change Fintype.card {x : K i // ¬x=0}=_
    rw [Fintype.card_subtype_compl,card,Fintype.card_unique]
  let send : (Σ i,N i)→{x : (Fin (r+1)→F) // x∉J} := fun u =>
    ⟨u.2.val.val,fun inside => u.2.property (Subtype.ext (away u.1 u.2.val.val u.2.val.property
      ((Submodule.Quotient.mk_eq_zero _).mp (show cut u.2.val.val=0 from inside))))⟩
  have inj : Function.Injective send := by
    rintro ⟨i,x⟩ ⟨j,y⟩ same
    have eq : x.val.val=y.val.val := congrArg Subtype.val same
    by_cases e : i=j
    · subst j; exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext eq))
    · have hx := x.val.property
      change p i x.val.val=0 at hx
      rw [eq] at hx
      exact (y.property (Subtype.ext (dis i j e y.val.val hx y.val.property))).elim
  have jc : Fintype.card J=2^(finrank F J) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using
      Fintype.card_congr (Module.finBasis F J).equivFun.toEquiv
  have jcLow : 2^r≤Fintype.card J := by
    rw [jc]; exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high
  have bd := Fintype.card_le_of_injective send inj
  rw [Fintype.card_sigma,Fintype.card_subtype_compl] at bd
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,size] at bd
  rw [pow_succ] at bd
  change (∑ i,(2^finrank F (K i)-1))≤2^r
  omega

#print axioms bound
end
end LiftableKernelBudget

namespace ProjectiveLiftBudget
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open ProjectiveQuinticBound (atBlock)
variable {ι α : Type} [Fintype ι] [Fintype α] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
theorem lift_hyperplane (n : ℕ) (small : ∀ i,wt (b i)≤n) (excess : n+1<∑ i,wt (b i)) :
    finrank F ((Relations b n)⧸range (lower b n))=1 := by
  let S : Submodule F (Relations b n) := range (lower b n)
  have small' (i : ι) : wt (b i)≤n+1 := (small i).trans (by omega)
  have lo := ProjectiveRelationDrop.dim b apart n small (by omega)
  have hi := ProjectiveRelationDrop.dim b apart (n+1) small' excess
  have dims := S.finrank_quotient_add_finrank
  have rk : finrank F S=finrank F (Relations b (n+1)) :=
    LinearMap.finrank_range_of_inj (f:=lower b n) (lower_inj b apart n small')
  change finrank F ((Relations b n)⧸S)=1
  omega

include apart in
theorem zero_pair (n : ℕ) (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (i j : ι) (ne : i≠j) (cap : (∑ t,wt (b t))≤n+1+wt (b i)+wt (b j))
    (f : Relations b n) (zi : f.val i=0) (zj : f.val j=0) : f=0 := by
  have sum (y : D n) : ∑ h,(f.val h).val y=0 := by
    have h := LinearMap.congr_fun (show sumLocal b n f.val=0 from f.property) y
    rwa [sum_value] at h
  apply Subtype.ext
  funext t
  apply Subtype.ext
  exact FullInterpolation.two_zero b apart (fun h => (f.val h).val) positive small
    (fun h => ((multiples n (b h)).mem_dualAnnihilator _).mp (f.val h).property)
    sum i j ne (congrArg Subtype.val zi) (congrArg Subtype.val zj) cap t

include apart in
/-- Count relations vanishing at eligible finite coordinates. Each such relation has a unique
zero among those coordinates, and none lies in the hyperplane of relations that lift. -/
theorem budget (r n : ℕ) (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (excess : n+1<∑ i,wt (b i)) (idx : α ↪ ι)
    (finite : ∀ i,(b (idx i)).e=0) (eligible : ∀ i,(∑ t,wt (b t))≤n+2+wt (b (idx i)))
    (v : (Fin (r+1)→F)→ₗ[F] Relations b n) (inj : Function.Injective v) :
    (∑ i,(2^(finrank F (ker ((atBlock b (idx i)).comp v)))-1))≤2^r := by
  apply LiftableKernelBudget.bound (T:=↥(Relations b n)) (A:=fun i => ↥(Local n (b (idx i))))
    r (fun i => (atBlock b (idx i)).comp v) v (range (lower b n))
      (le_of_eq (lift_hyperplane b apart n small excess))
  · intro i x z lifted
    apply inj
    rw [map_zero]
    exact LiftedZeroBlock.misses b apart n positive (fun t => (small t).trans (by omega))
      (v x) lifted (idx i) (finite i) z (eligible i)
  · intro i j ne x zi zj
    apply inj
    rw [map_zero]
    have left := eligible i
    have right := positive (idx j)
    exact zero_pair b apart n positive small (idx i) (idx j) (idx.injective.ne ne)
      (by omega) (v x) zi zj

#print axioms budget
end
end ProjectiveLiftBudget

namespace Width110Reduction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles

private theorem next47 (absent : ¬Pack 47 80) (d : ℕ) : ∀ k,47≤k → Pack k d → 7*k≤4*d+8 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Rate46.propagate (ConditionalWidth46.absent (fun _ pool fit => SevenQuinticSeptic.exclude pool fit)) d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+9 := by omega
    by_cases low : k≤50
    · have endpoint : k=47 ∧ d=80 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have further := Width66.bound _ s (by omega : 40≤s) child
    have last := Width68.bound _ s (by omega : 41≤s) child
    have recent := Width70.bound _ s (by omega : 42≤s) child
    have prior := Width72.bound _ s (by omega : 43≤s) child
    have previous := Width74.bound _ s (by omega : 44≤s) child
    have prev45 := Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) _ s (by omega : 45≤s) child
    have prev46 := Rate46.propagate (ConditionalWidth46.absent (fun _ pool fit => SevenQuinticSeptic.exclude pool fit)) _ s (by omega : 46≤s) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

private theorem next48 (a47 : ¬Pack 47 80) (absent : ¬Pack 48 82) (d : ℕ) : ∀ k,48≤k → Pack k d → 7*k≤4*d+7 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := next47 a47 d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+8 := by omega
    by_cases low : k≤51
    · have endpoint : k=48 ∧ d=82 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have further := Width66.bound _ s (by omega : 40≤s) child
    have last := Width68.bound _ s (by omega : 41≤s) child
    have recent := Width70.bound _ s (by omega : 42≤s) child
    have prior := Width72.bound _ s (by omega : 43≤s) child
    have previous := Width74.bound _ s (by omega : 44≤s) child
    have prev45 := Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) _ s (by omega : 45≤s) child
    have prev46 := Rate46.propagate (ConditionalWidth46.absent (fun _ pool fit => SevenQuinticSeptic.exclude pool fit)) _ s (by omega : 46≤s) child
    have prev47 := next47 a47 _ s (by omega : 47≤s) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega


/-- Closing both candidate endpoints raises the 64-channel floor to 111. -/
theorem remaining (pack : Pack 64 110) : Pack 47 80 ∨ Pack 48 82 := by
  by_contra! neither
  have h := next48 neither.1 neither.2 110 64 (by decide) pack
  omega

#print axioms remaining
end
end Width110Reduction

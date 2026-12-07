/-
Restriction of relations between local polynomial checks.
sofakingdom82 with Codex, December 2026.
-/

import PackingCensus44

namespace ProjectiveCheckLift
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Module LinearMap Polynomial DivisorAmbient NineQuintics RelativeCuts

def up (n : ℕ) : D n→ₗ[F] D (n+1) := Submodule.inclusion (fun x hx =>
  memD.mpr ((memD.mp hx).trans (Nat.le_succ _)))

theorem inject_up (n : ℕ) : Function.Injective (up n) := by
  unfold up
  exact Submodule.inclusion_injective _

abbrev Local (n : ℕ) (b : Divisor) : Submodule F (Module.Dual F (D n)) := (multiples n b).dualAnnihilator

theorem maps_multiples (n : ℕ) (b : Divisor) {x : D n} (hx : x∈multiples n b) :
    up n x∈multiples (n+1) b := by
  obtain ⟨p,h⟩ := hx
  let q : D (n+1-wt b) := ⟨p.val,memD.mpr (by have hp:=memD.mp p.property; omega)⟩
  exact ⟨q,h⟩

def drop (n : ℕ) (b : Divisor) : Local (n+1) b→ₗ[F] Local n b :=
  ((up n).dualMap.comp (Local (n+1) b).subtype).codRestrict (Local n b) (fun f =>
    ((multiples n b).mem_dualAnnihilator _).mpr (fun x hx =>
      ((multiples (n+1) b).mem_dualAnnihilator _).mp f.property _ (maps_multiples n b hx)))

theorem drop_finite (n : ℕ) (b : Divisor) (finite : b.e=0) (low : wt b≤n+1) :
    Function.Injective (drop n b) := by
  let m := n+1-wt b
  have deg : (b.p*X^m).natDegree=n+1 := by
    have wb : wt b=b.p.natDegree := by simp [wt,finite]
    rw [natDegree_mul b.nz (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    dsimp [m]; omega
  let y : D (n+1) := ⟨b.p*X^m,memD.mpr deg.le⟩
  have yes : y∈multiples (n+1) b := ⟨⟨X^m,memD.mpr (by rw [natDegree_X_pow])⟩,rfl⟩
  have no : y∉range (up n) := by
    rintro ⟨x,eq⟩
    have same : x.val=b.p*X^m := congrArg Subtype.val eq
    have small := memD.mp x.property
    rw [same,deg] at small
    omega
  have strict : range (up n) < range (up n)⊔multiples (n+1) b :=
    lt_of_le_of_ne le_sup_left (fun eq => no (eq.symm ▸ (le_sup_right : multiples (n+1) b≤range (up n)⊔multiples (n+1) b) yes))
  have all : range (up n)⊔multiples (n+1) b=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have larger := Submodule.finrank_lt_finrank_of_lt strict
    rw [finrank_range_of_inj (inject_up n),dimD] at larger
    have cap := Submodule.finrank_le (range (up n)⊔multiples (n+1) b)
    rw [dimD] at cap ⊢; omega
  have kill (f : Local (n+1) b) (van : drop n b f=0) : f=0 := by
    have kernel : range (up n)⊔multiples (n+1) b≤ker f.val := by
      apply sup_le
      · rintro _ ⟨x,rfl⟩
        exact congrArg (fun z : Local n b => z.val x) van
      · exact ((multiples (n+1) b).mem_dualAnnihilator _).mp f.property
    rw [all] at kernel
    exact Subtype.ext (LinearMap.ext (fun x => kernel (Submodule.mem_top : x∈⊤)))
  intro f g same
  apply sub_eq_zero.mp
  apply kill
  rw [map_sub,same,sub_self]

#print axioms drop_finite
end
end ProjectiveCheckLift

namespace ProjectiveRelations
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
theorem total_factor (I : Finset ι) (a : Divisor) (factors : ∀ i∈I,factor (b i) a) :
    (∑ i∈I,wt (b i))≤wt a := by
  classical
  have build (J : Finset ι) (inside : ∀ i∈J,factor (b i) a) :
      ∃ d : Divisor,wt d=∑ i∈J,wt (b i) ∧ factor d a ∧ ∀ i,i∉J → Apart (b i) d := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨trivialD,by simp [wunit],⟨one_dvd _,Nat.zero_le _⟩,fun i _ => ⟨isCoprime_one_right,Or.inr rfl⟩⟩
    | @insert u J fresh ih =>
      obtain ⟨d,w,fa,away⟩ := ih (fun i hi => inside _ (Finset.mem_insert_of_mem hi))
      refine ⟨mulD (b u) d,by rw [wt_mul,w,Finset.sum_insert fresh],
        combine (away u fresh) (inside u (Finset.mem_insert_self ..)) fa,?_⟩
      intro i outside
      have ne : i≠u := fun e => outside (Finset.mem_insert.mpr (Or.inl e))
      exact apart_product (apart ne) (away i (fun h => outside (Finset.mem_insert_of_mem h)))
  obtain ⟨d,w,dv,_⟩ := build I factors
  exact w ▸ factor_wt dv

include apart in
theorem separates (n : ℕ) (small : ∀ i,wt (b i)≤n) (large : n<∑ i,wt (b i)) :
    (⨅ i,multiples n (b i))=⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot F).mpr
  by_contra xnz
  have nz : x.val≠0 := fun h => xnz (Subtype.ext h)
  have cap := total_factor b apart Finset.univ (lift x.val n nz) (fun i _ =>
    (membership (b i) (small i) x nz).mp ((iInf_le (fun j => multiples n (b j)) i) hx))
  have w := wt_lift nz x.property
  omega

def sumLocal (n : ℕ) : (∀ i,Local n (b i))→ₗ[F] Module.Dual F (D n) :=
  ∑ i,(Local n (b i)).subtype.comp (LinearMap.proj i)

theorem sum_value (n : ℕ) (f : ∀ i,Local n (b i)) (x : D n) :
    sumLocal b n f x=∑ i,(f i).val x := by simp [sumLocal,LinearMap.sum_apply]

include apart in
theorem onto (n : ℕ) (small : ∀ i,wt (b i)≤n) (large : n<∑ i,wt (b i)) :
    Function.Surjective (sumLocal b n) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  have span : (⨆ i,Local n (b i))=⊤ := by
    unfold Local
    rw [←Subspace.dualAnnihilator_iInf_eq,separates b apart n small large,Submodule.dualAnnihilator_bot]
  rw [←span]
  apply iSup_le
  intro i x hx
  let q : Local n (b i) := ⟨x,hx⟩
  refine ⟨Pi.single i q,?_⟩
  apply LinearMap.ext
  intro y
  rw [sum_value,Finset.sum_eq_single i]
  · simp [q]
  · intro l _ ne
    rw [Pi.single_eq_of_ne ne]
    rfl
  · simp

#print axioms onto
end
end ProjectiveRelations

namespace ProjectiveRelationDrop
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

abbrev Relations (n : ℕ) := ker (sumLocal b n)

instance relationsAddCommGroup (n : ℕ) : AddCommGroup (Relations b n) :=
  Submodule.addCommGroup (R:=F) (M:=((i : ι)→Local n (b i))) (Relations b n)

theorem local_dim (n : ℕ) (a : Divisor) (small : wt a≤n) : finrank F (Local n a)=wt a := by
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (multiples n a)
  rw [DivisorAmbient.rank a small,dimD] at dim
  change finrank F (multiples n a).dualAnnihilator=_
  omega

include apart in
theorem dim (n : ℕ) (small : ∀ i,wt (b i)≤n) (large : n<∑ i,wt (b i)) :
    finrank F (Relations b n)+(n+1)=∑ i,wt (b i) := by
  letI (i : ι) : Module.Free F (Local n (b i)) := Module.Free.of_divisionRing F (Local n (b i))
  have h := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=((i : ι)→Local n (b i)))
    (V₂:=Module.Dual F (D n)) (sumLocal b n)
  rw [LinearMap.range_eq_top.mpr (onto b apart n small large),finrank_top,
    Subspace.dual_finrank_eq,dimD,finrank_pi_fintype] at h
  simp only [fun i => local_dim n (b i) (small i)] at h
  change finrank F (ker (sumLocal b n))+(n+1)=_
  omega

def lower (n : ℕ) : Relations b (n+1)→ₗ[F] Relations b n :=
  (((LinearMap.pi fun i => (drop n (b i)).comp (LinearMap.proj i)).comp
    (Relations b (n+1)).subtype)).codRestrict _ (by
      intro f
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      have h := LinearMap.congr_fun (show sumLocal b (n+1) f.val=0 from f.property) (up n x)
      rw [sum_value] at h ⊢
      exact h)

include apart in
theorem lower_inj (n : ℕ) (small : ∀ i,wt (b i)≤n+1) : Function.Injective (lower b n) := by
  classical
  have kill (f : Relations b (n+1)) (hf : lower b n f=0) : f=0 := by
    have zero (i : ι) (finite : (b i).e=0) : f.val i=0 := by
      apply drop_finite n (b i) finite (small i)
      exact (congrArg (fun y : Relations b n => y.val i) (show lower b n f=0 from hf)).trans (map_zero _).symm
    apply Subtype.ext
    funext i
    by_cases finite : (b i).e=0
    · exact zero i finite
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      have sum := LinearMap.congr_fun (show sumLocal b (n+1) f.val=0 from f.property) x
      rw [sum_value,Finset.sum_eq_single i] at sum
      · exact sum
      · intro j _ ne
        have fj := zero j ((apart ne).2.resolve_right finite)
        rw [fj]; rfl
      · simp
  intro f g same
  apply sub_eq_zero.mp
  apply kill
  rw [map_sub,same,sub_self]

#print axioms dim
#print axioms lower_inj
end
end ProjectiveRelationDrop

namespace LiftedZeroBlock
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
/-- A projective relation with a zero block vanishes when the remaining support fits in the interpolation window. -/
theorem erase (n : ℕ) (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (f : Relations b n) (j : ι) (z : f.val j=0) (size : ∑ i,wt (b i)≤n+1+wt (b j)) : f=0 := by
  classical
  let S := (Finset.univ : Finset ι).erase j
  have cap : ∑ i∈S,wt (b i)≤n+1 := by
    have h := Finset.sum_erase_add (s:=Finset.univ) (fun i => wt (b i)) (Finset.mem_univ j)
    dsimp only [S]; omega
  have recovers (x : D n) : (∑ i∈S,(f.val i).val x)=0 := by
    have all := LinearMap.congr_fun (show sumLocal b n f.val=0 from f.property) x
    rw [sum_value] at all
    have sum := Finset.sum_erase_add (s:=Finset.univ) (fun i => (f.val i).val x) (Finset.mem_univ j)
    change (∑ i∈S,(f.val i).val x)+(f.val j).val x=_ at sum
    rw [z] at sum
    simpa using sum.trans all
  apply Subtype.ext
  funext i
  by_cases eq : i=j
  · subst i; exact z
  · apply Subtype.ext
    exact FullInterpolation.independent b apart positive small S cap (fun i => (f.val i).val)
      (fun i _ => ((multiples n (b i)).mem_dualAnnihilator _).mp (f.val i).property)
      recovers i (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩)

include apart in
theorem misses (n : ℕ) (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n+1)
    (f : Relations b n) (lift : f∈range (lower b n)) (j : ι) (finite : (b j).e=0)
    (z : f.val j=0) (size : ∑ i,wt (b i)≤n+2+wt (b j)) : f=0 := by
  obtain ⟨v,rfl⟩ := lift
  have zero : v.val j=0 := drop_finite n (b j) finite (small j) (z.trans (map_zero _).symm)
  have gone := erase b apart (n+1) positive small v j zero size
  rw [gone,map_zero]

#print axioms misses
end
end LiftedZeroBlock

namespace FiniteQuinticWitnesses
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
abbrev V := Fin 3→F
variable {ι T : Type} [Fintype ι] [AddCommGroup T] [Module F T] [FiniteDimensional F T]
variable {A : ι→Type} [∀ i,AddCommGroup (A i)] [∀ i,Module F (A i)] [∀ i,FiniteDimensional F (A i)]

/-- On a three-dimensional binary space only four vectors can lie outside a hyperplane.
Distinct small coordinates need distinct nonzero witnesses there. -/
theorem bound (p : ∀ i,V→ₗ[F] A i) (small : ∀ i,finrank F (A i)≤2)
    (drop : V→ₗ[F] T) (S : Submodule F T) (codim : finrank F (T⧸S)≤1)
    (away : ∀ i x,p i x=0 → drop x∈S → x=0)
    (dis : ∀ i j,i≠j → ∀ x,p i x=0 → p j x=0 → x=0) : Fintype.card ι≤4 := by
  classical
  let cut := S.mkQ.comp drop
  let J := ker cut
  have eq := cut.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (range cut)
  rw [finrank_fin_fun] at eq
  have dim : 2≤finrank F J := by change 2≤finrank F (ker cut); omega
  have pick (i : ι) : ∃ x : V,x≠0 ∧ p i x=0 := by
    by_contra! no
    have inj : Function.Injective (p i) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x h; apply (Submodule.mem_bot F).mpr
      by_contra nonzero; exact no x nonzero h
    have r := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_fin_fun] at r
    have le := small i
    omega
  choose w nz zero using pick
  have outside (i : ι) : w i∉J := by
    intro h
    apply nz i
    exact away i (w i) (zero i) ((Submodule.Quotient.mk_eq_zero _).mp (show cut (w i)=0 from h))
  let map (i : ι) : {x : V // x∉J} := ⟨w i,outside i⟩
  have inj : Function.Injective map := by
    intro i j eq
    have same : w i=w j := congrArg Subtype.val eq
    by_contra ne
    exact nz j (dis i j ne (w j) (same ▸ zero i) (zero j))
  have card : Fintype.card J=2^(finrank F J) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F J).equivFun.toEquiv
  have size : 4≤Fintype.card J := by rw [card]; exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) dim
  have upper := Fintype.card_le_of_injective map inj
  rw [Fintype.card_subtype_compl] at upper
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card] at upper
  simp only [←Nat.card_eq_fintype_card] at size upper ⊢
  change Nat.card ι≤8-Nat.card J at upper
  omega

#print axioms bound
end
end FiniteQuinticWitnesses

namespace ProjectiveQuinticBound
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
variable {ι α : Type} [Fintype ι] [Fintype α] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

def atBlock {n : ℕ} (i : ι) : Relations b n→ₗ[F] Local n (b i) :=
  (LinearMap.proj i).comp (Relations b n).subtype

instance relationsFinite (n : ℕ) : FiniteDimensional F (Relations b n) := by
  letI (i : ι) : FiniteDimensional F (Local n (b i)) :=
    FiniteDimensional.finiteDimensional_submodule (K:=F) (V:=Module.Dual F (D n)) (Local n (b i))
  exact FiniteDimensional.finiteDimensional_submodule (K:=F) (V:=((i : ι)→Local n (b i))) (Relations b n)

include apart in
private theorem lift_codimension (small : ∀ i,wt (b i)≤77) (weight : ∑ i,wt (b i)=84) :
    finrank F ((Relations b 77)⧸range (lower b 77))≤1 := by
  let S : Submodule F (Relations b 77) := range (lower b 77)
  have small' (i : ι) : wt (b i)≤78 := (small i).trans (by decide)
  have lo := ProjectiveRelationDrop.dim b apart 77 small (by omega)
  have hi := ProjectiveRelationDrop.dim b apart 78 small' (by omega)
  have dims := S.finrank_quotient_add_finrank
  have rk : finrank F S=finrank F (Relations b 78) :=
    LinearMap.finrank_range_of_inj (f:=lower b 77) (lower_inj b apart 77 small')
  change finrank F ((Relations b 77)⧸S)≤1
  omega

include apart in
private theorem zero_pair (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤77)
    (weight : ∑ i,wt (b i)=84) (i j : ι) (ne : i≠j) (wi : wt (b i)=5) (wj : wt (b j)=5)
    (f : Relations b 77) (zi : f.val i=0) (zj : f.val j=0) : f=0 := by
  have sum (y : D 77) : ∑ h,(f.val h).val y=0 := by
    have h := LinearMap.congr_fun (show sumLocal b 77 f.val=0 from f.property) y
    rwa [sum_value] at h
  have zero_i : (f.val i).val=0 := congrArg Subtype.val zi
  have zero_j : (f.val j).val=0 := congrArg Subtype.val zj
  apply Subtype.ext
  funext t
  apply Subtype.ext
  exact FullInterpolation.two_zero b apart (fun h => (f.val h).val) positive small
    (fun h => ((multiples 77 (b h)).mem_dualAnnihilator _).mp (f.val h).property)
    sum i j ne zero_i zero_j (by rw [weight,wi,wj]; decide) t

include apart in
theorem at_most_four (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤77) (weight : ∑ i,wt (b i)=84)
    (idx : α ↪ ι) (finite : ∀ t,(b (idx t)).e=0) (five : ∀ t,wt (b (idx t))=5)
    (V : (Fin 3→F)→ₗ[F] Relations b 77) (injective : Function.Injective V)
    (tiny : ∀ t,finrank F (range ((atBlock b (idx t)).comp V))≤2) : Fintype.card α≤4 := by
  classical
  let A (i : α) : Submodule F (Local 77 (b (idx i))) := range ((atBlock b (idx i)).comp V)
  letI (i : α) : AddCommGroup (A i) := Submodule.addCommGroup (R:=F) (M:=↥(Local 77 (b (idx i)))) (A i)
  letI (i : α) : FiniteDimensional F (A i) := FiniteDimensional.finiteDimensional_submodule
    (K:=F) (V:=↥(Local 77 (b (idx i)))) (A i)
  let read (i : α) : (Fin 3→F)→ₗ[F] A i := ((atBlock b (idx i)).comp V).rangeRestrict
  apply FiniteQuinticWitnesses.bound (T:=↥(Relations b 77)) (A:=fun i => ↥(A i))
    read tiny V (range (lower b 77)) (lift_codimension b apart small weight)
  · intro i x z lifted
    apply injective
    rw [map_zero]
    apply LiftedZeroBlock.misses b apart 77 positive (fun h => (small h).trans (by decide))
      (V x) lifted (idx i) (finite i) (congrArg Subtype.val z)
    rw [weight,five]
  · intro i j ne x zi zj
    apply injective
    rw [map_zero]
    exact zero_pair b apart positive small weight (idx i) (idx j) (idx.injective.ne ne) (five i)
      (five j) (V x) (congrArg Subtype.val zi) (congrArg Subtype.val zj)

#print axioms at_most_four
end
end ProjectiveQuinticBound

namespace SmallRelationPlane
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open ProjectiveQuinticBound MirrorChecks
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (n : ℕ)
variable (A : ι→Submodule F (Module.Dual F (D n))) (H : Submodule F (Module.Dual F (D n)))
variable (allowed : ∀ i,A i≤Local n (b i)) (ambient : ∀ i,A i≤H)

include allowed ambient in
theorem exists_plane (room : finrank F H+3≤∑ i,finrank F (A i)) :
    ∃ v : (Fin 3→F)→ₗ[F] Relations b n,Function.Injective v ∧
      ∀ i,finrank F (range ((atBlock b i).comp v))≤finrank F (A i) := by
  classical
  let L := sumIn A H ambient
  let T := ker L
  letI : AddCommGroup T := Submodule.addCommGroup (R:=F) (M:=((i : ι)→A i)) T
  letI : FiniteDimensional F T := FiniteDimensional.finiteDimensional_submodule
    (K:=F) (V:=((i : ι)→A i)) T
  letI (i : ι) : Module.Free F (A i) := Module.Free.of_divisionRing F (A i)
  have rk := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=((i : ι)→A i)) (V₂:=↥H) L
  have cap := Submodule.finrank_le (range L)
  rw [finrank_pi_fintype] at rk
  have enough : 3≤finrank F T := by change 3≤finrank F (ker L); omega
  let emb := Fin.castLEEmb enough
  let e := (Module.finBasis F T).equivFun
  let basis := e.symm.toLinearMap.comp (BoundaryReaders.embed emb)
  have inj : Function.Injective basis := by
    intro x y eq
    have h : BoundaryReaders.embed emb x=BoundaryReaders.embed emb y := e.symm.injective eq
    funext i; simpa only [BoundaryReaders.embed_hit] using congrFun h (emb i)
  let small := T.subtype.comp basis
  let big := LinearMap.pi fun i => (Submodule.inclusion (allowed i)).comp ((LinearMap.proj i).comp small)
  let v := big.codRestrict (Relations b n) (by
    intro x
    have sum := (sumIn_val A H ambient (small x)).symm.trans
      (congrArg Subtype.val (show L (small x)=0 from (basis x).property))
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [sum_value]
    change (∑ i,(small x i).val)= (0 : Module.Dual F (D n)) at sum
    change (∑ i,(small x i).val y)=0
    simpa only [LinearMap.sum_apply,LinearMap.zero_apply] using LinearMap.congr_fun sum y)
  refine ⟨v,?_,?_⟩
  · intro x y same
    apply inj
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrArg (fun w : Relations b n => (w.val i).val) same
  · intro i
    have sub : range ((atBlock b i).comp v)≤range (Submodule.inclusion (allowed i)) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨small x i,rfl⟩
    exact (Submodule.finrank_mono sub).trans (le_of_eq (finrank_range_of_inj (Submodule.inclusion_injective (allowed i))))

#print axioms exists_plane
end
end SmallRelationPlane

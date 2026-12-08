import Frontier61

namespace DiagonalCut
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k s : ℕ}
variable (c : Code U m n)


theorem product (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k) (I : Finset (BoundaryBlocks.Block c)) :
    ∃ p : Divisor, wt p=∑ b∈I,wt b.val ∧
      (∀ b : BoundaryBlocks.Block c,b∉I → Apart b.val p) ∧
      ∀ v,(∀ b∈I,factor b.val v) → factor p v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨trivialD,by simp [wunit],fun _ _ => ⟨isCoprime_one_right,Or.inr rfl⟩,fun v _ => unit_divides v⟩
  | @insert b I fresh ih =>
    obtain ⟨p,weight,dis,div⟩ := ih
    refine ⟨mulD b.val p,?_,?_,?_⟩
    · rw [wt_mul,weight,Finset.sum_insert fresh]
    · intro a outside
      have ne : a.val≠b.val := fun h => outside (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
      exact apart_product (DiagonalBlocks.separate c hyp dim a.property b.property ne)
        (dis a (fun h => outside (Finset.mem_insert_of_mem h)))
    · intro v hit
      exact NineQuintics.combine (dis b fresh) (hit _ (Finset.mem_insert_self _ _))
        (div v (fun j hj => hit _ (Finset.mem_insert_of_mem hj)))

open BoundaryCuts CountProfiles

private theorem fewer {j m d : ℕ} (le : j≤m) (h : Pack m d) : Pack j d := by
  obtain ⟨en,de,⟨add,width,law⟩,plus⟩ := h
  let put (u : V j) (i : Fin m) := if h : i.val<j then u ⟨i.val,h⟩ else 0
  have additive (u v : V j) : put (u+v)=put u+put v := by
    funext i
    by_cases h : i.val<j <;> simp [put,h]
  refine ⟨fun u => en (put u),fun p i => de p (Fin.castLE le i),⟨?_,fun u => width _,?_⟩,?_⟩
  · intro u v; exact (congrArg en (additive u v)).trans (add _ _)
  · intro u v i; simpa [put,i.isLt] using law (put u) (put v) (Fin.castLE le i)
  · intro u v; funext i; exact congrFun (plus u v) (Fin.castLE le i)

def Pass (k n w h : ℕ) :=
  let j := k-h
  let d := n+1-w
  (w≤n → j≤d ∧ 5*j≤3*d+8 ∧ (j≤33 → 2*j≤d+12) ∧ (j≤51 → 2*j≤d+13) ∧
    (j≤56 → 2*j≤d+14) ∧ (0<w → 2*j≤d+15) ∧ (51≤j → 7*j≤4*d+4)) ∧ (n<w → k≤h)
instance (k n w h : ℕ) : Decidable (Pass k n w h) := by unfold Pass; infer_instance

theorem test (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k)
    (minimal : ∀ d,Pack k d → n+1≤d)
    (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (BoundaryBlocks.Block c)) :
    Pass k n (∑ b∈I,wt b.val) (∑ b∈I,fee c b.val) := by
  classical
  unfold Pass
  obtain ⟨p,weight,_,div⟩ := product c hyp dim I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) n nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  constructor
  · intro low
    have wp : wt p≤n := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤n-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (n-wt p+1) at child
    let j := k-∑ b∈I,fee c b.val
    have fit : j≤finrank F (space c p) := by dsimp [j]; omega
    have pack := fewer fit child
    have eq : (n-wt p+1)=(n+1-(∑ b∈I,wt b.val)) := by omega
    rw [eq] at pack
    refine ⟨input_width pack,slim_rate _ _ pack,fun small => Tight55.previous small pack,
      fun small => Boundary52.boundary.earlier _ _ (by omega) pack,fun small => Frontier61.before57 (by omega) pack,?_,
      fun high => OriginalWidth51.uniform _ _ high pack⟩
    intro pos
    apply previous _ _ _ pack
    by_contra! hi
    have same : j=k := by dsimp [j] at *; omega
    rw [same] at pack
    have low := minimal _ pack
    omega
  · intro high
    have van : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      apply c.enc_inj
      rw [map_zero]
      apply Subtype.ext
      by_contra nz
      have lim := factor_wt (force x hx nz)
      rw [wt_lift _ (c.enc x).property] at lim
      omega
    rw [van,finrank_bot] at ds
    rw [van] at cs
    omega

theorem sampled (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k)
    (minimal : ∀ d,Pack k d → n+1≤d) (previous : ∀ j d,j<k → Pack j d → 2*j≤d+15)
    (I : Finset (BoundaryBlocks.Block c)) (p : Profile s) (fit : Fits p (counts I)) :
    Pass k n (total p weight) (total p cost) := by
  obtain ⟨J,_,h⟩ := realize I p fit
  simpa only [weight_sum h,cost_sum h] using test c hyp dim minimal previous J

#print axioms sampled
end
end DiagonalCut

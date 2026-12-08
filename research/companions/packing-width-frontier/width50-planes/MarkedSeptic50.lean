import ReaderProjectionBound
import PrimitiveRelation
import LocalPlaneModel50
import FivePlaceResidue

namespace MarkedSeptic50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open PackingShorten PackingReduction Module LinearMap Polynomial Apolar Packing37 ExactBlocks NineQuintics RelativeCuts DivisorAmbient
open ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop

/-- Three checks whose parameters project onto the quadratic field preclude four
local readers when the interpolation functional uses the quadratic component. -/
theorem obstruct {K H T : Type} [Field K] [Field H] [Algebra F K] [Algebra F H]
    [FiniteDimensional F K] [FiniteDimensional F H] (dK : finrank F K=2) (dH : finrank F H=5)
    (E : V 4→ₗ[F] K×H) (D : K×H→ₗ[F] V 4) (law : ∀ x y,D (E x*E y)=x*y)
    (check : K×H→ₗ[F] F) (live : ∃ u,check (u,0)≠0) (t : T→K×H)
    (onto : Function.Surjective (fun s => (t s).1)) (kills : ∀ s x,check (t s*E x)=0) : False := by
  let left := (LinearMap.fst F K H).comp E
  let right := (LinearMap.snd F K H).comp E
  let decL := D.comp (LinearMap.inl F K H)
  let decR := D.comp (LinearMap.inr F K H)
  have split (x y : V 4) : decL (left x*left y)+decR (right x*right y)=x*y := by
    change D ((E x).1*(E y).1,0)+D (0,(E x).2*(E y).2)=_
    rw [←map_add]
    calc
      _ = D (E x*E y) := congrArg D (Prod.ext (by simp) (by simp))
      _ = _ := law x y
  have notInj := ReaderProjectionBound.septic left right decL decR split dK dH
  have pure : ∃ x : V 4,x≠0 ∧ right x=0 := by
    by_contra! no
    apply notInj
    intro x y eq
    apply sub_eq_zero.mp
    by_contra nz
    exact no (x-y) nz (by rw [map_sub,eq,sub_self])
  obtain ⟨x,nx,zero⟩ := pure
  have l : (E x).1≠0 := by
    intro z
    have both : E x=0 := Prod.ext z zero
    have law' := law x 1
    rw [both,zero_mul,map_zero,mul_one] at law'
    exact nx law'.symm
  obtain ⟨u,hu⟩ := live
  obtain ⟨s,hs⟩ := onto (u/(E x).1)
  change (t s).1=u/(E x).1 at hs
  have eq : t s*E x=(u,0) := by
    apply Prod.ext
    · change (t s).1*(E x).1=u
      rw [hs,div_mul_cancel₀ _ l]
    · change (t s).2*(E x).2=0
      rw [show (E x).2=0 from zero,mul_zero]
  exact hu (eq ▸ kills s x)

/-- Quotient representatives turn any local projective check at a finite
divisor into a functional on its residue algebra. -/
theorem lift_check {n : Nat} {z : Divisor} (finite : z.p.natDegree=wt z) (small : wt z≤n)
    (f : Local n z) : ∃ h : AdjoinRoot z.p→ₗ[F] F,∀ x : D n,h (AdjoinRoot.mk z.p x.val)=f.val x := by
  let M := AdjoinRoot.modByMonicHom (monic₂ z.nz)
  have into (y : AdjoinRoot z.p) : M y∈D n := by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
    change p %ₘ z.p∈D n
    exact memD.mpr ((natDegree_modByMonic_le p (monic₂ z.nz)).trans (finite ▸ small))
  let h := f.val.comp (M.codRestrict (D n) into)
  refine ⟨h,?_⟩
  intro x
  let a := (M.codRestrict (D n) into) (AdjoinRoot.mk z.p x.val)
  have rem : a.val=x.val%ₘ z.p := AdjoinRoot.modByMonicHom_mk _ _
  have deg : x.val /ₘ z.p∈D (n-wt z) := by
    apply memD.mpr
    rw [natDegree_divByMonic _ (monic₂ z.nz),finite]
    exact Nat.sub_le_sub_right (memD.mp x.property) _
  have belongs : x-a∈multiples n z := by
    refine ⟨⟨_,deg⟩,?_⟩
    change z.p*(x.val /ₘ z.p)=x.val-a.val
    have eq := modByMonic_add_div x.val z.p
    rw [rem]; linear_combination eq
  have vanished := ((multiples n z).mem_dualAnnihilator _).mp f.property _ belongs
  rw [map_sub,sub_eq_zero] at vanished
  exact vanished.symm

#print axioms obstruct
#print axioms lift_check
end
end MarkedSeptic50

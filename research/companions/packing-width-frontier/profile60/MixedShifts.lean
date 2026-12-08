import ShiftInvariant
import FourKernels
import Mathlib.Algebra.Polynomial.OfFn

namespace MixedShifts
noncomputable section
open Module LinearMap Polynomial
abbrev F := ZMod 2
abbrev P := Polynomial F
abbrev Inputs (d : ℕ) := degreeLT F (d+1)
private instance (d : ℕ) : Module.Finite F (Inputs d) :=
  Module.Finite.of_surjective (degreeLTEquiv F (d+1)).symm.toLinearMap (degreeLTEquiv F (d+1)).symm.surjective

set_option maxHeartbeats 100000
/-- The products of four distinct inputs by 1 and X cannot have residue
rank at most three at each of four coprime degree-m moduli, when m exceeds three,
the inputs have degree strictly below 2m and are units modulo every modulus. -/
theorem exclusion {m d : ℕ} (large : 3<m) (narrow : d<2*m) (g : Fin 4→Inputs d) (different : Function.Injective g)
    (f : Fin 4→P) (mon : ∀ j,(f j).Monic) (deg : ∀ j,(f j).natDegree=m)
    (sep : Pairwise fun i j=>IsCoprime (f i) (f j))
    (cop : ∀ i j,IsCoprime (f j) (g i).val)
    (R : (j : Fin 4)→Submodule F (AdjoinRoot (f j))) (low : ∀ j,finrank F (R j)≤3)
    (mem : ∀ i j,AdjoinRoot.mk (f j) (g i).val∈R j)
    (shift : ∀ i j,AdjoinRoot.mk (f j) (X*(g i).val)∈R j) : False := by
  classical
  let B := Submodule.span F (Set.range g)
  let E (j : Fin 4) := (AdjoinRoot.mkₐ (f j)).toLinearMap.comp (Inputs d).subtype
  let L (j : Fin 4) := (E j).comp B.subtype
  let K : Fin 4→Submodule F B := fun j=>LinearMap.ker (L j)
  have gen (i) : g i∈B := Submodule.subset_span ⟨i,rfl⟩
  let z (i : Fin 4) : B := ⟨g i,gen i⟩
  have inj : Function.Injective z := fun i j e=>different (congrArg Subtype.val e)
  have dim (j : Fin 4) : finrank F B≤finrank F (K j)+2 := by
    change finrank F B≤finrank F (ker (L j))+2
    let : FiniteDimensional F (AdjoinRoot (f j)) := (mon j).finite_adjoinRoot
    have le : B≤(R j).comap (E j) := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i j)
    have included : range (L j)≤R j := by rintro _ ⟨x,rfl⟩; exact le x.property
    have d : finrank F (range (L j))<finrank F (R j) := by
      by_contra! h
      have eq := Submodule.eq_of_le_of_finrank_le included h
      let Xmul := LinearMap.mul F (AdjoinRoot (f j)) (AdjoinRoot.mk (f j) X)
      have closed : B≤(R j).comap (Xmul.comp (E j)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change AdjoinRoot.mk (f j) X*AdjoinRoot.mk (f j) (g i).val∈R j
        rw [←map_mul]; exact shift i j
      have stable (y) (hy : y∈R j) : AdjoinRoot.mk (f j) X*y∈R j := by
        rw [←eq] at hy
        obtain ⟨x,rfl⟩ := hy
        exact closed x.property
      have top := ShiftInvariant.cyclic (cop 0 j) (R j) (mem 0 j) stable
      have cap := low j
      rw [top,finrank_top,(AdjoinRoot.powerBasis (mon j).ne_zero).finrank,AdjoinRoot.powerBasis_dim,deg] at cap
      omega
    have h := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=B) (V₂:=AdjoinRoot (f j)) (L j)
    have cap := low j
    omega
  have dis : Pairwise fun i j=>K i⊓K j=⊥ := by
    intro i j ij
    apply eq_bot_iff.mpr
    intro x hx
    have a : f i∣x.val.val := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk (f i) x.val.val=0 from hx.1)
    have b : f j∣x.val.val := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk (f j) x.val.val=0 from hx.2)
    have product := (sep ij).mul_dvd a b
    apply (Submodule.mem_bot _).mpr
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val=0
    by_contra nz
    have bound := natDegree_le_of_dvd product nz
    rw [natDegree_mul (mon i).ne_zero (mon j).ne_zero,deg,deg] at bound
    have max : x.val.val.natDegree≤d := by
      have h := mem_degreeLT.mp x.val.property
      rw [degree_eq_natDegree nz] at h
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h)
    omega
  have miss (i j : Fin 4) : z i∉K j := by
    intro h
    have dv : f j∣(g i).val := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk (f j) (g i).val=0 from h)
    have unit := (cop i j).isUnit_of_dvd dv
    have zero := natDegree_eq_zero_of_isUnit unit
    rw [deg] at zero
    omega
  exact FourKernels.obstruction (V:=B) K dim dis z inj miss

#print axioms exclusion
end
end MixedShifts

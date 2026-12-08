import ShiftInvariant
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

namespace EqualDegreeShifts
noncomputable section
open Module LinearMap Polynomial
abbrev F := ZMod 2
abbrev P := Polynomial F

private theorem distinct_reductions {ι : Type*} (g : ι→P) (inj : Function.Injective g) (f : P)
    (mon : ∀ i,(g i).Monic) (deg : ∀ i,(g i).natDegree=f.natDegree) (mf : f.Monic) :
    Function.Injective (fun i=>AdjoinRoot.mk f (g i)) := by
  intro i j same
  change AdjoinRoot.mk f (g i)=AdjoinRoot.mk f (g j) at same
  by_contra ne
  have nz : g i-g j≠0 := sub_ne_zero.mpr (fun e=>ne (inj e))
  have dv : f∣g i-g j := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub,same,sub_self])
  have le := natDegree_le_of_dvd dv nz
  have ds (z) : (g z).degree=f.degree := by
    rw [degree_eq_natDegree (mon z).ne_zero,degree_eq_natDegree mf.ne_zero,deg]
  have strict  := degree_sub_lt_left ((ds i).trans (ds j).symm) (mon i).ne_zero ((mon i).trans (mon j).symm)
  rw [degree_eq_natDegree nz,degree_eq_natDegree (mon i).ne_zero,deg] at strict
  exact Nat.not_lt_of_ge le (WithBot.coe_lt_coe.mp strict)

/-- If enough distinct monic polynomials and their first shifts share a
residue space, its image at a coprime degree-m modulus cannot be small. -/
theorem residue_rank {ι : Type*} [Fintype ι] {b : ℕ} (positive : 0<b) (g : ι→P)
    (inj : Function.Injective g) (f : P) (mf : f.Monic) (mon : ∀ i,(g i).Monic)
    (deg : ∀ i,(g i).natDegree=f.natDegree) (cop : ∃ i,IsCoprime f (g i))
    (large : b<f.natDegree) (many : 2^(b-1)<Fintype.card ι)
    (R : Submodule F (AdjoinRoot f)) (mem : ∀ i,AdjoinRoot.mk f (g i)∈R)
    (shift : ∀ i,AdjoinRoot.mk f (X*g i)∈R) : b<finrank F R := by
  classical
  let : FiniteDimensional F (AdjoinRoot f) := mf.finite_adjoinRoot
  let z (i : ι) := AdjoinRoot.mk f (g i)
  let B := Submodule.span F (Set.range z)
  have inB (i) : z i∈B := Submodule.subset_span ⟨i,rfl⟩
  have le : B≤R := Submodule.span_le.mpr (by rintro y ⟨i,rfl⟩; exact mem i)
  let : Fintype B := Fintype.ofEquiv _ (Module.finBasis F B).equivFun.toEquiv.symm
  let embed (i : ι) : B := ⟨z i,inB i⟩
  have injB : Function.Injective embed := fun i j eq=>distinct_reductions g inj f mon deg mf (congrArg Subtype.val eq)
  have poss := Fintype.card_le_of_injective embed injB
  have card : Fintype.card B=2^finrank F B := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F B).equivFun.toEquiv
  rw [card] at poss
  have lower := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (many.trans_le poss)
  by_contra! small
  have eq : B=R := Submodule.eq_of_le_of_finrank_le le (by omega)
  let T := LinearMap.mul F (AdjoinRoot f) (AdjoinRoot.mk f X)
  have stable : B≤B.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change AdjoinRoot.mk f X*AdjoinRoot.mk f (g i)∈B
    rw [←map_mul,eq]; exact shift i
  obtain ⟨i,ci⟩ := cop
  have top := ShiftInvariant.cyclic ci B (inB i) (fun _ h=>stable h)
  rw [←eq,top,finrank_top] at small
  have dim : finrank F (AdjoinRoot f)=f.natDegree := (AdjoinRoot.powerBasis mf.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim _)
  omega

#print axioms residue_rank
end
end EqualDegreeShifts

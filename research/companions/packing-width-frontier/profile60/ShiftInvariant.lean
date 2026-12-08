import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

namespace ShiftInvariant
noncomputable section
open Module LinearMap Polynomial
abbrev F := ZMod 2
abbrev P := Polynomial F

theorem cyclic {f g : P} (cop : IsCoprime f g) (B : Submodule F (AdjoinRoot f))
    (seed : AdjoinRoot.mk f g∈B) (step : ∀ x∈B,AdjoinRoot.mk f X*x∈B) : B=⊤ := by
  have products (p : P) : AdjoinRoot.mk f p*AdjoinRoot.mk f g∈B := by
    induction p using Polynomial.induction_on with
    | C a =>
      change algebraMap F (AdjoinRoot f) a*AdjoinRoot.mk f g∈B
      rw [←Algebra.smul_def]
      exact B.smul_mem a seed
    | add p q hp hq => rw [map_add,add_mul]; exact B.add_mem hp hq
    | monomial n a h =>
      have eq : C a*X^(n+1)=X*(C a*X^n) := by ring
      rw [eq,map_mul,mul_assoc]; exact step _ h
  obtain ⟨u,v,bez⟩ := cop
  have inv : AdjoinRoot.mk f v * AdjoinRoot.mk f g=1 := by
    have eq := congrArg (AdjoinRoot.mk f) bez
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_one] using eq
  apply top_unique
  rintro y _
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
  have h := products (p*v)
  rwa [map_mul,mul_assoc,inv,mul_one] at h

end
end ShiftInvariant

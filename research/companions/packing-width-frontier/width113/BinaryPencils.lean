import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

namespace BinaryPencils
noncomputable section
open Module LinearMap Polynomial
abbrev F := ZMod 2
abbrev P := Polynomial F
abbrev A := degreeLT F 2

private instance : Module.Finite F A := Module.Finite.of_surjective (degreeLTEquiv F 2).symm.toLinearMap (degreeLTEquiv F 2).symm.surjective

private theorem affine_degree (u : A) : (u:P).natDegree≤1 := by
  by_cases z : (u:P)=0
  · simp [z]
  have h := mem_degreeLT.mp u.property
  rw [degree_eq_natDegree z] at h
  exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h)

private theorem unique {f g a b : P} (cop : IsCoprime f g) (fg : 2<f.natDegree) (gg : 2<g.natDegree)
    (da : a.natDegree≤2) (db : b.natDegree≤2) (zero : f*a+g*b=0) : a=0 ∧ b=0 := by
  obtain ⟨u,v,bez⟩ := cop
  have one : g ∣ a := ⟨v*a-u*b, by linear_combination u*zero-a*bez⟩
  have two : f ∣ b := ⟨u*b-v*a, by linear_combination v*zero-b*bez⟩
  constructor
  · by_contra nz; have dim := natDegree_le_of_dvd one nz; omega
  · by_contra nz; have dim := natDegree_le_of_dvd two nz; omega

private def pair (f g : P) : A×A →ₗ[F] P :=
  ((LinearMap.mul F P f).comp A.subtype).coprod ((LinearMap.mul F P g).comp A.subtype)

private theorem affine_constant {u u' : A} (h : X*(u:P)=(u':P)) : (u:P)=0 ∨ (u:P)=1 := by
  by_cases zero : (u:P)=0
  · exact Or.inl zero
  have d := affine_degree u'
  rw [←h,natDegree_mul X_ne_zero zero,natDegree_X] at d
  have eq := eq_C_of_natDegree_eq_zero (p:=(u:P)) (by omega)
  have bit : ∀ t : F, t=0 ∨ t=1 := by decide
  rcases bit ((u:P).coeff 0) with hz|ho
  · exact Or.inl (by rw [eq,hz,map_zero])
  · exact Or.inr (by rw [eq,ho,map_one])

/-- A four-dimensional binary polynomial subspace cannot contain the affine
multiples of three distinct monic polynomials of the same degree at least three
when the first two are relatively prime. -/
theorem exclude (S : Submodule F P) [Module.Finite F S] (size : finrank F S≤4)
    {f g h : P} {m : ℕ} (large : 2<m) (df : f.natDegree=m) (dg : g.natDegree=m) (dh : h.natDegree=m)
    (mf : f.Monic) (mg : g.Monic) (mh : h.Monic) (cop : IsCoprime f g)
    (neF : h≠f) (neG : h≠g)
    (left : ∀ u : A,f*(u:P)∈S) (right : ∀ u : A,g*(u:P)∈S) (live : h∈S) (shift : X*h∈S) : False := by
  classical
  let L := pair f g
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change f*(x.1:P)+g*(x.2:P)=0 at hx
    have ⟨a,b⟩ := unique cop (by omega) (by omega) ((affine_degree x.1).trans (by decide)) ((affine_degree x.2).trans (by decide)) hx
    exact (Submodule.mem_bot _).mpr (Prod.ext (Subtype.ext a) (Subtype.ext b))
  have sub : range L≤S := by rintro _ ⟨x,rfl⟩; exact S.add_mem (left x.1) (right x.2)
  have all : range L=S := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [finrank_range_of_inj inj,Module.finrank_prod,show finrank F A=2 from (degreeLTEquiv F 2).finrank_eq.trans (finrank_fin_fun ..)]
    omega
  have hl : h∈range L := all.symm ▸ live
  have hx : X*h∈range L := all.symm ▸ shift
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hx
  change f*(a.1:P)+g*(a.2:P)=h at ha
  change f*(b.1:P)+g*(b.2:P)=X*h at hb
  have bound (x y : A) : (X*(x:P)-(y:P)).natDegree≤2 := by
    have h := natDegree_mul_le (p:=(X:P)) (q:=(x:P))
    rw [natDegree_X] at h
    exact natDegree_sub_le _ _ |>.trans (max_le (by have := affine_degree x; omega) ((affine_degree y).trans (by decide)))
  have ⟨u,v⟩ := unique cop (by omega) (by omega) (bound a.1 b.1) (bound a.2 b.2) (by linear_combination X*ha-hb)
  rcases affine_constant (sub_eq_zero.mp u) with u|u <;> rcases affine_constant (sub_eq_zero.mp v) with v|v <;> simp [u,v] at ha
  · exact mh.ne_zero ha.symm
  · exact neG ha.symm
  · exact neF ha.symm
  · have hd := congrArg (fun p : P => p.coeff m) ha
    have cf : f.coeff m=1 := df ▸ mf.coeff_natDegree
    have cg : g.coeff m=1 := dg ▸ mg.coeff_natDegree
    have ch : h.coeff m=1 := dh ▸ mh.coeff_natDegree
    rw [coeff_add,cf,cg,ch] at hd
    exact (by decide : (1:F)+1≠1) hd

#print axioms exclude
end
end BinaryPencils

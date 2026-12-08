import TwoFieldCut
import EvenOddTriple

namespace TwoAxisRanks
noncomputable section
open Module LinearMap OddAlgebraRelations

variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H]
    [AddCommGroup W] [Module F W]
variable (U V : Submodule F (K×H)) (D : K→ₗ[F] W) (M : H→ₗ[F] W)
variable (cross : ∀ x∈U,∀ y∈V,D (x.1*y.1)+M (x.2*y.2)=0)

abbrev first (U : Submodule F (K×H)) := U.map (LinearMap.fst F K H)
abbrev second (U : Submodule F (K×H)) := U.map (LinearMap.snd F K H)
def Regular (U : Submodule F (K×H)) := ∃ x∈U,x.1≠0 ∧ x.2≠0

include cross in
/-- A singular vector in one group puts the entire other group's image on
that same axis in a scaled copy of the single-field decoder kernel. -/
theorem singular {x : K×H} (hx : x∈U) (nz : x.1≠0) (zero : x.2=0) :
    finrank F (first V)≤finrank F (ker D) := by
  apply LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (first V) (ker D) nz ?_)
  rintro _ ⟨y,hy,rfl⟩
  simpa [zero] using cross x hx y hy

include cross in
theorem singular_snd {x : K×H} (hx : x∈U) (nz : x.2≠0) (zero : x.1=0) :
    finrank F (second V)≤finrank F (ker M) := by
  apply LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (second V) (ker M) nz ?_)
  rintro _ ⟨y,hy,rfl⟩
  simpa [zero] using cross x hx y hy

theorem loss {U : Submodule F (K×H)} (h : finrank F (second U)<finrank F U) :
    ∃ x∈U,x.1≠0 ∧ x.2=0 := by
  classical
  by_contra! none
  let P := (LinearMap.snd F K H).comp U.subtype
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have zero : x.val.2=0 := hx
    have hz : x.val.1=0 := by
      by_contra nz
      exact none x.val x.property nz zero
    exact (Submodule.mem_bot F).mpr (Subtype.ext (Prod.ext hz zero))
  have dim := LinearMap.finrank_range_of_inj inj
  have eq : range P=second U := by rw [show P=(LinearMap.snd F K H).comp U.subtype from rfl,range_comp,Submodule.range_subtype]
  exact h.ne (eq ▸ dim)

theorem loss_snd {U : Submodule F (K×H)} (h : finrank F (first U)<finrank F U) :
    ∃ x∈U,x.2≠0 ∧ x.1=0 := by
  classical
  by_contra! none
  let P := (LinearMap.fst F K H).comp U.subtype
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have zero : x.val.1=0 := hx
    have hz : x.val.2=0 := by
      by_contra nz
      exact none x.val x.property nz zero
    exact (Submodule.mem_bot F).mpr (Subtype.ext (Prod.ext zero hz))
  have dim := LinearMap.finrank_range_of_inj inj
  have eq : range P=first U := by rw [show P=(LinearMap.fst F K H).comp U.subtype from rfl,range_comp,Submodule.range_subtype]
  exact h.ne (eq ▸ dim)

include cross in
theorem regular_bounds (live : Regular V) :
    finrank F U≤finrank F (ker (D.coprod M)) ∧
    finrank F U≤finrank F (second U)+finrank F (ker D) ∧
    finrank F U≤finrank F (first U)+finrank F (ker M) := by
  obtain ⟨v,hv,l,r⟩ := live
  let A := ((LinearMap.mulRight F v).comp U.subtype).codRestrict (ker (D.coprod M)) (fun x => cross x.val x.property v hv)
  have inj : Function.Injective A := by
    intro x y eq
    have e : x.val*v=y.val*v := congrArg Subtype.val eq
    exact Subtype.ext (Prod.ext (mul_right_cancel₀ l (congrArg Prod.fst e)) (mul_right_cancel₀ r (congrArg Prod.snd e)))
  refine ⟨LinearMap.finrank_le_finrank_of_injective inj,?_,?_⟩
  · let P := (LinearMap.snd F K H).comp U.subtype
    let G := (LinearMap.mulRight F v.1).comp (((LinearMap.fst F K H).comp U.subtype).comp (ker P).subtype)
    let f := G.codRestrict (ker D) (fun x => by
      have z : x.val.val.2=0 := x.property
      simpa [G,z] using cross x.val.val x.val.property v hv)
    have fi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext (Prod.ext (mul_right_cancel₀ l (congrArg (fun q : ker D => q.val) h))
        ((show x.val.val.2=0 from x.property).trans (show y.val.val.2=0 from y.property).symm)))
    have bd := LinearMap.finrank_le_finrank_of_injective fi
    have dim := P.finrank_range_add_finrank_ker
    have eq : range P=second U := by rw [show P=(LinearMap.snd F K H).comp U.subtype from rfl,range_comp,Submodule.range_subtype]
    rw [eq] at dim; omega
  · let P := (LinearMap.fst F K H).comp U.subtype
    let G := (LinearMap.mulRight F v.2).comp (((LinearMap.snd F K H).comp U.subtype).comp (ker P).subtype)
    let f := G.codRestrict (ker M) (fun x => by
      have z : x.val.val.1=0 := x.property
      simpa [G,z] using cross x.val.val x.val.property v hv)
    have fi : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext (Prod.ext
        ((show x.val.val.1=0 from x.property).trans (show y.val.val.1=0 from y.property).symm)
        (mul_right_cancel₀ r (congrArg (fun q : ker M => q.val) h))))
    have bd := LinearMap.finrank_le_finrank_of_injective fi
    have dim := P.finrank_range_add_finrank_ker
    have eq : range P=first U := by rw [show P=(LinearMap.fst F K H).comp U.subtype from rfl,range_comp,Submodule.range_subtype]
    rw [eq] at dim; omega

#print axioms regular_bounds
end
end TwoAxisRanks

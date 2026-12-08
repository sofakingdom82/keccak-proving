import HyperplaneSupport
import OneSharedLine

namespace QuarticCriticalShare
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V 13→ₗ[F] Q) (P : V 13→ₗ[F] R) (D : Q→ₗ[F] V 13) (L : R→ₗ[F] V 13)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
include law in
theorem misses (four : finrank F Q=4) (deg : finrank F R=21) (cap : ¬PackA 11 R)
    (a : Fin 13) (zero : E (unit a)=0) (regular : Function.Injective (fun x : R => P (unit a)*x)) : False := by
  classical
  have small : ¬PackA 3 Q := by
    intro pack
    have sz := FieldLocalCapacity.elementary (r:=2) pack
    omega
  have rb := FactorRankBounds.bounds P E L D (fun x y => (add_comm ..).trans (law x y)) (n:=2) small
  have qb := FactorRankBounds.bounds E P D L law (n:=10) cap
  have tight := ZeroComponents.ranks P E L D (fun x y => (add_comm ..).trans (law x y)) a zero regular
  have eRank : finrank F (range E)=3 := by
    have le := Submodule.finrank_le (range E)
    by_contra diff
    have full : Function.Surjective E := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
    have many := SurjectiveFieldShare.bound E P D L law full
    omega
  let U := HyperplaneFieldShare.silent L
  have dualDim : finrank F U=2 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (range L)
    rw [finrank_fin_fun] at h
    change finrank F (range L).dualAnnihilator=2
    omega
  have nontrivial : U≠⊥ := by
    intro empty; rw [empty,finrank_bot] at dualDim; omega
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
  have more : ¬U≤Submodule.span F {f} := by
    intro sub
    have h := Submodule.finrank_mono sub
    rw [finrank_span_singleton nf,dualDim] at h
    omega
  obtain ⟨g,hg,out⟩ := SetLike.not_le_iff_exists.mp more
  let u : U := ⟨f,hf⟩
  let v : U := ⟨g,hg⟩
  have nu : u≠0 := fun h => nf (congrArg Subtype.val h)
  have nv : v≠0 := fun h => out ((show g=0 from congrArg Subtype.val h) ▸ Submodule.zero_mem _)
  have diff : u≠v := fun h => out ((show f=g from congrArg Subtype.val h) ▸ Submodule.subset_span (Set.mem_singleton f))
  let p := fun i => E (unit i)≠0
  let S := space p
  have sBound : finrank F S≤3 := by
    rw [show S=space p from rfl,ResidualCoordinates.dim]
    exact HyperplaneFieldShare.count E P D L law (by omega) u v nu nv diff
  have off (i) (hi : ¬p i) : E (unit i)=0 := not_not.mp hi
  have masked (x : V 13) : E (mask p x)=E x := by
    have sil : x-mask p x∈space (fun i => ¬p i) := by
      intro i n; have h : p i := not_not.mp n; simp [mask_apply,h]
    have z := CoordinatePartition.from_units (fun i => ¬p i) E off _ sil
    rwa [map_sub,sub_eq_zero,eq_comm] at z
  have restricted : range E≤range (E.comp S.subtype) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨mask p x,fun i h => by simp [mask_apply,h]⟩,masked x⟩
  have lo := (Submodule.finrank_mono restricted).trans (LinearMap.finrank_range_le _)
  have size : finrank F S=3 := by omega
  have inc : ker P≤S := by
    intro x hx i z
    have u : E (unit i)=0 := off i z
    have h := congrFun (law x (unit i)) i
    simpa [show P x=0 from hx,u,unit] using h.symm
  let T := P.comp S.subtype
  let incl := ((ker P).inclusion inc).codRestrict (ker T) (fun x => x.property)
  have inj : Function.Injective incl := by intro x y h; exact Subtype.ext (congrArg (fun v : ker T => v.val.val) h)
  have dimIncl := finrank_le_finrank_of_injective inj
  have total := T.finrank_range_add_finrank_ker
  have dp := P.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dp
  have dim : finrank F (S.map P)≤1 := by
    have eq : range T=S.map P := by rw [show T=P.comp S.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
    rw [←eq]; omega
  exact cap (OneSharedOutput.retain E P D L law p off size small dim)

#print axioms misses
end
end QuarticCriticalShare

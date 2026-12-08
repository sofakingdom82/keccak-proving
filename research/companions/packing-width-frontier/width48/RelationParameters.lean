import PolynomialRelations

namespace RelationParameters
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop PolynomialRelations
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))
variable {m n : ℕ} (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (weight : (∑ i,wt (b i))=n+m+2)
    (avoid : ∀ (t : D m) (nz : (t:P)≠0),∃ j,Apart (b j) (lift (t:P) m nz))

include apart positive small weight avoid in
theorem injective (H : Relations b (n+m)) (live : H≠0) : Function.Injective (parameterize b small H) := by
  have vanishes (t : D m) (zero : parameterize b small H t=0) : t=0 := by
    by_contra ne
    have nz : (t:P)≠0 := fun eq => ne (Subtype.ext eq)
    obtain ⟨j,sep⟩ := avoid t nz
    let a := lift (t:P) m nz
    have w : wt a=m := wt_lift nz t.property
    have localZero : (parameterize b small H t).val j=0 := congrArg (fun v : Relations b n => v.val j) zero
    have ker : multiples (n+m) a≤LinearMap.ker (H.val j).val := by
      intro y hy
      obtain ⟨p,hp⟩ := hy
      let x : D n := ⟨p.val,memD.mpr (by have d := memD.mp p.property; omega)⟩
      have eq : multiply n t x=y := Subtype.ext hp
      rw [←eq]; exact LinearMap.congr_fun (congrArg Subtype.val localZero) x
    have base : multiples (n+m) (b j)≤LinearMap.ker (H.val j).val := fun x hx =>
      ((multiples (n+m) (b j)).mem_dualAnnihilator _).mp (H.val j).property x hx
    have upper := small j
    have all := FullInterpolation.complement_at (n:=n+m) sep (by omega) (by omega : wt a≤n+m)
      (by change wt (b j)+wt a≤n+m+1; omega)
    have bound := sup_le base ker
    rw [all] at bound
    have erased : H.val j=0 := Subtype.ext (LinearMap.ext fun x => bound (show x∈(⊤ : Submodule F (D (n+m))) from Submodule.mem_top))
    exact live (LiftedZeroBlock.erase b apart (n+m) positive (fun i => by have := small i; omega)
      H j erased (by have := positive j; omega))
  intro x y h
  apply sub_eq_zero.mp
  exact vanishes _ (by rw [map_sub,h,sub_self])

include apart positive small weight avoid in
/-- All interpolation relations are parametrized by homogeneous binary forms of degree m.
A multiple of any individual block gives a relation vanishing on that block. -/
theorem exists_model : ∃ L : D m ≃ₗ[F] Relations b n,
    ∀ i (t : D m),wt (b i)≤m → t∈multiples m (b i) → (L t).val i=0 := by
  have dh := ProjectiveRelationDrop.dim b apart (n+m) (fun i => by have := small i; omega) (by omega)
  haveI : Nontrivial (Relations b (n+m)) := Module.nontrivial_of_finrank_pos (R:=F) (by omega)
  obtain ⟨H,live⟩ := exists_ne (0 : Relations b (n+m))
  let L := parameterize b small H
  have inj : Function.Injective L := injective b apart positive small weight avoid H live
  have dn := ProjectiveRelationDrop.dim b apart n small (by omega)
  have dims : finrank F (D m)=finrank F (Relations b n) := by rw [dimD]; omega
  let e := LinearEquiv.ofBijective L ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩
  exact ⟨e,fun i t hw hit => PolynomialRelations.vanishes b small H t i hw hit⟩

#print axioms exists_model
end
end RelationParameters

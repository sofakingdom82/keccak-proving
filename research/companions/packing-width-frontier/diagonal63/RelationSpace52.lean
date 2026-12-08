import PackingProjectiveRelations

namespace RelationSpace52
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
theorem exists_plane (r : ℕ) (room : finrank F H+r≤∑ i,finrank F (A i)) :
    ∃ v : (Fin r→F)→ₗ[F] Relations b n,Function.Injective v ∧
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
  have enough : r≤finrank F T := by change r≤finrank F (ker L); omega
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
end RelationSpace52

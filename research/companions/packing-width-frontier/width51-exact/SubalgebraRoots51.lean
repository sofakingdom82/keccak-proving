import ProductTransform51

namespace SubalgebraRoots51
noncomputable section
open Module LinearMap OddAlgebraRelations ProductStabilizer51
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

private theorem divides (T : Subalgebra F H) : finrank F T∣finrank F H := by
  let : Finite T := Module.finite_of_finite F
  let : Field T := (Finite.isField_of_domain T).toField
  exact ⟨finrank T H,(finrank_mul_finrank F T H).symm⟩

private theorem field_root (T : Subalgebra F H) (dim : finrank F T=2) : ∃ t : T,t*t+t+1=0 := by
  let : Finite T := Module.finite_of_finite F
  let : Field T := (Finite.isField_of_domain T).toField
  exact EvenDegreeScalar.field_root T (s:=1) dim

/-- A scaled four-dimensional subalgebra in the joint decoder kernel
has a quadratic scalar. In the split sextic case it is a product of
two binary planes. A split quartic-octic case would require F8 in F256. -/
theorem root (D : K→ₗ[F] W) (M : H→ₗ[F] W) (S : Subalgebra F (K×H)) (dim : finrank F S=4)
    (w : (K×H)ˣ) (mixed : ∀ x∈S,(w:K×H)*x∈ker (D.coprod M))
    (axes : (finrank F (ker D)≤1 ∧ finrank F (ker M)≤3 ∧ finrank F H=8) ∨
      (finrank F (ker D)≤2 ∧ finrank F (ker M)≤2)) : ∃ t : S,t*t+t+1=0 := by
  by_cases idem : ((1,0) : K×H)∈S
  · let X := S.map (AlgHom.fst F K H)
    let Y := S.map (AlgHom.snd F K H)
    have id2 : ((0,1) : K×H)∈S := by
      have h := S.sub_mem S.one_mem idem
      rwa [show (1 : K×H)-(1,0)=(0,1) by ext <;> simp] at h
    have left (x : K) (hx : x∈X) : ((x,0) : K×H)∈S := by
      obtain ⟨v,hv,rfl⟩ := hx
      have h := S.mul_mem idem hv
      rwa [show ((1,0) : K×H)*v=(v.1,0) by ext <;> simp] at h
    have right (y : H) (hy : y∈Y) : ((0,y) : K×H)∈S := by
      obtain ⟨v,hv,rfl⟩ := hy
      have h := S.mul_mem id2 hv
      rwa [show ((0,1) : K×H)*v=(0,v.2) by ext <;> simp] at h
    have ux : (w:K×H).1≠0 := (w.isUnit.map (RingHom.fst K H)).ne_zero
    have uy : (w:K×H).2≠0 := (w.isUnit.map (RingHom.snd K H)).ne_zero
    have lx := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj X.toSubmodule (ker D) ux (by
      intro x hx
      have h := mixed _ (left x hx)
      change D ((w:K×H).1*x)+M ((w:K×H).2*0)=0 at h
      simpa using h))
    have ly := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj Y.toSubmodule (ker M) uy (by
      intro y hy
      have h := mixed _ (right y hy)
      change D ((w:K×H).1*0)+M ((w:K×H).2*y)=0 at h
      simpa using h))
    change finrank F X≤finrank F (ker D) at lx
    change finrank F Y≤finrank F (ker M) at ly
    let f := (((AlgHom.fst F K H).toLinearMap.comp S.val.toLinearMap).codRestrict X.toSubmodule
      (fun x => ⟨x.val,x.property,rfl⟩)).prod
      (((AlgHom.snd F K H).toLinearMap.comp S.val.toLinearMap).codRestrict Y.toSubmodule
      (fun x => ⟨x.val,x.property,rfl⟩))
    have inj : Function.Injective f := fun x y h => Subtype.ext (Prod.ext
      (congrArg (fun z : X×Y => z.1.val) h) (congrArg (fun z : X×Y => z.2.val) h))
    have total := finrank_le_finrank_of_injective inj
    rw [finrank_prod] at total
    change finrank F S≤finrank F X+finrank F Y at total
    have dims : finrank F X=2 ∧ finrank F Y=2 := by
      rcases axes with ⟨dk,dh,de⟩|⟨dk,dh⟩
      · have y3 : finrank F Y=3 := by omega
        have d := divides Y
        rw [de,y3] at d
        exact ((by decide : ¬3∣8) d).elim
      · omega
    obtain ⟨x,hx⟩ := field_root X dims.1
    obtain ⟨y,hy⟩ := field_root Y dims.2
    have inside := S.add_mem (left x x.property) (right y y.property)
    rw [show ((x.val,0) : K×H)+(0,y.val)=(x.val,y.val) by ext <;> simp] at inside
    exact ⟨⟨(x.val,y.val),inside⟩,Subtype.ext (Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy))⟩
  · let f := (AlgHom.fst F K H).comp S.val
    let : IsDomain S := Function.Injective.isDomain f (inject_first S idem)
    let : Finite S := Module.finite_of_finite F
    let : Field S := (Finite.isField_of_domain S).toField
    exact EvenDegreeScalar.field_root S (s:=2) dim

#print axioms root
end
end SubalgebraRoots51

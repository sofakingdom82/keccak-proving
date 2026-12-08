import OcticSplit51

namespace ProductStabilizer51
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {A : Type} [CommRing A] [Algebra F A]

def stabilizer (U : Submodule F A) : Subalgebra F A where
  carrier := {w | ∀ x∈U,w*x∈U}
  zero_mem' := by intro x _; rw [zero_mul]; exact U.zero_mem
  one_mem' := by intro x hx; simpa using hx
  add_mem' := by intro a b ha hb x hx; rw [add_mul]; exact U.add_mem (ha x hx) (hb x hx)
  mul_mem' := by intro a b ha hb x hx; rw [mul_assoc]; exact ha _ (hb x hx)
  algebraMap_mem' := by intro s x hx; rw [←Algebra.smul_def]; exact U.smul_mem s hx

variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]

/-- A nonzero singular scalar in a subalgebra of the product supplies the
idempotent projecting onto the first factor. -/
theorem idempotent (S : Subalgebra F (K×H)) {x : K×H} (hx : x∈S) (nz : x≠0)
    (sing : x.1=0 ∨ x.2=0) : ((1,0) : K×H)∈S := by
  have pow1 {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] {a : L} (na : a≠0) :
      ∃ n : ℕ,0<n ∧ a^n=1 := by
    have h := SmallFieldProducts.stabilizes (⊤ : Submodule F L) na (fun _ _ => Submodule.mem_top)
    rw [finrank_top] at h
    have d := Module.finrank_pos (R:=F) (M:=L)
    refine ⟨_,?_,h⟩
    have : 1<2^(finrank F L) := one_lt_pow₀ (by decide) (by omega)
    omega
  rcases sing with z|z
  · have n : x.2≠0 := fun e => nz (Prod.ext z e)
    obtain ⟨q,pos,pow⟩ := pow1 n
    have eq : x^q=((0,1) : K×H) := Prod.ext (by change x.1^q=0; rw [z,zero_pow (by omega)]) pow
    have side : ((0,1) : K×H)∈S := eq ▸ S.pow_mem hx q
    have h := S.sub_mem S.one_mem side
    rwa [show (1 : K×H)-(0,1)=(1,0) by ext <;> simp] at h
  · have n : x.1≠0 := fun e => nz (Prod.ext e z)
    obtain ⟨q,pos,pow⟩ := pow1 n
    have eq : x^q=((1,0) : K×H) := Prod.ext pow (by change x.2^q=0; rw [z,zero_pow (by omega)])
    exact eq ▸ S.pow_mem hx q

theorem inject_first (S : Subalgebra F (K×H)) (no : ((1,0) : K×H)∉S) :
    Function.Injective (((AlgHom.fst F K H).comp S.val) : S→ₐ[F] K) := by
  intro x y eq
  by_contra ne
  have nz : (x.val-y.val)≠0 := fun e => ne (Subtype.ext (sub_eq_zero.mp e))
  exact no (idempotent S (S.sub_mem x.property y.property) nz (Or.inl (sub_eq_zero.mpr eq)))

theorem axis_bound (D : K→ₗ[F] W) (M : H→ₗ[F] W)
    (Z : Submodule F (K×H)) (sub : Z≤ker (D.coprod M))
    (idem : ((1,0) : K×H)∈stabilizer Z) :
    finrank F Z≤finrank F (ker D)+finrank F (ker M) := by
  have split (x : Z) : D x.val.1=0 ∧ M x.val.2=0 := by
    have proj := sub (idem x.val x.property)
    change D (1*x.val.1)+M (0*x.val.2)=0 at proj
    simp only [one_mul,zero_mul,map_zero,add_zero] at proj
    have h := sub x.property
    change D x.val.1+M x.val.2=0 at h
    exact ⟨proj,by rwa [proj,zero_add] at h⟩
  let f := (((LinearMap.fst F K H).comp Z.subtype).codRestrict (ker D) (fun x => (split x).1)).prod
    (((LinearMap.snd F K H).comp Z.subtype).codRestrict (ker M) (fun x => (split x).2))
  have inj : Function.Injective f := fun x y eq => Subtype.ext (Prod.ext
    (congrArg (fun z : ker D×ker M => z.1.val) eq) (congrArg (fun z : ker D×ker M => z.2.val) eq))
  simpa only [finrank_prod] using finrank_le_finrank_of_injective inj

/-- A subalgebra projecting injectively to a field is itself a finite
field. Its binary degree divides the degree of that field. -/
theorem degree_dvd {S : Subalgebra F (K×H)} (f : S→ₐ[F] K) (inj : Function.Injective f) :
    finrank F S∣finrank F K := by
  let : IsDomain S := Function.Injective.isDomain f inj
  let : Finite S := Module.finite_of_finite F
  let : Field S := (Finite.isField_of_domain S).toField
  let : Algebra S K := f.toRingHom.toAlgebra
  let : IsScalarTower F S K := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  exact ⟨finrank S K,(finrank_mul_finrank F S K).symm⟩

theorem stable_dvd (Z : Submodule F (K×H)) (S : Subalgebra F (K×H))
    (stable : S≤stabilizer Z) (f : S→ₐ[F] K) (inj : Function.Injective f) : finrank F S∣finrank F Z := by
  let : IsDomain S := Function.Injective.isDomain f inj
  let : Finite S := Module.finite_of_finite F
  let : Field S := (Finite.isField_of_domain S).toField
  let P : Submodule S (K×H) := {
    carrier := Z
    zero_mem' := Z.zero_mem
    add_mem' := Z.add_mem
    smul_mem' := fun s x hx => stable s.property x hx }
  have eq : P.restrictScalars F=Z := rfl
  have d : finrank F P=finrank F Z := rfl
  exact ⟨finrank S P,d.symm.trans (finrank_mul_finrank F S P).symm⟩

/-- A five-dimensional joint kernel cannot admit a nontrivial stabilizer:
a split kernel exceeds the two axis budgets, and a field stabilizer has
binary degree dividing both five and the degree of its first projection. -/
theorem five (D : K→ₗ[F] W) (M : H→ₗ[F] W) (deg : finrank F K=4 ∨ finrank F K=6)
    (small : finrank F (ker D)+finrank F (ker M)≤4)
    (Z : Submodule F (K×H)) (sub : Z≤ker (D.coprod M)) (dim : finrank F Z=5) :
    finrank F (stabilizer Z)≤1 := by
  let S := stabilizer Z
  have no : ((1,0) : K×H)∉S := by intro h; have := axis_bound D M Z sub h; omega
  let f := (AlgHom.fst F K H).comp S.val
  have inj : Function.Injective f := inject_first S no
  have both := Nat.dvd_gcd (stable_dvd Z S le_rfl f inj) (degree_dvd f inj)
  rw [dim] at both
  rcases deg with e|e <;> rw [e] at both <;> exact Nat.le_of_dvd (by decide : 0<1) both

#print axioms five
end
end ProductStabilizer51

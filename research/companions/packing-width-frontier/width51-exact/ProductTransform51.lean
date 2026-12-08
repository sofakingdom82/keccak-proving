import ProductStabilizer51

namespace ProductTransform51
noncomputable section
open Module LinearMap OddAlgebraRelations ProductStabilizer51
variable {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]

/-- Scaling by a unit embeds an input subspace into its product space. -/
theorem scale_bound (U W : Submodule F A) (b : Aˣ) (holds : ∀ x∈U,(b:A)*x∈W) : finrank F U≤finrank F W := by
  let f := ((Algebra.lmul F A (b:A)).comp U.subtype).codRestrict W (fun x => holds x.val x.property)
  apply finrank_le_finrank_of_injective (f:=f)
  intro x y eq
  have e : (b:A)*x.val=(b:A)*y.val := congrArg Subtype.val eq
  exact Subtype.ext (b.isUnit.mul_left_cancel e)

theorem saturated (U V W : Submodule F A) (b : Aˣ) (bv : (b:A)∈V)
    (full : finrank F W≤finrank F U) (prod : ∀ y∈V,∀ x∈U,y*x∈W) :
    finrank F V≤finrank F (stabilizer W) := by
  let f := ((Algebra.lmul F A (b:A)).comp U.subtype).codRestrict W (fun x => prod b bv x.val x.property)
  have inject : Function.Injective f := fun x y eq => Subtype.ext (b.isUnit.mul_left_cancel (congrArg Subtype.val eq))
  have size := finrank_le_finrank_of_injective inject
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F U=finrank F W)).mp inject
  apply scale_bound V (stabilizer W).toSubmodule b⁻¹
  intro v hv w hw
  obtain ⟨x,hx⟩ := onto ⟨w,hw⟩
  have eq : (b:A)*x.val=w := congrArg Subtype.val hx
  rw [←eq,show ((↑b⁻¹:A)*v)*((b:A)*x.val)=(↑b⁻¹:A)*(b:A)*(v*x.val) by ring,Units.inv_mul,one_mul]
  exact prod v hv x.val x.property

/-- The Kemperman transform preserves the sum of the dimensions even when
the translating multiplier is a zero divisor. The inequality suffices here. -/
theorem transform_rank (U V : Submodule F A) (f : A→ₗ[F] A) :
    finrank F U+finrank F V ≤ finrank F (U⊔V.map f : Submodule F A)+finrank F (V⊓U.comap f : Submodule F A) := by
  let Z := U⊔V.map f
  let P := U.comap Z.subtype
  let g := (f.comp V.subtype).codRestrict Z (fun x => (le_sup_right : V.map f≤Z) ⟨x.val,x.property,rfl⟩)
  let e := P.mkQ.comp g
  let B := V⊓U.comap f
  let lift : ker e→ₗ[F] B := (V.subtype.comp (ker e).subtype).codRestrict B (by
    intro x
    refine ⟨x.val.property,?_⟩
    exact (Submodule.Quotient.mk_eq_zero P).mp (show P.mkQ (g x.val)=0 from x.property))
  have k := finrank_le_finrank_of_injective (show Function.Injective lift from fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun t : B => t.val) h)))
  let inc := (U.inclusion (le_sup_left : U≤Z)).codRestrict P (fun x => x.property)
  have p := finrank_le_finrank_of_injective (show Function.Injective inc from fun x y h =>
    Subtype.ext (congrArg (fun t : P => t.val.val) h))
  have range := Submodule.finrank_le (range e)
  have rank := e.finrank_range_add_finrank_ker
  have quo := P.finrank_quotient_add_finrank
  change finrank F U+finrank F V≤finrank F Z+finrank F B
  omega

/-- At dimensions four and five, a split with two regular vectors is a
pair of scaled copies of one unital four-dimensional subalgebra, provided
a five-dimensional product space has a stabilizer of dimension at most two. -/
theorem subalgebra (U V W : Submodule F A) (a b : Aˣ) (au : (a:A)∈U) (bv : (b:A)∈V)
    (high : 8≤finrank F U+finrank F V) (low : finrank F W≤5)
    (terminal : finrank F W=5 → finrank F (stabilizer W)≤2)
    (prod : ∀ x∈U,∀ y∈V,x*y∈W) :
    ∃ S : Subalgebra F A,finrank F S=4 ∧ (∀ x∈U,(↑a⁻¹:A)*x∈S) ∧
      (∀ y∈V,(↑b⁻¹:A)*y∈S) ∧ (∀ z∈S,((a:A)*(b:A))*z∈W) := by
  have flip (y) (hy : y∈V) (x) (hx : x∈U) : y*x∈W := mul_comm x y ▸ prod x hx y hy
  have maxU := scale_bound U W b (flip b bv)
  have maxV := scale_bound V W a (prod a au)
  have lim (P Q : Submodule F A) (u : Aˣ) (uq : (u:A)∈Q) (mixed : ∀ y∈Q,∀ x∈P,y*x∈W)
      (size : 8≤finrank F P+finrank F Q) : finrank F P≤4 := by
    have upper := scale_bound P W u (mixed u uq)
    by_contra! many
    have eq : finrank F W=5 := by omega
    have sm := terminal eq
    have bound := saturated P Q W u uq (by omega) mixed
    omega
  have du : finrank F U=4 := by have := lim U V b bv flip high; have := lim V U a au prod (by omega); omega
  have dv : finrank F V=4 := by have := lim V U a au prod (by omega); omega
  have aligned (x : A) (hx : x∈U) (y : A) (hy : y∈V) : ((↑b⁻¹:A)*y)*x∈U := by
    let w := (↑b⁻¹:A)*x
    let f := Algebra.lmul F A w
    let P := U⊔V.map f
    let Q := V⊓U.comap f
    have q : (b:A)∈Q := by
      refine ⟨bv,?_⟩
      change ((↑b⁻¹:A)*x)*(b:A)∈U
      rwa [show ((↑b⁻¹:A)*x)*(b:A)=((↑b⁻¹:A)*(b:A))*x by ring,Units.inv_mul,one_mul]
    have mixed (z) (hz : z∈Q) (t) (ht : t∈P) : z*t∈W := by
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ht
      obtain ⟨r,hr,rfl⟩ := hv
      change z*(u+w*r)∈W
      rw [mul_add,mul_comm z u,show z*(w*r)=(w*z)*r by ring]
      exact W.add_mem (prod u hu z hz.1) (prod _ hz.2 r hr)
    have covers := transform_rank U V f
    have dimP := lim P Q b q mixed (high.trans covers)
    have eq : U=P := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have mem : w*y∈P := (le_sup_right : V.map f≤P) ⟨y,hy,rfl⟩
    rw [←eq] at mem
    exact (show w*y=((↑b⁻¹:A)*y)*x by dsimp [w]; ring) ▸ mem
  let T := V.map (Algebra.lmul F A (↑b⁻¹:A))
  have dt : finrank F T=4 := by
    have l := scale_bound V T b⁻¹ (fun y hy => ⟨y,hy,rfl⟩)
    have r := Submodule.finrank_map_le (Algebra.lmul F A (↑b⁻¹:A)) V
    change finrank F T≤finrank F V at r
    omega
  have tu (t : A) (ht : t∈T) (x : A) (hx : x∈U) : t*x∈U := by
    obtain ⟨y,hy,rfl⟩ := ht; exact aligned x hx y hy
  let g := ((Algebra.lmul F A (a:A)).comp T.subtype).codRestrict U (fun t => by
    change (a:A)*t.val∈U; rw [mul_comm]; exact tu _ t.property a au)
  have inj : Function.Injective g := fun x y e => Subtype.ext (a.isUnit.mul_left_cancel (congrArg Subtype.val e))
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dt.trans du.symm)).mp inj
  have into (x : A) (hx : x∈U) : (↑a⁻¹:A)*x∈T := by
    obtain ⟨t,h⟩ := onto ⟨x,hx⟩
    have eq : (a:A)*t.val=x := congrArg Subtype.val h
    rw [←eq,←mul_assoc,Units.inv_mul,one_mul]; exact t.property
  have one : (1:A)∈T := ⟨b,bv,Units.inv_mul b⟩
  let S : Subalgebra F A := {
    carrier := T
    zero_mem' := T.zero_mem
    add_mem' := T.add_mem
    one_mem' := one
    algebraMap_mem' := fun r => by
      change algebraMap F A r∈T
      simpa only [Algebra.smul_def,mul_one] using T.smul_mem r one
    mul_mem' := by
      intro t u ht hu
      have h := into _ (tu t ht _ (tu u hu a au))
      rwa [show (↑a⁻¹:A)*(t*(u*(a:A)))=((↑a⁻¹:A)*(a:A))*(t*u) by ring,Units.inv_mul,one_mul] at h }
  refine ⟨S,dt,into,fun y hy => ⟨y,hy,rfl⟩,?_⟩
  rintro t ⟨y,hy,rfl⟩
  change ((a:A)*(b:A))*((↑b⁻¹:A)*y)∈W
  rw [show ((a:A)*(b:A))*((↑b⁻¹:A)*y)=((↑b⁻¹:A)*(b:A))*((a:A)*y) by ring,Units.inv_mul,one_mul]
  exact prod _ au _ hy

#print axioms subalgebra
end
end ProductTransform51

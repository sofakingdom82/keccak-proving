import DecicGroup

namespace SmallProductTransform
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- If a scalar-stabilized subspace and the ambient field have coprime
nonzero cardinalities, the stabilizing scalar is one. -/
theorem trivial_stabilizer {P : Submodule F K} {w : K} (nw : w≠0)
    (cop : Nat.Coprime (2^(finrank F P)-1) (2^(finrank F K)-1))
    (closed : ∀ x∈P,w*x∈P) : w=1 := by
  have a := SmallFieldProducts.stabilizes P nw closed
  have b := SmallFieldProducts.stabilizes (⊤ : Submodule F K) nw (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at b
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)
  rw [cop.gcd_eq_one] at d
  simpa using orderOf_dvd_iff_pow_eq_one.mp d

theorem full_side (P Q W : Submodule F K)
    (cop : Nat.Coprime (2^(finrank F P)-1) (2^(finrank F K)-1))
    (low : finrank F W≤finrank F P) (products : ∀ a∈Q,∀ x∈P,a*x∈W) : finrank F Q≤1 := by
  by_contra! many
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  let L := SmallFieldProducts.scale P W a (products a aq)
  have inj : Function.Injective L := SmallFieldProducts.scale_inj P W an (products a aq)
  have size := finrank_le_finrank_of_injective inj
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F P=finrank F W)).mp inj
  have sub : Q≤Submodule.span F {a} := by
    intro b bq
    by_cases bn : b=0
    · rw [bn]; exact Submodule.zero_mem _
    have ratio := trivial_stabilizer (div_ne_zero bn an) cop (w:=b/a) (by
      intro x hx
      obtain ⟨y,hy⟩ := onto ⟨b*x,products b bq x hx⟩
      have ay : a*y.val=b*x := congrArg Subtype.val hy
      have rep : b/a*x=y.val := by field_simp; linear_combination -ay
      rw [rep]; exact y.property)
    rw [(div_eq_one_iff_eq an).mp ratio]; exact Submodule.subset_span (Set.mem_singleton _)
  have dim := Submodule.finrank_mono sub
  rw [finrank_span_singleton an] at dim
  omega

private def multiply (w : K) (nw : w≠0) : K ≃ₗ[F] K :=
  LinearEquiv.ofBijective (Algebra.lmul F K w)
    ⟨fun _ _ h => mul_left_cancel₀ nw h,fun y => ⟨w⁻¹*y,by change w*(w⁻¹*y)=y; field_simp⟩⟩

/-- A linear Kemperman transform. A nontrivial overlap of U and wV forces
wV into U when a larger transformed side would have a trivial stabilizer.
The transform follows Eliahou and Lecouvey, arXiv:0802.3523. -/
theorem aligned (U V W : Submodule F K) {m : ℕ} (large : 3≤m)
    (du : finrank F U=m) (dv : finrank F V=m) (dw : finrank F W≤m+1)
    (cop : Nat.Coprime (2^(m+1)-1) (2^(finrank F K)-1))
    (prod : ∀ x∈U,∀ y∈V,x*y∈W) {w b : K} (wn : w≠0) (bv : b∈V) (bn : b≠0) (overlap : w*b∈U) :
    ∀ y∈V,w*y∈U := by
  let T := multiply w wn
  let A := U ⊔ V.map T.toLinearMap
  let B := V ⊓ U.comap T.toLinearMap
  have bB : b∈B := ⟨bv,overlap⟩
  have products (y) (hy : y∈B) (x) (hx : x∈A) : y*x∈W := by
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,hv,rfl⟩ := ht
    change y*(u+w*v)∈W
    rw [mul_add,mul_comm y u,show y*(w*v)=(w*y)*v by ring]
    exact W.add_mem (prod u hu y hy.1) (prod _ hy.2 v hv)
  have bd := finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj A W bn (products b bB))
  have mapped : B.map T.toLinearMap=V.map T.toLinearMap ⊓ U := by
    change (V ⊓ U.comap T.toLinearMap).map T.toLinearMap=_
    rw [Submodule.map_inf _ T.injective,Submodule.map_comap_eq_of_surjective T.surjective]
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U (V.map T.toLinearMap)
  rw [inf_comm,←mapped,T.finrank_map_eq,T.finrank_map_eq] at dims
  change finrank F A+finrank F B=_ at dims
  have inside : U≤A := le_sup_left
  have equal : A=U := by
    by_contra ne
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inside (Ne.symm ne))
    have da : finrank F A=m+1 := by omega
    have thin := full_side A B W (da.symm ▸ cop) (by omega) products
    omega
  intro y hy
  have mem : T y∈A := (show V.map T.toLinearMap≤A from le_sup_right) ⟨y,hy,rfl⟩
  exact equal ▸ mem

/-- Both spaces in a small binary product are contained in scaled copies
of the Frobenius-fixed space of exponent 2^m. -/
theorem ratios (U V W : Submodule F K) {m : ℕ} (large : 3≤m)
    (du : finrank F U=m) (dv : finrank F V=m) (dw : finrank F W≤m+1)
    (cop : Nat.Coprime (2^(m+1)-1) (2^(finrank F K)-1))
    (prod : ∀ x∈U,∀ y∈V,x*y∈W) : ∃ a : K,a≠0 ∧ ∀ y∈V,(a⁻¹*y)^(2^m)=a⁻¹*y := by
  obtain ⟨a,ha,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F V))
  refine ⟨a,an,?_⟩
  intro y hy
  by_cases yn : y=0
  · simp [yn]
  have closed (x : K) (hx : x∈U) : (y/a)*x∈U := by
    by_cases xn : x=0
    · simp [xn]
    have hit : (x/a)*a∈U := by rwa [div_mul_cancel₀ _ an]
    have carry := aligned U V W large du dv dw cop prod (div_ne_zero xn an) ha an hit y hy
    rwa [show (x/a)*y=(y/a)*x by ring] at carry
  have power := SmallFieldProducts.stabilizes U (div_ne_zero yn an) closed
  rw [du] at power
  rw [mul_comm,←div_eq_mul_inv,show 2^m=(2^m-1)+1 by have := Nat.two_pow_pos m; omega,pow_succ,power,one_mul]

#print axioms ratios
end
end SmallProductTransform

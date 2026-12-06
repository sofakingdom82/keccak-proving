/-
The binary product algebras of field degrees (2,4,7) and (4,4,7) cannot
recover seven and eight coordinatewise products, respectively. The same exclusions
hold for saturated clean degree-13 residues and quadratic-free clean degree-15
residues. The critical-dimension associativity argument builds on PR 93.
sofakingdom82 with Codex assistance, December 2026.
-/
import PackingWidth41
import Mathlib.FieldTheory.Finiteness

namespace ShortLocalAlgebra
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit

/-- A cancellable basis image in a packing costs at least two dimensions for
each additional coordinate. The ambient algebra can have zero divisors. -/
theorem anchor_floor {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A] {k : ℕ}
    (E : V k→ₗ[F] A) (D : A→ₗ[F] V k) (law : ∀ x y,D (E x*E y)=x*y)
    (a : Fin k) (cancel : Function.Injective (fun z : A => E (unit a)*z)) : 2*k≤finrank F A+1 := by
  classical
  let u := fun i => E (unit i)
  have ei : Function.Injective E := by
    intro x y eq
    simpa using (law x 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y 1))
  have ds : Function.Surjective D := fun x => ⟨E x*E 1,by simpa using law x 1⟩
  let bit : V k→ₗ[F] F := LinearMap.proj a
  let H := ker bit
  have bs : Function.Surjective bit := by intro z; exact ⟨fun _ => z,rfl⟩
  have dh := bit.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr bs,finrank_top,finrank_self,finrank_fin_fun] at dh
  have dd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ds,finrank_top,finrank_fin_fun] at dd
  let mult := (Algebra.lmul F A (u a)).comp (E.comp H.subtype)
  have mk (x : H) : mult x∈ker D := by
    rw [LinearMap.mem_ker]
    change D (E (unit a)*E x.val)=0
    rw [law]
    funext t
    have zero : x.val a=0 := x.property
    by_cases eq : a=t
    · subst t; simp [unit,zero]
    · simp [unit,eq]
  let into := mult.codRestrict (ker D) mk
  have inject : Function.Injective into := by
    intro x y h
    exact Subtype.ext (ei (cancel (congrArg Subtype.val h)))
  have rank := LinearMap.finrank_le_finrank_of_injective inject
  change finrank F (ker bit)≤finrank F (ker D) at rank
  omega

variable {R K : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [Field K] [Algebra F K] [FiniteDimensional F K]

theorem product {k : ℕ} (J : Submodule F R) (nil : ∀ x∈J,∀ y∈J,x*y=0)
    (outside : ∀ x,x∉J → IsUnit x) {a b : ℕ} (cap : a+b<k)
    (leftCap : ¬PackA (a+1) R) (rightCap : ¬PackA (b+1) K) (size : finrank F (R×K)+1<2*k) :
    ¬PackA k (R×K) := by
  classical
  rintro ⟨E,D,law⟩
  let L := (LinearMap.fst F R K).comp E
  let P := (LinearMap.snd F R K).comp E
  let S := ker P
  let T := Submodule.comap L J
  have left : finrank F S≤a := by
    by_contra! big
    apply leftCap
    apply from_subspace S (L.comp S.subtype) (D.comp (LinearMap.inl F R K)) _ (by omega)
    intro x y
    have ex : P x.val=0 := x.property
    have ey : P y.val=0 := y.property
    have prod : (L x.val*L y.val,(0:K))=E x.val*E y.val := by
      apply Prod.ext
      · rfl
      · change 0=P x.val*P y.val
        rw [ex,ey,zero_mul]
    change D (L x.val*L y.val,0)=_
    rw [prod,law]
  have right : finrank F T≤b := by
    by_contra! big
    apply rightCap
    apply from_subspace T (P.comp T.subtype) (D.comp (LinearMap.inr F R K)) _ (by omega)
    intro x y
    have ex : L x.val∈J := x.property
    have ey : L y.val∈J := y.property
    have prod : ((0:R),P x.val*P y.val)=E x.val*E y.val := by
      apply Prod.ext
      · exact (nil _ ex _ ey).symm
      · rfl
    change D (0,P x.val*P y.val)=_
    rw [prod,law]
  by_cases anchor : ∃ i,P (unit i)≠0 ∧ L (unit i)∉J
  · obtain ⟨i,ri,li⟩ := anchor
    have cancel : Function.Injective (fun z : R×K => E (unit i)*z) := by
      intro x y xy
      apply Prod.ext
      · exact (outside _ li).mul_left_cancel (congrArg Prod.fst xy)
      · exact mul_left_cancel₀ ri (congrArg Prod.snd xy)
    exact (Nat.not_le_of_gt size) (anchor_floor E D law i cancel)
  · have cover : S⊔T=⊤ := by
      apply top_unique
      intro x _
      rw [←sum_unit x]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      by_cases z : P (unit i)=0
      · exact (le_sup_left : S≤S⊔T) (show unit i∈S from z)
      · have hit : L (unit i)∈J := by by_contra out; exact anchor ⟨i,z,out⟩
        exact (le_sup_right : T≤S⊔T) (show unit i∈T from hit)
    have dims := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [cover,finrank_top,finrank_fin_fun] at dims
    omega


/-- In dimension six, the product of binary fields of degrees two and four
cannot carry four recoverable diagonal products. -/
theorem quadratic_quartic {A B : Type} [Field A] [Algebra F A] [FiniteDimensional F A]
    [Field B] [Algebra F B] [FiniteDimensional F B] (a : finrank F A=2) (b : finrank F B=4) :
    ¬PackA 4 (A×B) := by
  let J : Submodule F A := ⊥
  apply product (a:=1) (b:=2) J
  · intro x hx y _
    rw [(Submodule.mem_bot F).mp hx,zero_mul]
  · intro x hx
    exact isUnit_iff_ne_zero.mpr (fun h => hx ((Submodule.mem_bot F).mpr h))
  · decide
  · intro p
    have z := FieldLocalCapacity.elementary p
    change 2*2≤finrank F A+1 at z
    omega
  · intro p
    have z := FieldLocalCapacity.elementary p
    change 2*3≤finrank F B+1 at z
    omega
  · rw [Module.finrank_prod,a,b]; decide

end
end ShortLocalAlgebra

namespace CubedQuadratic
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

/-- Below the cancellable-anchor threshold every basis image lies in the
nonunits. A small subspace containing those images cannot also contain a
nonzero square-zero element. -/
theorem no_small_local {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A] {k : ℕ}
    (J : Submodule F A) (outside : ∀ z,z∉J → IsUnit z) (short : finrank F A+1<2*k)
    (small : finrank F J≤k) (nil : ∃ z : J,z≠0 ∧ z.val*z.val=0) : ¬PackA k A := by
  rintro ⟨E,D,law⟩
  have ei : Function.Injective E := by
    intro x y eq
    simpa using (law x 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y 1))
  have basis (i : Fin k) : E (unit i)∈J := by
    by_contra notMem
    have z := ShortLocalAlgebra.anchor_floor E D law i (fun _ _ eq => (outside _ notMem).mul_left_cancel eq)
    omega
  have into (x : V k) : E x∈J := by
    rw [←sum_unit x,map_sum]
    apply J.sum_mem
    intro i _
    rw [map_smul]
    exact J.smul_mem _ (basis i)
  let L := E.codRestrict J into
  have inj : Function.Injective L := fun _ _ eq => ei (congrArg Subtype.val eq)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_fin_fun] at le
  have dims : finrank F (V k)=finrank F J := by rw [finrank_fin_fun]; omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  obtain ⟨z,nz,sq⟩ := nil
  obtain ⟨x,ex⟩ := onto z
  have hit : E x=z.val := congrArg Subtype.val ex
  have p := law x x
  rw [hit,sq,map_zero] at p
  have zero : x=0 := by
    funext i
    exact mul_self_eq_zero.mp (congrFun p.symm i)
  apply nz
  rw [←ex,zero,map_zero]

def reduce (q : P) : AdjoinRoot (q^3) →ₐ[F] AdjoinRoot q :=
  AdjoinRoot.algHomOfDvd F _ _ (by exact dvd_pow_self q (by decide : 3≠0))

theorem reduce_mk (q z : P) : reduce q (AdjoinRoot.mk (q^3) z)=AdjoinRoot.mk q z := by
  change (aeval (AdjoinRoot.root q)) z=AdjoinRoot.mk q z
  exact AdjoinRoot.aeval_eq z

theorem obstruction {q : P} (irr : Irreducible q) (degree : q.natDegree=2) :
    ¬PackA 4 (AdjoinRoot (q^3)) := by
  let mq := Packing37.monic₂ irr.ne_zero
  letI : Fact (Irreducible q) := ⟨irr⟩
  letI : FiniteDimensional F (AdjoinRoot (q^3)) := (mq.pow 3).finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot q) := mq.finite_adjoinRoot
  have da : finrank F (AdjoinRoot (q^3))=6 := by
    have h : finrank F (AdjoinRoot (q^3))=(q^3).natDegree := finrank_quotient_span_eq_natDegree
    rw [h,natDegree_pow,degree]
  have db : finrank F (AdjoinRoot q)=2 := finrank_quotient_span_eq_natDegree.trans degree
  let L := (reduce q).toLinearMap
  have onto : Function.Surjective L := by
    intro y
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective y
    exact ⟨AdjoinRoot.mk (q^3) a,reduce_mk q a⟩
  have dims := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,da,db] at dims
  refine no_small_local (ker L) ?_ (by omega) (by omega) ?_
  · intro x hx
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    have nz : reduce q (AdjoinRoot.mk (q^3) a)≠0 := hx
    rw [reduce_mk,Ne,AdjoinRoot.mk_eq_zero] at nz
    have cop : IsCoprime (q^3) a := (irr.coprime_iff_not_dvd.mpr nz).pow_left
    obtain ⟨s,t,eq⟩ := cop
    have inv := congrArg (AdjoinRoot.mk (q^3)) eq
    simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_one] at inv
    exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans inv⟩
  · let y := AdjoinRoot.mk (q^3) (q^2)
    have mem : y∈ker L := by
      change reduce q (AdjoinRoot.mk (q^3) (q^2))=0
      rw [reduce_mk,AdjoinRoot.mk_eq_zero]
      exact dvd_pow_self q (by decide : 2≠0)
    refine ⟨⟨y,mem⟩,?_,?_⟩
    · intro zero
      have eq : AdjoinRoot.mk (q^3) (q^2)=0 := congrArg Subtype.val zero
      have bad := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp eq) (pow_ne_zero 2 irr.ne_zero)
      rw [natDegree_pow,natDegree_pow,degree] at bad
      omega
    · change AdjoinRoot.mk (q^3) (q^2)*AdjoinRoot.mk (q^3) (q^2)=0
      rw [←map_mul,AdjoinRoot.mk_eq_zero,←pow_add]
      exact pow_dvd_pow q (by decide)

end
end CubedQuadratic

namespace QuadraticLayer
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

/-- In a two-dimensional field, a linear map which kills u² and all uT
also kills TT. -/
theorem kill_products {K W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (dim : finrank F K=2)
    (L : K→ₗ[F] W) (u : K) (nz : u≠0) (sq : L (u*u)=0) (T : Set K)
    (kill : ∀ x∈T,L (u*x)=0) (x y : K) (hx : x∈T) (hy : y∈T) : L (x*y)=0 := by
  classical
  by_cases all : ker L=⊤
  · exact LinearMap.mem_ker.mp (all ▸ (Submodule.mem_top : x*y∈(⊤ : Submodule F K)))
  have rank := L.finrank_range_add_finrank_ker
  have small : finrank F (ker L)<2 := by
    by_contra! high
    exact all (Submodule.eq_top_of_finrank_eq (by omega))
  let a : ker L := ⟨u*u,sq⟩
  have an : a≠0 := fun eq => (mul_ne_zero nz nz) (congrArg Subtype.val eq)
  have positive : 0<finrank F (ker L) := Module.finrank_pos_iff.mpr ⟨⟨a,0,an⟩⟩
  have one : finrank F (ker L)=1 := by omega
  have shape (z : K) (hz : z∈T) : z=0 ∨ z=u := by
    let b : ker L := ⟨u*z,kill z hz⟩
    obtain ⟨s,hs⟩ := exists_smul_eq_of_finrank_eq_one one an b
    have bits : ∀ c : F,c=0 ∨ c=1 := by decide
    rcases bits s with zero|unit
    · rw [zero,zero_smul] at hs
      have eq : u*z=0 := congrArg Subtype.val hs.symm
      exact Or.inl ((mul_eq_zero.mp eq).resolve_left nz)
    · rw [unit,one_smul] at hs
      exact Or.inr (mul_left_cancel₀ nz (congrArg Subtype.val hs.symm))
  rcases shape x hx with rfl|rfl <;> rcases shape y hy with rfl|rfl <;> simp [sq]

def coeff {q : P} (mon : q.Monic) : AdjoinRoot (q^3)→ₗ[F] AdjoinRoot q :=
  (AdjoinRoot.mkₐ q).toLinearMap.comp ((divByMonicHom q).comp (AdjoinRoot.modByMonicHom (mon.pow 3)))

def embed {q : P} (mon : q.Monic) : AdjoinRoot q→ₗ[F] AdjoinRoot (q^3) :=
  (AdjoinRoot.mkₐ (q^3)).toLinearMap.comp ((Algebra.lmul F P (q^2)).comp (AdjoinRoot.modByMonicHom mon))

theorem embed_mk {q : P} (mon : q.Monic) (a : P) :
    embed mon (AdjoinRoot.mk q a)=AdjoinRoot.mk (q^3) (q^2*a) := by
  change AdjoinRoot.mk (q^3) (q^2*AdjoinRoot.modByMonicHom mon (AdjoinRoot.mk q a))=_
  rw [AdjoinRoot.modByMonicHom_mk]
  have eq : q^2*(a %ₘ q)+q^3*(a /ₘ q)=q^2*a := by
    calc _ = q^2*((a %ₘ q)+q*(a /ₘ q)) := by ring
         _ = _ := by rw [modByMonic_add_div]
  rw [←eq,map_add,map_mul (AdjoinRoot.mk (q^3)) (q^3),AdjoinRoot.mk_self,zero_mul,add_zero]

theorem decompose {q : P} (mon : q.Monic) (x : AdjoinRoot (q^3)) (hx : CubedQuadratic.reduce q x=0) :
    ∃ a : P,x=AdjoinRoot.mk (q^3) (q*a) ∧ coeff mon x=AdjoinRoot.mk q a := by
  let b := AdjoinRoot.modByMonicHom (mon.pow 3) x
  have rep : AdjoinRoot.mk (q^3) b=x := AdjoinRoot.mk_leftInverse _ x
  have van : AdjoinRoot.mk q b=0 := by rw [←CubedQuadratic.reduce_mk,rep,hx]
  obtain ⟨a,ea⟩ := AdjoinRoot.mk_eq_zero.mp van
  refine ⟨a,ea ▸ rep.symm,?_⟩
  change AdjoinRoot.mk q (b /ₘ q)=_
  rw [ea,mul_divByMonic_cancel_left _ mon]

theorem product {q : P} (mon : q.Monic) {x y : AdjoinRoot (q^3)}
    (hx : CubedQuadratic.reduce q x=0) (hy : CubedQuadratic.reduce q y=0) :
    x*y=embed mon (coeff mon x*coeff mon y) := by
  obtain ⟨a,xa,xc⟩ := decompose mon x hx
  obtain ⟨b,yb,yc⟩ := decompose mon y hy
  rw [xc,yc,←map_mul,embed_mk,xa,yb,←map_mul]
  congr 1
  ring

end
end QuadraticLayer

namespace CoordinatePartition
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {k : ℕ} (p : Fin k→Prop)

def space : Submodule F (V k) where
  carrier := {x | ∀ i,¬p i → x i=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy i h; change x i+y i=0; rw [hx i h,hy i h,add_zero]
  smul_mem' := by intro a x hx i h; change a • x i=0; rw [hx i h,smul_zero]

def mask : V k→ₗ[F] V k := by
  classical
  exact LinearMap.pi fun i => if p i then LinearMap.proj i else 0

theorem mask_apply (x : V k) (i : Fin k) :
    mask p x i=@ite F (p i) (Classical.propDecidable _) (x i) 0 := by
  classical
  unfold mask
  by_cases h : p i <;> simp [h]

theorem from_units {A : Type} [AddCommGroup A] [Module F A] (L : V k→ₗ[F] A)
    (kill : ∀ i,p i → L (unit i)=0) (x : V k) (hx : x∈space p) : L x=0 := by
  classical
  rw [←sum_unit x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hit : p i
  · rw [kill i hit,smul_zero]
  · rw [hx i hit,zero_smul]

theorem dims : finrank F (space p)+finrank F (space fun i => ¬p i)=k := by
  classical
  let S := space p
  let T := space fun i => ¬p i
  have inf : S⊓T=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot F).mpr
    funext i
    by_cases hit : p i
    · exact hx.2 i (not_not.mpr hit)
    · exact hx.1 i hit
  have sup : S⊔T=⊤ := by
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨mask p x,?_,mask (fun i => ¬p i) x,?_,?_⟩
    · intro i h; simp [mask_apply,h]
    · intro i h; simp [mask_apply,h]
    · funext i
      change mask p x i+mask _ x i=x i
      by_cases h : p i <;> simp [mask_apply,h]
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [inf,sup,finrank_bot,finrank_top,finrank_fin_fun,add_zero] at h
  exact h.symm

theorem mixed (x y : V k) (a : x∈space p) (b : y∈space fun i => ¬p i) :
    x*y=0 := by
  funext i; change x i*y i=0
  by_cases h : p i
  · rw [b i (not_not.mpr h),mul_zero]
  · rw [a i h,zero_mul]

theorem same (x y : V k) (a : x∈space p) : mask p (x*y)=x*y := by
  classical
  funext i
  by_cases h : p i <;> simp [mask_apply,h]
  simp [a i h]

theorem opposite (x y : V k) (a : x∈space p) : mask (fun i => ¬p i) (x*y)=0 := by
  classical
  funext i
  by_cases h : p i <;> simp [mask_apply,h]
  simp [a i h]

end
end CoordinatePartition

namespace CubedSeptic
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
open CoordinatePartition (space mask)
abbrev P := Polynomial F
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem field_pair {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A]
    (da : finrank F A=2) (dk : finrank F K=7) (cap : ¬PackA 4 K) : ¬PackA 5 (A×K) := by
  let J : Submodule F A := ⊥
  refine SplitAtEquality.separate (a:=1) (b:=3) J ?_ ?_ (by decide) (by decide) ?_ cap ?_
  · intro x hx y _; rw [(Submodule.mem_bot F).mp hx,zero_mul]
  · intro x hx; exact isUnit_iff_ne_zero.mpr (fun h => hx ((Submodule.mem_bot F).mpr h))
  · intro h
    have bound := FieldLocalCapacity.elementary h
    change 2*2≤finrank F A+1 at bound
    omega
  · rw [Module.finrank_prod,da,dk]

theorem no_anchor {R : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    (size : finrank F (R×K)+1=2*7) (cap : ¬PackA 4 R)
    (E : V 7→ₗ[F] R×K) (D : R×K→ₗ[F] V 7) (law : ∀ x y,D (E x*E y)=x*y)
    (i : Fin 7) (left : IsUnit (E (unit i)).1) (right : (E (unit i)).2≠0) : False := by
  let L := (LinearMap.fst F R K).comp E
  let P := (LinearMap.snd F R K).comp E
  have small : finrank F (ker P)≤3 := by
    by_contra! high
    apply cap
    apply from_subspace (ker P) (L.comp (ker P).subtype) (D.comp (LinearMap.inl F R K)) _ (by omega)
    intro x y
    have zx : P x.val=0 := x.property
    have eq : (L x.val*L y.val,(0:K))=E x.val*E y.val := by
      apply Prod.ext
      · rfl
      · change 0=P x.val*P y.val; rw [zx,zero_mul]
    change D (L x.val*L y.val,0)=_
    rw [eq,law]
  have cancel : Function.Injective (fun z : R×K => E (unit i)*z) := by
    intro x y h
    exact Prod.ext (left.mul_left_cancel (congrArg Prod.fst h)) (mul_left_cancel₀ right (congrArg Prod.snd h))
  have rel := relation size E D law i cancel
  have proj : Relation (fun j => P (unit j)) i := by
    intro j t diff
    rcases rel j t diff with h|h|h|h
    · exact Or.inl (congrArg Prod.snd h)
    · exact Or.inr (Or.inl (congrArg Prod.snd h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd h)))
  have low := OddAlgebraRelations.bound P i proj
  have rank := P.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rank
  omega

theorem outside {q : P} (irr : Irreducible q) (x : AdjoinRoot (q^3))
    (nz : CubedQuadratic.reduce q x≠0) : IsUnit x := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [CubedQuadratic.reduce_mk,Ne,AdjoinRoot.mk_eq_zero] at nz
  have cop : IsCoprime (q^3) a := (irr.coprime_iff_not_dvd.mpr nz).pow_left
  obtain ⟨s,t,eq⟩ := cop
  have inv := congrArg (AdjoinRoot.mk (q^3)) eq
  simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_one] at inv
  exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans inv⟩

/-- The group whose septic component is nonzero has only a quadratic
correction term once the first component is divisible by q. -/
theorem effective {q : P} (mon : q.Monic) (E : V 7→ₗ[F] AdjoinRoot (q^3)×K)
    (D : AdjoinRoot (q^3)×K→ₗ[F] V 7) (law : ∀ x y,D (E x*E y)=x*y)
    (T : Submodule F (V 7)) (nilp : ∀ x∈T,CubedQuadratic.reduce q (E x).1=0)
    (r : ℕ) (room : r≤finrank F T) : PackA r (AdjoinRoot q×K) := by
  let L := (LinearMap.fst F (AdjoinRoot (q^3)) K).comp E
  let P := (LinearMap.snd F (AdjoinRoot (q^3)) K).comp E
  let e := ((QuadraticLayer.coeff mon).comp L).prod P
  let back := ((QuadraticLayer.embed mon).comp (LinearMap.fst F (AdjoinRoot q) K)).prod (LinearMap.snd F (AdjoinRoot q) K)
  apply from_subspace T (e.comp T.subtype) (D.comp back) _ room
  intro x y
  change D (QuadraticLayer.embed mon (QuadraticLayer.coeff mon (E x.val).1*QuadraticLayer.coeff mon (E y.val).1),P x.val*P y.val)=_
  rw [←QuadraticLayer.product mon (nilp x.val x.property) (nilp y.val y.property)]
  exact law x.val y.val

theorem residual {q : P} [Fact (Irreducible q)] [FiniteDimensional F (AdjoinRoot q)]
    (mon : q.Monic) (two : finrank F (AdjoinRoot q)=2)
    (E : V 7→ₗ[F] AdjoinRoot (q^3)×K) (D : AdjoinRoot (q^3)×K→ₗ[F] V 7)
    (law : ∀ x y,D (E x*E y)=x*y) (p : Fin 7→Prop)
    (left : ∀ x∈space p,(E x).2=0)
    (right : ∀ x∈space (fun i => ¬p i),CubedQuadratic.reduce q (E x).1=0)
    (three : 3≤finrank F (space p)) (four : 4≤finrank F (space fun i => ¬p i)) : PackA 4 K := by
  classical
  let S := space p
  let T := space fun i => ¬p i
  let L := (LinearMap.fst F (AdjoinRoot (q^3)) K).comp E
  let P := (LinearMap.snd F (AdjoinRoot (q^3)) K).comp E
  let A := (CubedQuadratic.reduce q).toLinearMap.comp (L.comp S.subtype)
  have nz : ∃ u : S,u≠0 ∧ A u=0 := by
    by_contra! none
    have inj : Function.Injective A := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (by
      intro u hu
      apply (Submodule.mem_bot F).mpr
      by_contra n
      exact none u n hu))
    have b := LinearMap.finrank_le_finrank_of_injective inj
    change finrank F (space p)≤finrank F (AdjoinRoot q) at b
    omega
  obtain ⟨u,un,ur⟩ := nz
  let a := QuadraticLayer.coeff mon (L u.val)
  let Z := mask (fun i => ¬p i)
  let C := Z.comp (D.comp ((LinearMap.inl F (AdjoinRoot (q^3)) K).comp (QuadraticLayer.embed mon)))
  have nilu : CubedQuadratic.reduce q (L u.val)=0 := ur
  have pu : P u.val=0 := left u.val u.property
  have recover (y : V 7) (hy : CubedQuadratic.reduce q (L y)=0) :
      D (QuadraticLayer.embed mon (a*QuadraticLayer.coeff mon (L y)),0)=u.val*y := by
    have eq : (QuadraticLayer.embed mon (a*QuadraticLayer.coeff mon (L y)),(0:K))= E u.val*E y := by
      apply Prod.ext
      · exact (QuadraticLayer.product mon nilu hy).symm
      · change 0=P u.val*P y; rw [pu,zero_mul]
    rw [eq,law]
  have an : a≠0 := by
    intro zero
    have bad := recover u.val nilu
    change D (QuadraticLayer.embed mon (a*a),0)=u.val*u.val at bad
    rw [zero,zero_mul,map_zero] at bad
    change D 0=_ at bad
    rw [map_zero] at bad
    apply un; apply Subtype.ext; funext i
    exact mul_self_eq_zero.mp (congrFun bad.symm i)
  have square : C (a*a)=0 := by
    change Z (D (QuadraticLayer.embed mon (a*a),0))=0
    rw [recover u.val nilu]
    exact CoordinatePartition.opposite p _ _ u.property
  let group : T→AdjoinRoot q := fun y => QuadraticLayer.coeff mon (L y.val)
  have mixed (z) (hz : z∈Set.range group) : C (a*z)=0 := by
    obtain ⟨y,rfl⟩ := hz
    change Z (D (QuadraticLayer.embed mon (a*QuadraticLayer.coeff mon (L y.val)),0))=0
    rw [recover y.val (right _ y.property),CoordinatePartition.mixed p _ _ u.property y.property,map_zero]
  apply from_subspace T (P.comp T.subtype) (Z.comp (D.comp (LinearMap.inr F (AdjoinRoot (q^3)) K))) _ four
  intro x y
  have gone := QuadraticLayer.kill_products two C a an square (Set.range group) mixed (group x) (group y) ⟨x,rfl⟩ ⟨y,rfl⟩
  change Z (D (QuadraticLayer.embed mon (group x*group y),0))=0 at gone
  have split : E x.val*E y.val=(QuadraticLayer.embed mon (group x*group y),0)+(0,P x.val*P y.val) := by
    apply Prod.ext
    · change L x.val*L y.val=QuadraticLayer.embed mon (group x*group y)+0
      rw [add_zero]; exact QuadraticLayer.product mon (right _ x.property) (right _ y.property)
    · change P x.val*P y.val=0+P x.val*P y.val; rw [zero_add]
  have keep := congrArg Z (law x.val y.val)
  rw [split,map_add,map_add,gone,zero_add,CoordinatePartition.same (fun i => ¬p i) _ _ x.property] at keep
  exact keep

end
end CubedSeptic

namespace CubedSepticBound
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
open CoordinatePartition (space)
abbrev P := Polynomial F

theorem bound {q : P} (irr : Irreducible q) (degree : q.natDegree=2)
    {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (seven : finrank F K=7) (fieldCap : ¬PackA 4 K) :
    ¬PackA 7 (AdjoinRoot (q^3)×K) := by
  classical
  rintro ⟨E,D,law⟩
  let mon := Packing37.monic₂ irr.ne_zero
  letI : Fact (Irreducible q) := ⟨irr⟩
  letI : FiniteDimensional F (AdjoinRoot q) := mon.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot (q^3)) := (mon.pow 3).finite_adjoinRoot
  have two : finrank F (AdjoinRoot q)=2 := finrank_quotient_span_eq_natDegree.trans degree
  have size : finrank F (AdjoinRoot (q^3)×K)+1=2*7 := by
    have d : finrank F (AdjoinRoot (q^3))=(q^3).natDegree := finrank_quotient_span_eq_natDegree
    rw [Module.finrank_prod,d,natDegree_pow,degree,seven]
  let L := (LinearMap.fst F (AdjoinRoot (q^3)) K).comp E
  let P := (LinearMap.snd F (AdjoinRoot (q^3)) K).comp E
  let p (i : Fin 7) := P (unit i)=0
  have left (x) (hx : x∈space p) : (E x).2=0 := CoordinatePartition.from_units p P (fun _ hi => hi) x hx
  have right (x) (hx : x∈space fun i => ¬p i) : CubedQuadratic.reduce q (E x).1=0 := by
    apply CoordinatePartition.from_units (fun i => ¬p i) ((CubedQuadratic.reduce q).toLinearMap.comp L) _ x hx
    intro i hi
    by_contra nz
    exact CubedSeptic.no_anchor size (CubedQuadratic.obstruction irr degree) E D law i (CubedSeptic.outside irr _ nz) hi
  have small : finrank F (space p)≤3 := by
    by_contra! high
    apply CubedQuadratic.obstruction irr degree
    apply from_subspace (space p) (L.comp (space p).subtype) (D.comp (LinearMap.inl F (AdjoinRoot (q^3)) K)) _ (by omega)
    intro x y
    have eq : (L x.val*L y.val,(0:K))=E x.val*E y.val := by
      apply Prod.ext
      · rfl
      · change 0=(E x.val).2*(E y.val).2; rw [left x.val x.property,zero_mul]
    change D (L x.val*L y.val,0)=_
    rw [eq,law]
  have narrow : finrank F (space fun i => ¬p i)≤4 := by
    by_contra! high
    exact CubedSeptic.field_pair two seven fieldCap
      (CubedSeptic.effective mon E D law _ right 5 (by omega))
  have dims := CoordinatePartition.dims p
  exact fieldCap (CubedSeptic.residual mon two E D law p left right (by omega) (by omega))

end
end CubedSepticBound

namespace PrimaryFactorBounds
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

def capacity (d : ℕ) := if d≤5 then (d+1)/2 else d/2

theorem field {a : P} (ia : Irreducible a) [Fact (Irreducible a)] :
    ¬PackA (capacity a.natDegree+1) (AdjoinRoot a) := by
  intro h
  let mon := Packing37.monic₂ ia.ne_zero
  letI : FiniteDimensional F (AdjoinRoot a) := mon.finite_adjoinRoot
  by_cases large : 4≤capacity a.natDegree+1
  · have bad := FieldLocalCapacity.residue_field a mon large h
    unfold capacity at bad
    split_ifs at bad <;> omega
  · have bad := FieldLocalCapacity.elementary h
    have size : finrank F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
    change 2*(capacity a.natDegree+1)≤finrank F (AdjoinRoot a)+1 at bad
    rw [size] at bad
    unfold capacity at bad large
    split_ifs at bad large <;> omega

theorem two_fields {k : ℕ} {a b : P} (ia : Irreducible a) (ib : Irreducible b)
    (total : a.natDegree+b.natDegree+1=2*k) (apart : IsCoprime a b)
    (short : capacity a.natDegree+3<k) (sum : capacity a.natDegree+capacity b.natDegree<k)
    (p : NonicResidual.Residue k (a*b)) : False := by
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  let ma := Packing37.monic₂ ia.ne_zero
  let mb := Packing37.monic₂ ib.ne_zero
  letI : FiniteDimensional F (AdjoinRoot a) := ma.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have da : finrank F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
  have db : finrank F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  let J : Submodule F (AdjoinRoot a) := ⊥
  refine SplitAtEquality.separate J ?_ ?_ short sum (field ia) (field ib) ?_ (FieldLocalCapacity.transport _ _ ma mb apart p)
  · intro x hx y _; rw [(Submodule.mem_bot F).mp hx,zero_mul]
  · intro x hx; exact isUnit_iff_ne_zero.mpr (fun h => hx ((Submodule.mem_bot F).mpr h))
  · rwa [Module.finrank_prod,da,db]

theorem square {a : P} (ia : Irreducible a) :
    ¬PackA (a.natDegree+1) (AdjoinRoot (a^2)) := by
  rintro ⟨E,D,law⟩
  let L := (RepeatedQuadratic.reduce a).toLinearMap.comp E
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have zero : RepeatedQuadratic.reduce a (E x)=0 := hx
    have z := law x x
    rw [RepeatedQuadratic.nil zero zero,map_zero] at z
    apply (Submodule.mem_bot F).mpr
    funext i
    exact mul_self_eq_zero.mp (congrFun z.symm i)
  letI : FiniteDimensional F (AdjoinRoot a) := (Packing37.monic₂ ia.ne_zero).finite_adjoinRoot
  have d : finrank F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
  have bad := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_fin_fun,d] at bad
  omega

theorem square_field {k : ℕ} {a b : P} (ia : Irreducible a) (ib : Irreducible b)
    (total : a.natDegree*2+b.natDegree+1=2*k) (apart : IsCoprime (a^2) b)
    (short : a.natDegree+3<k) (sum : a.natDegree+capacity b.natDegree<k)
    (p : NonicResidual.Residue k ((a^2)*b)) : False := by
  letI : Fact (Irreducible b) := ⟨ib⟩
  let ma := Packing37.monic₂ ia.ne_zero
  let mb := Packing37.monic₂ ib.ne_zero
  letI : FiniteDimensional F (AdjoinRoot (a^2)) := (ma.pow 2).finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have da : finrank F (AdjoinRoot (a^2))=(a^2).natDegree := finrank_quotient_span_eq_natDegree
  have db : finrank F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  refine SplitAtEquality.separate (ker (RepeatedQuadratic.reduce a).toLinearMap)
    (fun _ hx _ hy => RepeatedQuadratic.nil hx hy) (fun _ hx => RepeatedQuadratic.outside ia hx)
    short sum (square ia) (field ib) ?_ (FieldLocalCapacity.transport _ _ (ma.pow 2) mb apart p)
  rw [Module.finrank_prod,da,db,natDegree_pow]
  omega

theorem cube_seven {q b : P} (iq : Irreducible q) (ib : Irreducible b) (two : q.natDegree=2) (seven : b.natDegree=7)
    (p : NonicResidual.Residue 7 ((q^3)*b)) : False := by
  letI : Fact (Irreducible b) := ⟨ib⟩
  let mq := Packing37.monic₂ iq.ne_zero
  let mb := Packing37.monic₂ ib.ne_zero
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have db : finrank F (AdjoinRoot b)=7 := finrank_quotient_span_eq_natDegree.trans seven
  have cop := (UndecicCapacity.cop_of_lt iq.ne_zero ib (by omega)).pow_left (m:=3)
  have no : ¬PackA 4 (AdjoinRoot b) := by intro h; have z := FieldLocalCapacity.residue_field b mb (by decide) h; omega
  exact CubedSepticBound.bound iq two db no (FieldLocalCapacity.transport _ _ (mq.pow 3) mb cop p)

end
end PrimaryFactorBounds

namespace LargeFactorShapes
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors ThirteenCapacity

theorem ordered {g : P} (nz : g≠0) (pos : 0<g.natDegree) (red : ¬Irreducible g) :
    ∃ a b : P,g=a*b ∧ a∣g ∧ b∣g ∧ a≠0 ∧ b≠0 ∧ 0<a.natDegree ∧ a.natDegree≤b.natDegree ∧
      a.natDegree+b.natDegree=g.natDegree := by
  obtain ⟨a,b,eq,pa,pb⟩ := split nz pos red
  have z := nz; rw [eq] at z
  have az := left_ne_zero_of_mul z; have bz := right_ne_zero_of_mul z
  have sum := congrArg natDegree eq; rw [natDegree_mul az bz] at sum
  have af : a∣g := ⟨b,eq⟩; have bf : b∣g := ⟨a,eq.trans (mul_comm ..)⟩
  rcases le_total a.natDegree b.natDegree with h|h
  · exact ⟨a,b,eq,af,bf,az,bz,pa,h,sum.symm⟩
  · exact ⟨b,a,eq.trans (mul_comm ..),bf,af,bz,az,pb,h,by omega⟩

theorem quadratic_degree : Q.p.natDegree=2 := by
  have lo : 2≤Q.p.natDegree := by
    apply le_natDegree_of_ne_zero
    change (val quadratic).coeff 2≠0
    rw [coeff_val]
    decide
  have w := wQ; unfold wt at w; omega

theorem quartic {g : P} (nz : g≠0) (dg : g.natDegree=4) (no : NoOdd g) :
    Irreducible g ∨ g=Q.p^2 := by
  by_cases ig : Irreducible g
  · exact Or.inl ig
  obtain ⟨a,b,eq,af,bf,az,bz,pa,ab,sum⟩ := ordered nz (by omega) ig
  have na := no a af; have nb := no b bf
  have da : a.natDegree=2 := by omega
  have db : b.natDegree=2 := by omega
  have aQ := UndecicCapacity.quadratic_eq (irr az (Or.inl da) (fun t f => no t (f.trans af))) da
  have bQ := UndecicCapacity.quadratic_eq (irr bz (Or.inl db) (fun t f => no t (f.trans bf))) db
  exact Or.inr (by rw [eq,aQ,bQ,pow_two])

def Triple (g : P) (first : ℕ) := ∃ a b c : P,g=a*b*c ∧ a.natDegree=first ∧ b.natDegree=4 ∧
    c.natDegree=7 ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ a≠b

theorem thirteen {z : Divisor} (w : wt z=13) (cl : Clear z) (pack : NonicResidual.Residue 7 z.p) : Triple z.p 2 := by
  obtain ⟨deg,no⟩ := clean cl
  by_cases has : Q.p∣z.p
  swap
  · exact (no_thirteen w cl has pack).elim
  have dq := quadratic_degree
  have iq := irr Q.nz (Or.inl dq) (fun t f => no t (f.trans has))
  obtain ⟨g,eq⟩ := has
  have nz := z.nz; rw [eq] at nz
  have gn := right_ne_zero_of_mul nz
  have sum := congrArg natDegree eq; rw [natDegree_mul Q.nz gn] at sum
  have dg : g.natDegree=11 := by omega
  have gf : g∣z.p := ⟨Q.p,eq.trans (mul_comm ..)⟩
  have ng : NoOdd g := fun t f => no t (f.trans gf)
  rw [eq] at pack
  by_cases ig : Irreducible g
  · exact (PrimaryFactorBounds.two_fields iq ig (by omega) (UndecicCapacity.cop_of_lt Q.nz ig (by omega))
      (by simp [dq,PrimaryFactorBounds.capacity]) (by simp [dq,dg,PrimaryFactorBounds.capacity]) pack).elim
  obtain ⟨a,b,ab,af,bf,az,bz,pa,le,ds⟩ := ordered gn (by omega) ig
  have na := ng a af; have nb := ng b bf
  have na' : NoOdd a := fun t f => ng t (f.trans af)
  have nb' : NoOdd b := fun t f => ng t (f.trans bf)
  have opts : a.natDegree=2 ∨ a.natDegree=4 := by omega
  rw [ab] at pack
  rcases opts with da|da
  · have db : b.natDegree=9 := by omega
    have aQ := UndecicCapacity.quadratic_eq (irr az (Or.inl da) na') da
    rw [aQ] at pack
    rcases nine bz db nb' with ib|⟨u,v,uv,du,dv,iu,iv,_⟩
    · have p : NonicResidual.Residue 7 ((Q.p^2)*b) := by simpa [pow_two,mul_assoc] using pack
      exact (PrimaryFactorBounds.square_field iq ib (by omega) ((UndecicCapacity.cop_of_lt Q.nz ib (by omega)).pow_left)
        (by omega) (by simp [dq,db,PrimaryFactorBounds.capacity]) p).elim
    · have uQ := UndecicCapacity.quadratic_eq iu du
      rw [uv,uQ] at pack
      have p : NonicResidual.Residue 7 ((Q.p^3)*v) := by simpa [pow_succ,mul_assoc] using pack
      exact (PrimaryFactorBounds.cube_seven iq iv dq dv p).elim
  · have db : b.natDegree=7 := by omega
    have ib := irr bz (Or.inr db) nb'
    rcases quartic az da na' with ia|sq
    · exact ⟨Q.p,a,b,by rw [eq,ab,mul_assoc],dq,da,db,iq,ia,ib,fun e => by rw [e] at dq; omega⟩
    · rw [sq] at pack
      have p : NonicResidual.Residue 7 ((Q.p^3)*b) := by simpa [pow_succ,mul_assoc] using pack
      exact (PrimaryFactorBounds.cube_seven iq ib dq db p).elim

end
end LargeFactorShapes

namespace LargeFactorShapes
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors ThirteenCapacity

theorem quartic_pair {g a b c : P} (eq : g=a*b*c) (da : a.natDegree=4) (db : b.natDegree=4)
    (dc : c.natDegree=7) (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c)
    (pack : NonicResidual.Residue 8 g) : Triple g 4 := by
  by_cases same : a=b
  · subst b
    rw [eq,←pow_two] at pack
    have cop := (UndecicCapacity.cop_of_lt ia.ne_zero ic (by omega)).pow_left (m:=2)
    exact (PrimaryFactorBounds.square_field ia ic (by omega) cop (by omega)
      (by simp [da,dc,PrimaryFactorBounds.capacity]) pack).elim
  · exact ⟨a,b,c,eq,da,db,dc,ia,ib,ic,same⟩

theorem fifteen {z : Divisor} (w : wt z=15) (cl : Clear z) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 8 z.p) : Triple z.p 4 := by
  obtain ⟨deg,no⟩ := clean cl
  have tiny := small_factors z.nz no free
  by_cases iz : Irreducible z.p
  · have impossible := Width53.field (by decide : 4≤8) iz pack
    omega
  obtain ⟨a,b,eq,af,bf,az,bz,pa,ab,sum⟩ := ordered z.nz (by omega) iz
  have na := tiny a af; have nb := tiny b bf
  have na' : NoSmall a := fun t f => tiny t (f.trans af)
  have nb' : NoSmall b := fun t f => tiny t (f.trans bf)
  have opt : a.natDegree=4 ∨ a.natDegree=6 ∨ a.natDegree=7 := by omega
  have ia := prime az na' (by omega)
  by_cases ib : Irreducible b
  · rw [eq] at pack
    have cop := UndecicCapacity.cop_of_lt az ib (by omega)
    exact (PrimaryFactorBounds.two_fields ia ib (by omega) cop
      (by rcases opt with h|h|h <;> simp [h,PrimaryFactorBounds.capacity])
      (by rcases opt with h|h|h
          · have other : b.natDegree=11 := by omega
            simp [h,other,PrimaryFactorBounds.capacity]
          · have other : b.natDegree=9 := by omega
            simp [h,other,PrimaryFactorBounds.capacity]
          · have other : b.natDegree=8 := by omega
            simp [h,other,PrimaryFactorBounds.capacity]) pack).elim
  obtain ⟨u,v,uv,uf,vf,uz,vz,pu,le,ds⟩ := ordered bz (by omega) ib
  have nu := nb' u uf; have nv := nb' v vf
  have du : u.natDegree=4 := by omega
  have dv : v.natDegree=4 ∨ v.natDegree=7 := by omega
  have iu := prime uz (fun t f => nb' t (f.trans uf)) (Or.inl du)
  have iv := prime vz (fun t f => nb' t (f.trans vf)) (by omega)
  rcases dv with h|h
  · exact quartic_pair (a:=u) (b:=v) (c:=a) (by rw [eq,uv,mul_comm a]) du h (by omega) iu iv ia pack
  · exact quartic_pair (a:=a) (b:=u) (c:=v) (by rw [eq,uv,mul_assoc]) (by omega) du h ia iu iv pack

end
end LargeFactorShapes

namespace FactorRankBounds
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
variable {k n : ℕ} {A R : Type} [CommRing A] [Algebra F A] [CommRing R] [Algebra F R]

/-- Both the encoder and decoder at one factor must carry the deficit of the complementary factor. -/
theorem bounds (P : V k→ₗ[F] A) (E : V k→ₗ[F] R) (L : A→ₗ[F] V k) (D : R→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+D (E x*E y)=x*y) (cap : ¬PackA (n+1) R) :
    k≤n+finrank F (range P) ∧ k≤n+finrank F (range L) := by
  classical
  constructor
  · have rank := P.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at rank
    by_contra! small
    apply cap
    apply from_subspace (ker P) (E.comp (ker P).subtype) D _ (by omega)
    intro x y
    have z : P x.val=0 := x.property
    simpa [z] using law x.val y.val
  · let S := range L
    obtain ⟨pick,t,ht⟩ := PackingCoordinates.select S.subtype Subtype.val_injective
    let coordinates : V k →ₗ[F] V (finrank F S) := LinearMap.pi fun i => LinearMap.proj (pick i)
    let retract := S.subtype.comp (t.symm.toLinearMap.comp coordinates)
    let Q := (LinearMap.id : V k→ₗ[F] V k)-retract
    have selected (s : S) : coordinates s.val=t s := by
      funext j; exact (ht s j).symm
    have vanish (x : A) : Q (L x)=0 := by
      let s : S := ⟨L x,⟨x,rfl⟩⟩
      change s.val-(t.symm (coordinates s.val)).val=0
      rw [selected,t.symm_apply_apply,sub_self]
    have keep (x : V k) (hx : coordinates x=0) : Q x=x := by
      change x-(t.symm (coordinates x)).val=x
      rw [hx,map_zero,Submodule.coe_zero,sub_zero]
    have rank := coordinates.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at rank
    have upper := Submodule.finrank_le (range coordinates)
    rw [finrank_fin_fun] at upper
    by_contra! small
    change n+finrank F S<k at small
    apply cap
    apply from_subspace (ker coordinates) (E.comp (ker coordinates).subtype) (Q.comp D) _ (by omega)
    intro x y
    have hx : coordinates x.val=0 := x.property
    have closed : coordinates (x.val*y.val)=0 := by
      funext j
      change x.val (pick j)*y.val (pick j)=0
      have zero : x.val (pick j)=0 := congrFun hx j
      rw [zero,zero_mul]
    have h := congrArg Q (law x.val y.val)
    rw [map_add,vanish,zero_add,keep _ closed] at h
    exact h

end
end FactorRankBounds

namespace SmallFieldProducts
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem stabilizes (S : Submodule F K) {w : K} (nw : w≠0) (closed : ∀ x∈S,w*x∈S) :
    w^(2^(finrank F S)-1)=1 := by
  classical
  let basis := Module.finBasis F S
  letI : Fintype S := Fintype.ofEquiv _ basis.equivFun.toEquiv.symm
  let N := {x : S // x≠0}
  letI : Fintype N := inferInstanceAs (Fintype {x : S // x≠0})
  let f (x : N) : N := ⟨⟨w*x.val.val,closed _ x.val.property⟩,fun eq => (mul_ne_zero nw (fun h => x.property (Subtype.ext h))) (congrArg Subtype.val eq)⟩
  have inj : Function.Injective f := fun x y eq => Subtype.ext (Subtype.ext (mul_left_cancel₀ nw (congrArg (fun v : N => v.val.val) eq)))
  let perm := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let value (x : N) := x.val.val
  have prod := perm.prod_comp value
  change (∏ x : N,w*value x)=∏ x : N,value x at prod
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at prod
  have nz : (∏ x : N,value x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x _ h => x.property (Subtype.ext h))
  have eq : w^(Fintype.card N)=1 := mul_right_cancel₀ nz (prod.trans (one_mul _).symm)
  have card : Fintype.card S=2^(finrank F S) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr basis.equivFun.toEquiv
  have cn : Fintype.card N=2^(finrank F S)-1 := by
    change Fintype.card {x : S // ¬x=0}=_
    rw [Fintype.card_subtype_compl,card]; simp
  rwa [cn] at eq

theorem fixed {S : Submodule F K} (three : finrank F S=3) (degree : finrank F K=4 ∨ finrank F K=7)
    {w : K} (nw : w≠0) (closed : ∀ x∈S,w*x∈S) : w=1 := by
  have small := stabilizes S nw closed
  rw [three] at small
  change w^7=1 at small
  have big := stabilizes (⊤ : Submodule F K) nw (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at big
  rcases degree with d|d <;> rw [d] at big
  · change w^15=1 at big
    rw [show 15=7*2+1 by decide,pow_succ,pow_mul,small,one_pow,one_mul] at big
    exact big
  · change w^127=1 at big
    rw [show 127=7*18+1 by decide,pow_succ,pow_mul,small,one_pow,one_mul] at big
    exact big

def scale (S W : Submodule F K) (a : K) (h : ∀ x∈S,a*x∈W) : S→ₗ[F] W :=
  ((Algebra.lmul F K a).comp S.subtype).codRestrict W (fun x => h x.val x.property)

theorem scale_inj (S W : Submodule F K) {a : K} (ha : a≠0) (h : ∀ x∈S,a*x∈W) :
    Function.Injective (scale S W a h) := fun _ _ eq => Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val eq))

theorem one_side (P Q W : Submodule F K) (degree : finrank F K=4 ∨ finrank F K=7)
    (dim : finrank F P=3) (small : finrank F W≤3)
    (products : ∀ a∈Q,∀ x∈P,a*x∈W) : finrank F Q≤1 := by
  by_contra! many
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  let L := scale P W a (products a aq)
  have inj : Function.Injective L := scale_inj P W an (products a aq)
  have size := LinearMap.finrank_le_finrank_of_injective inj
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F P=finrank F W)).mp inj
  have all (b : K) (bq : b∈Q) (bn : b≠0) : b=a := by
    have eq := fixed dim degree (div_ne_zero bn an) (w:=b/a) (by
      intro x hx
      obtain ⟨y,hy⟩ := onto ⟨b*x,products b bq x hx⟩
      have ay : a*y.val=b*x := congrArg Subtype.val hy
      have rep : b/a*x=y.val := by field_simp; linear_combination -ay
      rw [rep]; exact y.property)
    exact (div_eq_one_iff_eq an).mp eq
  have sub : Q≤Submodule.span F {a} := by
    intro x hx
    by_cases z : x=0
    · rw [z]; exact Submodule.zero_mem _
    · rw [all _ hx z]; exact Submodule.subset_span (Set.mem_singleton _)
  have bound := Submodule.finrank_mono sub
  rw [finrank_span_singleton an] at bound
  omega

theorem limit (P Q W : Submodule F K) (degree : finrank F K=4 ∨ finrank F K=7)
    (np : P≠⊥) (nq : Q≠⊥) (small : finrank F W≤3) (products : ∀ a∈Q,∀ x∈P,a*x∈W) :
    finrank F P+finrank F Q≤4 := by
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nq
  obtain ⟨b,bp,bn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot np
  have flip (x) (hx : x∈P) (y) (hy : y∈Q) : x*y∈W := mul_comm y x ▸ products y hy x hx
  have lp := LinearMap.finrank_le_finrank_of_injective (scale_inj P W an (products a aq))
  have lq := LinearMap.finrank_le_finrank_of_injective (scale_inj Q W bn (flip b bp))
  by_cases p : finrank F P=3
  · have h := one_side P Q W degree p small products; omega
  by_cases q : finrank F Q=3
  · have h := one_side Q P W degree q small flip; omega
  omega

end
end SmallFieldProducts

namespace FieldSupportTypes
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {k : ℕ} {K W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem same_line (L : K→ₗ[F] W) (small : finrank F (ker L)≤1) {a b : K}
    (an : a≠0) (bn : b≠0) (az : L a=0) (bz : L b=0) : a=b := by
  let u : ker L := ⟨a,az⟩
  let v : ker L := ⟨b,bz⟩
  have un : u≠0 := fun eq => an (congrArg Subtype.val eq)
  have pos := (Submodule.one_le_finrank_iff (S:=ker L)).2 (fun eq => an ((Submodule.mem_bot F).mp (eq ▸ (show a∈ker L from az))))
  obtain ⟨c,eq⟩ := exists_smul_eq_of_finrank_eq_one (by omega : finrank F (ker L)=1) un v
  have bits : ∀ c : F,c=0 ∨ c=1 := by decide
  rcases bits c with z|z
  · rw [z,zero_smul] at eq; exact (bn (congrArg Subtype.val eq.symm)).elim
  · rw [z,one_smul] at eq; exact congrArg Subtype.val eq

theorem two_values (E : V k→ₗ[F] K) (a b : K) (h : ∀ i,E (unit i)=0 ∨ E (unit i)=a ∨ E (unit i)=b) :
    finrank F (range E)≤2 := by
  let L : (Fin 2→F) →ₗ[F] K := (LinearMap.proj 0).smulRight a+(LinearMap.proj 1).smulRight b
  have aL : a∈range L := ⟨![1,0],by simp [L]⟩
  have bL : b∈range L := ⟨![0,1],by simp [L]⟩
  have sub : range E≤range L := by
    rintro _ ⟨x,rfl⟩; rw [←sum_unit x,map_sum]
    apply (range L).sum_mem
    intro i _
    rw [map_smul]
    apply (range L).smul_mem
    rcases h i with z|z|z <;> rw [z]
    · exact (range L).zero_mem
    · exact aL
    · exact bL
  have size := LinearMap.finrank_range_le L
  rw [finrank_fin_fun] at size
  exact (Submodule.finrank_mono sub).trans size

/-- In a critical packing, every nonzero column in a small field has the same support type. -/
theorem coherent {ι : Type} (tag : Fin k→ι) (E : V k→ₗ[F] K) (L : K→ₗ[F] W)
    (cross : ∀ i j,tag i≠tag j → L (E (unit i)*E (unit j))=0)
    (size : (finrank F (ker L)=0) ∨ (finrank F (ker L)≤1 ∧ 3≤finrank F (range E))) :
    ∀ i j,E (unit i)≠0 → E (unit j)≠0 → tag i=tag j := by
  intro i j ni nj
  by_contra diff
  have zero := cross i j diff
  rcases size with dim|⟨dim,high⟩
  · exact (mul_ne_zero ni nj) ((Submodule.mem_bot F).mp (Submodule.finrank_eq_zero.mp dim ▸ (show E (unit i)*E (unit j)∈ker L from zero)))
  · have compare (s t r : Fin k) (ns : E (unit s)≠0) (nt : E (unit t)≠0) (nr : E (unit r)≠0)
        (st : tag s≠tag t) (sr : tag s≠tag r) : E (unit t)=E (unit r) :=
      mul_left_cancel₀ ns (same_line L dim (mul_ne_zero ns nt) (mul_ne_zero ns nr) (cross s t st) (cross s r sr))
    have low := two_values E (E (unit i)) (E (unit j)) (by
      intro t
      by_cases z : E (unit t)=0
      · exact Or.inl z
      by_cases ti : tag t=tag i
      · exact Or.inr (Or.inl (compare j t i nj z ni (fun h => diff (ti.symm.trans h.symm)) (Ne.symm diff)))
      · exact Or.inr (Or.inr (compare i t j ni z nj (Ne.symm ti) diff)))
    omega

end
end FieldSupportTypes

namespace SmallFieldGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {k a : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem supported_mul (x : V k) (i : Fin k) : x*unit i=x i • unit i := by
  funext j; by_cases h : i=j
  · subst j; simp [unit]
  · simp [unit,h]

theorem unit_mem {p : Fin k→Prop} {i : Fin k} (hi : p i) : unit i∈space p := by
  intro j hj
  have ne : i≠j := fun e => hj (e ▸ hi)
  simp [unit,ne]

theorem space_le {p : Fin k→Prop} (S : Submodule F (V k)) (all : ∀ i,p i → unit i∈S) : space p≤S := by
  intro x hx
  rw [←sum_unit x]
  apply S.sum_mem
  intro i _
  by_cases pi : p i
  · exact S.smul_mem _ (all i pi)
  · rw [hx i pi,zero_smul]; exact S.zero_mem

theorem limits (p : Fin k→Prop) (i₀ : Fin k) (hi : p i₀) (U : Submodule F (V k))
    (P : V k→ₗ[F] K) (L : K→ₗ[F] V k) (aSize : a=1 ∨ a=2) (deg : finrank F K=2*a)
    (inGroup : U≤space p) (dim : finrank F U=a) (high : a<finrank F (range P))
    (short : finrank F (ker L)<a) (nz : ∀ i,p i → P (unit i)≠0)
    (pure : ∀ u∈U,∀ x,L (P u*P x)=u*x) :
    finrank F (space p)≤a+1 ∧ range L≤space p := by
  classical
  let R := U.map P
  have pinj : Function.Injective (P.comp U.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    have z : P u.val=0 := hu
    have eq := pure u.val u.property 1
    rw [z,zero_mul,map_zero,mul_one] at eq
    exact (Submodule.mem_bot F).mpr (Subtype.ext eq.symm)
  have rd : finrank F R=a := by
    have eq := LinearMap.finrank_range_of_inj pinj
    rwa [dim,LinearMap.range_comp,Submodule.range_subtype] at eq
  have covered (i) (pi : p i) : ∃ u∈U,u i≠0 := by
    by_contra! missing
    have mul (x) (hx : x∈R) : P (unit i)*x∈ker L := by
      obtain ⟨v,hv,rfl⟩ := hx
      rw [LinearMap.mem_ker,mul_comm,pure v hv,supported_mul,missing v hv,zero_smul]
    have low := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj R (ker L) (nz i pi) mul)
    omega
  have inc := space_le (range L) (p:=p) (by
    intro i pi
    obtain ⟨u,hu,nonzero⟩ := covered i pi
    have bits : ∀ c : F,c=0 ∨ c=1 := by decide
    refine ⟨P u*P (unit i),?_⟩
    rw [pure u hu,supported_mul,(bits (u i)).resolve_left nonzero,one_smul])
  have low := Submodule.finrank_mono inc
  have rank := L.finrank_range_add_finrank_ker
  constructor
  · by_contra! big
    have two : a=2 := by omega
    have trivial : ker L=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have inj := LinearMap.ker_eq_bot.mp trivial
    let ev := (LinearMap.proj i₀ : V k→ₗ[F] F).comp U.subtype
    have inject : Function.Injective ev := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro u hu
      have z : u.val i₀=0 := hu
      have eq := pure u.val u.property (unit i₀)
      rw [supported_mul,z,zero_smul,←L.map_zero] at eq
      have non := (mul_eq_zero.mp (inj eq)).resolve_right (nz i₀ hi)
      have zero : (P.comp U.subtype) u=(P.comp U.subtype) 0 := by simpa using non
      exact (Submodule.mem_bot F).mpr (pinj zero)
    have bound := LinearMap.finrank_le_finrank_of_injective inject
    rw [finrank_self] at bound
    omega
  · let J := ker ((mask (fun i => ¬p i)).comp L)
    have mul (v) (hv : v∈range P) (u) (hu : u∈R) : v*u∈J := by
      obtain ⟨x,rfl⟩ := hv; obtain ⟨y,hy,rfl⟩ := hu
      change mask _ (L (P x*P y))=0
      rw [mul_comm,pure y hy]
      exact CoordinatePartition.opposite p y x (inGroup hy)
    have full : J=⊤ := by
      by_contra proper
      have less : finrank F J<finrank F K := by
        by_contra! ge; exact proper (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le J) ge))
      rcases aSize with one|two
      · obtain ⟨u,hu,un⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F R))
        have prod (v) (hv : v∈range P) : u*v∈J := mul_comm v u ▸ mul v hv u hu
        have bd := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj (range P) J un prod)
        omega
      · have bd := SmallFieldProducts.limit R (range P) J (Or.inl (by omega))
          (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) (by omega) mul
        omega
    rintro _ ⟨v,rfl⟩ i ni
    have h : v∈J := full ▸ Submodule.mem_top
    have eq : mask (fun i => ¬p i) (L v)=0 := h
    simpa [mask_apply,ni] using congrFun eq i

end
end SmallFieldGroup

namespace SharedSeptic
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split_rank (S : Submodule F (V k)) (C : V k→ₗ[F] K) :
    ∃ U : Submodule F (V k), U≤S ∧ U≤ker C ∧
      finrank F U+finrank F (S.map C)=finrank F S := by
  let M := C.comp S.subtype
  let T := ker M
  let U := T.map S.subtype
  refine ⟨U,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · rintro _ ⟨x,hx,rfl⟩; exact hx
  · have inj : Function.Injective (S.subtype.comp T.subtype) := by
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have eq := LinearMap.finrank_range_of_inj inj
    rw [LinearMap.range_comp,Submodule.range_subtype] at eq
    have rank := M.finrank_range_add_finrank_ker
    change finrank F (range (C.comp S.subtype))+finrank F T=finrank F S at rank
    rw [LinearMap.range_comp,Submodule.range_subtype] at rank
    change finrank F (T.map S.subtype)+finrank F (S.map C)=_
    omega

/-- The fields A and B are used on disjoint groups of inputs, with the septic
field shared across the groups. At the critical dimension the A group has
one septic direction, and its entire small decoder takes values on that group. -/
theorem group (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+4) (small : a=1 ∨ a=2) (deg : finrank F A=2*a) (seven : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (high : a<finrank F (range P))
    (low : finrank F (ker L)<a) (room : finrank F (ker D)≤3)
    (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (ci : C (unit i)≠0) (cj : C (unit j)≠0)
    (present : ∀ t,p t → P (unit t)≠0)
    (away : ∀ t,¬p t → P (unit t)=0) (inside : ∀ t,p t → Q (unit t)=0) :
    finrank F (space p)=a+1 ∧ finrank F ((space p).map C)=1 ∧ range L≤space p := by
  classical
  let S := space p
  let T := space fun t => ¬p t
  have qz (x) (hx : x∈S) : Q x=0 := from_units p Q inside x hx
  have pz (x) (hx : x∈T) : P x=0 := from_units (fun t => ¬p t) P away x hx
  obtain ⟨U,us,uk,ur⟩ := split_rank S C
  obtain ⟨V',vt,vk,vr⟩ := split_rank T C
  have pureA (u) (hu : u∈U) (x) : L (P u*P x)=u*x := by
    have z : C u=0 := uk hu
    simpa [qz u (us hu),z] using law u x
  have pureB (u) (hu : u∈V') (x) : M (Q u*Q x)=u*x := by
    have z : C u=0 := vk hu
    simpa [pz u (vt hu),z] using law u x
  have uCap : finrank F U≤a := by
    by_contra! big
    exact capA (from_subspace U (P.comp U.subtype) L (fun x y => pureA x.val x.property y.val) big)
  have vCap : finrank F V'≤b := by
    by_contra! big
    exact capB (from_subspace V' (Q.comp V'.subtype) M (fun x y => pureB x.val x.property y.val) big)
  have iMem : C (unit i)∈S.map C := ⟨unit i,SmallFieldGroup.unit_mem pi,rfl⟩
  have jMem : C (unit j)∈T.map C := ⟨unit j,SmallFieldGroup.unit_mem (p:=fun t => ¬p t) nj,rfl⟩
  have nonS : S.map C≠⊥ := fun eq => ci ((Submodule.mem_bot F).mp (eq ▸ iMem))
  have nonT : T.map C≠⊥ := fun eq => cj ((Submodule.mem_bot F).mp (eq ▸ jMem))
  have bound := SmallFieldProducts.limit (S.map C) (T.map C) (ker D) (Or.inr seven) nonS nonT room (by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨u,hu,rfl⟩
    rw [mem_ker,mul_comm]
    simpa [pz v hv,qz u hu,CoordinatePartition.mixed p u v hu hv] using law u v)
  have add : finrank F S+finrank F T=k := CoordinatePartition.dims p
  have pos := Submodule.one_le_finrank_iff.mpr nonS
  have ⟨maxSize,support⟩ := SmallFieldGroup.limits p i pi U P L small deg us (by omega) high low present pureA
  change finrank F S≤a+1 at maxSize
  exact ⟨by change finrank F S=_; omega,by change finrank F (S.map C)=_; omega,support⟩

end
end SharedSeptic

namespace ResidualCoordinates
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k r a : ℕ} {A K : Type} [Field A] [Field K] [Algebra F A] [Algebra F K] [FiniteDimensional F K]

theorem dim (p : Fin k→Prop) [DecidablePred p] : finrank F (space p)=(Finset.univ.filter p).card := by
  classical
  let S := space p
  let I := Finset.univ.filter p
  let L : S→ₗ[F] (I→F) := LinearMap.pi fun i => (LinearMap.proj i.val).comp S.subtype
  have inj : Function.Injective L := by
    intro x y h
    apply Subtype.ext; funext i
    by_cases hi : p i
    · exact congrFun h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    · rw [x.property i hi,y.property i hi]
  have onto : Function.Surjective L := by
    intro f
    let x : V k := fun i => if hi : i∈I then f ⟨i,hi⟩ else 0
    have hx : x∈S := by
      intro i hi
      have ni : i∉I := fun h => hi (Finset.mem_filter.mp h).2
      simp [x,ni]
    refine ⟨⟨x,hx⟩,?_⟩
    funext i
    change x i.val=f i
    simp [x,i.property]
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using (LinearEquiv.ofBijective L ⟨inj,onto⟩).finrank_eq

theorem one_output (p : Fin k→Prop) (i : Fin k) (pi : p i) (P : V k→ₗ[F] A) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (D : K→ₗ[F] V k) (room : a+1≤finrank F (space p)) (cap : ¬PackA (a+1) A)
    (support : range L≤space p) (line : finrank F ((space p).map C)=1)
    (nz : ∀ t,p t → C (unit t)≠0) (law : ∀ x∈space p,∀ y∈space p,L (P x*P y)+D (C x*C y)=x*y) :
    ∃ j : Fin k,p j ∧ D (C (unit j)*C (unit j))∈space p ∧ D (C (unit j)*C (unit j)) j=1 := by
  classical
  let S := space p
  let c := C (unit i)
  have nc : c≠0 := nz i pi
  let g : S.map C := ⟨c,unit i,SmallFieldGroup.unit_mem pi,rfl⟩
  have gn : g≠0 := fun eq => nc (congrArg Subtype.val eq)
  have bits : ∀ d : F,d=0 ∨ d=1 := by decide
  have xs (x) (hx : x∈S) : C x=0 ∨ C x=c := by
    let u : S.map C := ⟨C x,x,hx,rfl⟩
    obtain ⟨d,eq⟩ := exists_smul_eq_of_finrank_eq_one line gn u
    rcases bits d with z|z
    · rw [z,zero_smul] at eq; exact Or.inl (congrArg Subtype.val eq.symm)
    · rw [z,one_smul] at eq; exact Or.inr (congrArg Subtype.val eq.symm)
  have value : D (c*c)≠0 := by
    intro bad
    apply cap
    apply from_subspace S (P.comp S.subtype) L _ room
    intro x y
    have h := law x.val x.property y.val y.property
    rcases xs _ x.property with z|z <;> rcases xs _ y.property with t|t <;> simpa [z,t,bad] using h
  have h := law _ (SmallFieldGroup.unit_mem pi) _ (SmallFieldGroup.unit_mem pi)
  have supp : D (c*c)∈S := by
    have eq : D (c*c)=unit i*unit i-L (P (unit i)*P (unit i)) := eq_sub_of_add_eq' h
    rw [eq,SmallFieldGroup.supported_mul]
    exact S.sub_mem (S.smul_mem _ (SmallFieldGroup.unit_mem pi)) (support ⟨_,rfl⟩)
  have some : ∃ j,D (c*c) j≠0 := by by_contra! all; exact value (funext all)
  obtain ⟨j,hj⟩ := some
  have pj : p j := by by_contra n; exact hj (supp j n)
  have eq := (xs (unit j) (SmallFieldGroup.unit_mem pj)).resolve_left (nz j pj)
  exact ⟨j,pj,eq ▸ supp,eq ▸ (bits (D (c*c) j)).resolve_left hj⟩

theorem map_from_units {W : Type} [AddCommGroup W] [Module F W] (L M : V r→ₗ[F] W)
    (same : ∀ i,L (unit i)=M (unit i)) (x) : L x=M x := by
  rw [←sum_unit x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _; rw [map_smul,map_smul,same]

theorem basis_packing (u : Fin r→K) (D : K→ₗ[F] V r)
    (tests : ∀ i j,D (u i*u j)=unit i*unit j) : PackA r K := by
  classical
  let E : V r→ₗ[F] K := ∑ i,(LinearMap.proj i).smulRight (u i)
  have e (i : Fin r) : E (unit i)=u i := by
    simp [E,LinearMap.sum_apply,unit]
  refine ⟨E,D,?_⟩
  intro x y
  have col (i : Fin r) (v : V r) : D (E (unit i)*E v)=unit i*v := by
    apply map_from_units ((D.comp (Algebra.lmul F K (E (unit i)))).comp E) (Algebra.lmul F (V r) (unit i)) _ v
    intro j
    change D (E (unit i)*E (unit j))=_
    rw [e,e]; exact tests i j
  rw [mul_comm (E x) (E y),mul_comm x y]
  apply map_from_units ((D.comp (Algebra.lmul F K (E y))).comp E) (Algebra.lmul F (V r) y) _ x
  intro i
  change D (E y*E (unit i))=y*unit i
  rw [mul_comm (E y),mul_comm y]; exact col i y

end
end ResidualCoordinates

namespace SepticFour
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F K]

theorem spare (p q : Fin k→Prop) (dis : ∀ i,p i → ¬q i)
    (room : finrank F (space p)+finrank F (space q)+2≤k) :
    ∃ s t : Fin k,s≠t ∧ ¬p s ∧ ¬q s ∧ ¬p t ∧ ¬q t := by
  classical
  let X := Finset.univ.filter p
  let Y := Finset.univ.filter q
  have apart : Disjoint X Y := Finset.disjoint_left.mpr (fun i hi he => dis i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp he).2)
  have card := Finset.card_sdiff_of_subset (Finset.subset_univ (X∪Y))
  rw [Finset.card_union_of_disjoint apart,Finset.card_univ,Fintype.card_fin] at card
  have x : finrank F (space p)=X.card := ResidualCoordinates.dim p
  have y : finrank F (space q)=Y.card := ResidualCoordinates.dim q
  obtain ⟨s,hs,t,ht,st⟩ := Finset.one_lt_card.mp (by omega : 1<(Finset.univ\(X∪Y)).card)
  simpa [X,Y,and_assoc] using (show ∃ s t : Fin k,s≠t ∧ s∉X∪Y ∧ t∉X∪Y from ⟨s,t,st,(Finset.mem_sdiff.mp hs).2,(Finset.mem_sdiff.mp ht).2⟩)

theorem recover (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p q : Fin k→Prop) (dis : ∀ i,p i → ¬q i)
    (smallA : ∀ i,¬p i → P (unit i)=0) (smallB : ∀ i,¬q i → Q (unit i)=0)
    (room : finrank F (space p)+finrank F (space q)+2≤k)
    (left : ∃ i,p i ∧ D (C (unit i)*C (unit i))∈space p ∧ D (C (unit i)*C (unit i)) i=1)
    (right : ∃ j,q j ∧ D (C (unit j)*C (unit j))∈space q ∧ D (C (unit j)*C (unit j)) j=1) : PackA 4 K := by
  classical
  obtain ⟨i,pi,si,vi⟩ := left
  obtain ⟨j,qj,sj,vj⟩ := right
  obtain ⟨s,t,st,ps,qs,pt,qt⟩ := spare p q dis room
  have qi := dis i pi
  have pj : ¬p j := fun h => dis j h qj
  let f : Fin 4→Fin k := ![i,j,s,t]
  have ij : i≠j := fun h => pj (h ▸ pi)
  have is' : i≠s := fun h => ps (h ▸ pi)
  have it : i≠t := fun h => pt (h ▸ pi)
  have js : j≠s := fun h => qs (h ▸ qj)
  have jt : j≠t := fun h => qt (h ▸ qj)
  have inj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [f,ij,is',it,js,jt,st,Ne.symm ij,Ne.symm is',Ne.symm it,Ne.symm js,Ne.symm jt,Ne.symm st] at h ⊢
  have whichP (u : Fin 4) : p (f u) ↔ u=0 := by fin_cases u <;> simp [f,pi,pj,ps,pt]
  have whichQ (u : Fin 4) : q (f u) ↔ u=1 := by fin_cases u <;> simp [f,qi,qj,qs,qt]
  let read : V k→ₗ[F] V 4 := LinearMap.pi fun u => LinearMap.proj (f u)
  apply ResidualCoordinates.basis_packing (fun u => C (unit (f u))) (read.comp D)
  intro u v
  change read (D (C (unit (f u))*C (unit (f v))))=unit u*unit v
  by_cases same : u=v
  · subst v
    by_cases zero : u=0
    · subst u
      funext l
      change D (C (unit i)*C (unit i)) (f l)=unit 0 l*unit 0 l
      by_cases eq : l=0
      · subst l; simpa [f,unit] using vi
      · simp [si (f l) (fun h => eq ((whichP l).mp h)),unit,Ne.symm eq]
    by_cases one : u=1
    · subst u
      funext l
      change D (C (unit j)*C (unit j)) (f l)=unit 1 l*unit 1 l
      by_cases eq : l=1
      · subst l; simpa [f,unit] using vj
      · simp [sj (f l) (fun h => eq ((whichQ l).mp h)),unit,Ne.symm eq]
    have az := smallA (f u) (fun h => zero ((whichP u).mp h))
    have bz := smallB (f u) (fun h => one ((whichQ u).mp h))
    have eq := law (unit (f u)) (unit (f u))
    rw [az,bz,zero_mul,zero_mul,map_zero,map_zero,zero_add,zero_add] at eq
    rw [eq]
    funext l
    change unit (f u) (f l)*unit (f u) (f l)=unit u l*unit u l
    simp only [unit,inj.eq_iff]
  · have pa : P (unit (f u))*P (unit (f v))=0 := by
      by_cases z : u=0
      · rw [smallA _ (fun h => same (z.trans ((whichP v).mp h).symm)),mul_zero]
      · rw [smallA _ (fun h => z ((whichP u).mp h)),zero_mul]
    have pb : Q (unit (f u))*Q (unit (f v))=0 := by
      by_cases o : u=1
      · rw [smallB _ (fun h => same (o.trans ((whichQ v).mp h).symm)),mul_zero]
      · rw [smallB _ (fun h => o ((whichQ u).mp h)),zero_mul]
    have eq := law (unit (f u)) (unit (f v))
    rw [pa,pb,map_zero,map_zero,zero_add,zero_add] at eq
    rw [eq]
    funext l
    change unit (f u) (f l)*unit (f v) (f l)=unit u l*unit v l
    simp only [unit,inj.eq_iff]

end
end SepticFour

namespace GroupedCriticalProduct
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem exists_column {G : Type} [AddCommGroup G] [Module F G] (P : V k→ₗ[F] G) (pos : 0<finrank F (range P)) :
    ∃ i,P (unit i)≠0 := by
  by_contra! h
  have zero : P=0 := by apply LinearMap.ext; intro x; exact ResidualCoordinates.map_from_units P 0 (fun i => h i) x
  rw [zero,range_zero,finrank_bot] at pos
  omega

theorem exclude (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+4) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (seven : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capC : ¬PackA 4 K)
    (ha : a<finrank F (range P)) (hb : b<finrank F (range Q))
    (la : finrank F (ker L)<a) (lb : finrank F (ker M)<b) (room : finrank F (ker D)≤3)
    (both : ∀ i,P (unit i)≠0 → Q (unit i)=0)
    (ca : ∀ i,P (unit i)≠0 → C (unit i)≠0) (cb : ∀ i,Q (unit i)≠0 → C (unit i)≠0) : False := by
  classical
  let p (i : Fin k) := P (unit i)≠0
  let q (i : Fin k) := Q (unit i)≠0
  obtain ⟨i,pi⟩ := exists_column P (by omega)
  obtain ⟨j,qj⟩ := exists_column Q (by omega)
  have dis (s) (h : p s) : ¬q s := fun n => n (both s h)
  have silA (s) (h : ¬p s) : P (unit s)=0 := Classical.byContradiction h
  have silB (s) (h : ¬q s) : Q (unit s)=0 := Classical.byContradiction h
  have reverse (s) (h : q s) : P (unit s)=0 := silA s (fun m => dis s m h)
  obtain ⟨sx,ux,dx⟩ := SharedSeptic.group P Q C L M D law size aSize da seven capA capB ha la room p i j pi
    (fun m => dis j m qj) (ca i pi) (cb j qj) (fun _ h => h) silA both
  obtain ⟨sy,uy,dy⟩ := SharedSeptic.group Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (by omega : k=b+a+4) bSize db seven capB capA hb lb room q j i qj (dis i pi) (cb j qj) (ca i pi)
    (fun _ h => h) silB reverse
  have left := ResidualCoordinates.one_output p i pi P C L D (by omega) capA dx ux ca (by
    intro x hx y hy
    have z := from_units p Q both x hx
    simpa [z] using law x y)
  have right := ResidualCoordinates.one_output q j qj Q C M D (by omega) capB dy uy cb (by
    intro x hx y hy
    have z := from_units q P reverse x hx
    simpa [z] using law x y)
  exact capC (SepticFour.recover P Q C L M D law p q dis silA silB (by omega) left right)

end
end GroupedCriticalProduct

namespace SeparateSupports
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
  [Algebra F A] [Algebra F B] [Algebra F K]

theorem disjoint_bound (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (L : A→ₗ[F] V k) (M : B→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)=x*y) (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B)
    (dis : ∀ i,P (unit i)≠0 → Q (unit i)=0) : k≤a+b := by
  classical
  let p (i : Fin k) := P (unit i)≠0
  let S := space p
  let T := space fun i => ¬p i
  have x : finrank F S≤a := by
    by_contra! many
    apply capA
    apply from_subspace S (P.comp S.subtype) L _ many
    intro u v
    have zero := from_units p Q dis u.val u.property
    simpa [zero] using law u.val v.val
  have y : finrank F T≤b := by
    by_contra! many
    apply capB
    apply from_subspace T (Q.comp T.subtype) M _ many
    intro u v
    have zero := from_units (fun i => ¬p i) P (fun _ h => Classical.byContradiction h) u.val u.property
    simpa [zero] using law u.val v.val
  have size : finrank F S+finrank F T=k := dims p
  omega

section
variable {H : Type} [Field H] [Algebra F H] [FiniteDimensional F H]

theorem flags (P : V k→ₗ[F] H) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : H→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (noUnit : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)=0)
    (size : finrank F (ker L)=0 ∨ (finrank F (ker L)≤1 ∧ 3≤finrank F (range P))) :
    ∀ i j,P (unit i)≠0 → P (unit j)≠0 →
      ((Q (unit i)=0 ↔ Q (unit j)=0) ∧ (C (unit i)=0 ↔ C (unit j)=0)) := by
  classical
  let tag (i : Fin k) := (decide (Q (unit i)=0),decide (C (unit i)=0))
  have same := FieldSupportTypes.coherent tag P L (size:=size) (by
    intro i j ne
    by_cases pi : P (unit i)=0
    · rw [pi,zero_mul,map_zero]
    by_cases pj : P (unit j)=0
    · rw [pj,mul_zero,map_zero]
    have qi : Q (unit i)=0 ∨ Q (unit j)=0 := by
      by_contra! h
      exact ne (by simp [tag,h.1,h.2,noUnit i pi h.1,noUnit j pj h.2])
    have ci : C (unit i)=0 ∨ C (unit j)=0 := by
      by_contra! h
      have a₀ : Q (unit i)=0 := by by_contra n; exact h.1 (noUnit i pi n)
      have b₀ : Q (unit j)=0 := by by_contra n; exact h.2 (noUnit j pj n)
      exact ne (by simp [tag,h.1,h.2,a₀,b₀])
    have diff : i≠j := fun h => ne (congrArg tag h)
    have z := law (unit i) (unit j)
    rw [SmallFieldGroup.supported_mul] at z
    rcases qi with q|q <;> rcases ci with c|c <;> simpa [q,c,diff,Ne.symm diff,unit] using z)
  intro i j hi hj
  have both := same i j hi hj
  have l := congrArg Prod.fst both
  have r := congrArg Prod.snd both
  simpa [tag] using And.intro l r
end
end
end SeparateSupports

namespace CriticalThreeFields
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+b+4) (smallA : a=1 ∨ a=2) (smallB : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capK : ¬PackA 4 K)
    (ab : ¬PackA (a+b+1) (A×B)) (ak : ¬PackA (a+3+1) (A×K)) (bk : ¬PackA (b+3+1) (B×K)) : False := by
  classical
  have al (x y) : L (P x*P y)+(M.coprod D) ((Q.prod C) x*(Q.prod C) y)=x*y := (add_assoc ..).symm.trans (law x y)
  have bl (x y) : M (Q x*Q y)+(L.coprod D) ((P.prod C) x*(P.prod C) y)=x*y := by
    change M (Q x*Q y)+(L (P x*P y)+D (C x*C y))=x*y
    rw [add_left_comm,←add_assoc,law]
  have cl (x y) : D (C x*C y)+(L.coprod M) ((P.prod Q) x*(P.prod Q) y)=x*y := (add_comm ..).trans (law x y)
  obtain ⟨ha,la⟩ := FactorRankBounds.bounds P (Q.prod C) L (M.coprod D) al bk
  obtain ⟨hb,lb⟩ := FactorRankBounds.bounds Q (P.prod C) M (L.coprod D) bl ak
  obtain ⟨hc,lc⟩ := FactorRankBounds.bounds C (P.prod Q) D (L.coprod M) cl ab
  have ra := L.finrank_range_add_finrank_ker; have rb := M.finrank_range_add_finrank_ker
  have rc := D.finrank_range_add_finrank_ker
  have noUnit (i) (p : P (unit i)≠0) (q : Q (unit i)≠0) : C (unit i)=0 := by
    by_contra n; have bad := anchor i p q n; omega
  have af := SeparateSupports.flags P Q C L M D law noUnit (by rcases smallA with h|h <;> omega)
  have bf := SeparateSupports.flags Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (fun i q p => noUnit i p q) (by rcases smallB with h|h <;> omega)
  have dis (i) (p : P (unit i)≠0) : Q (unit i)=0 := by
    by_contra q
    have z := noUnit i p q
    have bound := SeparateSupports.disjoint_bound C (P.prod Q) D (L.coprod M) cl capK ab (by
      intro j nj
      have x : P (unit j)=0 := by by_contra non; exact nj ((af i j p non).2.mp z)
      have y : Q (unit j)=0 := by by_contra non; exact nj ((bf i j q non).2.mp z)
      exact Prod.ext x y)
    omega
  have ca (i) (p : P (unit i)≠0) : C (unit i)≠0 := by
    intro z
    have bound := SeparateSupports.disjoint_bound P (Q.prod C) L (M.coprod D) al capA bk (by
      intro j nj; exact Prod.ext (dis j nj) ((af i j p nj).2.mp z))
    omega
  have cb (i) (q : Q (unit i)≠0) : C (unit i)≠0 := by
    intro z
    have bound := SeparateSupports.disjoint_bound Q (P.prod C) M (L.coprod D) bl capB ak (by
      intro j nj; exact Prod.ext (Classical.byContradiction fun p => nj (dis j p)) ((bf i j q nj).2.mp z))
    omega
  exact GroupedCriticalProduct.exclude P Q C L M D law size smallA smallB da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end CriticalThreeFields

namespace ThreeFieldCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem even_seven (degree : finrank F A=2*a) (seven : finrank F K=7) (capA : ¬PackA (a+1) A)
    (capK : ¬PackA 4 K) : ¬PackA (a+3+1) (A×K) := by
  apply SplitAtEquality.separate (a:=a) (b:=3) (⊥ : Submodule F A)
    (fun x hx y _ => by rw [(Submodule.mem_bot F).mp hx,zero_mul])
    (fun x hx => isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq)))
    (by omega) (by omega) capA capK
  rw [Module.finrank_prod,degree,seven]; omega

theorem fields (size : k=a+b+4) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=7) (capK : ¬PackA 4 K) :
    ¬PackA k ((A×B)×K) := by
  classical
  have capA : ¬PackA (a+1) A := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have capB : ¬PackA (b+1) B := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have ab : ¬PackA (a+b+1) (A×B) := by
    apply ShortLocalAlgebra.product (a:=a) (b:=b) (⊥ : Submodule F A)
      (fun x hx y _ => by rw [(Submodule.mem_bot F).mp hx,zero_mul])
      (fun x hx => isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq))) (by omega) capA capB
    rw [Module.finrank_prod,da,db]; omega
  rintro ⟨E,G,law⟩
  let AB := (LinearMap.fst F (A×B) K).comp E
  let P := (LinearMap.fst F A B).comp AB
  let Q := (LinearMap.snd F A B).comp AB
  let C := (LinearMap.snd F (A×B) K).comp E
  let left := G.comp (LinearMap.inl F (A×B) K)
  let L := left.comp (LinearMap.inl F A B)
  let M := left.comp (LinearMap.inr F A B)
  let D := G.comp (LinearMap.inr F (A×B) K)
  have rules (x y) : L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y := by
    change G (((E x).1.1*(E y).1.1,0),0)+G ((0,(E x).1.2*(E y).1.2),0)+G ((0,0),(E x).2*(E y).2)=_
    rw [←G.map_add,←G.map_add]
    have eq : (((E x).1.1*(E y).1.1,0),(0:K))+((0,(E x).1.2*(E y).1.2),0)+((0,0),(E x).2*(E y).2)=E x*E y := by
      apply Prod.ext
      · apply Prod.ext <;> simp
      · simp
    rw [eq,law]
  apply CriticalThreeFields.split P Q C L M D rules _ size aSize bSize da db dk capA capB capK ab
    (even_seven da dk capA capK) (even_seven db dk capB capK)
  intro i pi qi ci
  have ambient : finrank F ((A×B)×K)+1=2*k := by rw [Module.finrank_prod,Module.finrank_prod,da,db,dk]; omega
  have cancel : Function.Injective (fun z : (A×B)×K => E (unit i)*z) := by
    intro x y h
    exact Prod.ext (Prod.ext (mul_left_cancel₀ pi (congrArg (fun v : (A×B)×K => v.1.1) h))
      (mul_left_cancel₀ qi (congrArg (fun v : (A×B)×K => v.1.2) h))) (mul_left_cancel₀ ci (congrArg Prod.snd h))
  have rel := relation ambient E G law i cancel
  apply OddAlgebraRelations.bound C i
  intro s t ne
  rcases rel s t ne with h|h|h|h
  · exact Or.inl (congrArg Prod.snd h)
  · exact Or.inr (Or.inl (congrArg Prod.snd h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd h)))

end
end ThreeFieldCapacity

namespace ExceptionalResidues
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem via_equiv {k : ℕ} {R S : Type} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    (t : R≃+*S) (p : PackA k R) : PackA k S := by
  obtain ⟨E,D,law⟩ := p
  let f := t.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let b := t.symm.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  refine ⟨f.comp E,D.comp b,?_⟩
  intro x y
  change D (t.symm (t (E x)*t (E y)))=_
  rw [←map_mul,t.symm_apply_apply,law]

theorem triple {k f : ℕ} {g : P} (shape : LargeFactorShapes.Triple g f)
    (choice : f=2 ∨ f=4) (count : k=f/2+6) (p : NonicResidual.Residue k g) : False := by
  obtain ⟨a,b,c,rfl,da,db,dc,ia,ib,ic,ne⟩ := shape
  have ma := monic₂ ia.ne_zero; have mb := monic₂ ib.ne_zero; have mc := monic₂ ic.ne_zero
  have ab : IsCoprime a b := ib.coprime_iff_not_dvd.mpr (fun h => by
    exact ne (eq_of_monic_of_dvd_of_natDegree_le mb ma h (by omega))) |>.symm
  have ac := UndecicCapacity.cop_of_lt ia.ne_zero ic (by omega)
  have bc := UndecicCapacity.cop_of_lt ib.ne_zero ic (by omega)
  have first := FieldLocalCapacity.transport (a*b) c (ma.mul mb) mc (ac.mul_left bc) p
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  letI : Fact (Irreducible c) := ⟨ic⟩
  letI : FiniteDimensional F (AdjoinRoot a) := ma.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  have xa : finrank F (AdjoinRoot a)=f := finrank_quotient_span_eq_natDegree.trans da
  have xb : finrank F (AdjoinRoot b)=4 := finrank_quotient_span_eq_natDegree.trans db
  have xc : finrank F (AdjoinRoot c)=7 := finrank_quotient_span_eq_natDegree.trans dc
  have cap : ¬PackA 4 (AdjoinRoot c) := by
    intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤4) h; omega
  let t := (QuadraticSeptic.crt a b ab).prodCongr (RingEquiv.refl (AdjoinRoot c))
  exact ThreeFieldCapacity.fields (a:=f/2) (b:=2) (by omega) (by omega) (by decide) (xa.trans (by omega)) xb xc cap (via_equiv t first)

theorem thirteen {z : Divisor} (w : wt z=13) (cl : Clear z) (pack : NonicResidual.Residue 7 z.p) : False :=
  triple (LargeFactorShapes.thirteen w cl pack) (Or.inl rfl) rfl pack

theorem fifteen {z : Divisor} (w : wt z=15) (cl : Clear z) (free : ¬Q.p∣z.p) (pack : NonicResidual.Residue 8 z.p) : False :=
  triple (LargeFactorShapes.fifteen w cl free pack) (Or.inr rfl) rfl pack

end
end ExceptionalResidues

#print axioms FactorRankBounds.bounds
#print axioms SmallFieldProducts.limit
#print axioms ThreeFieldCapacity.fields
#print axioms ExceptionalResidues.thirteen
#print axioms ExceptionalResidues.fifteen

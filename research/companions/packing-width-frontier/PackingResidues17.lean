/-
Binary product recovery in three-factor algebras, including degree-six and
degree-nine field factors. These estimates bound the critical clean residues
of degrees 15 and 17 in a width-72 packing.
sofakingdom82 with Codex, December 2026.
-/

import PackingWidth42

namespace FieldGroupDimension
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition SmallFieldGroup
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- A nonzero linear functional on a field defines a nondegenerate multiplication pairing. -/
theorem orthogonal (f : K→ₗ[F] F) (nonzero : ∃ z,f z≠0) (U V : Submodule F K)
    (kill : ∀ u∈U,∀ v∈V,f (u*v)=0) : finrank F U+finrank F V≤finrank F K := by
  let form : K→ₗ[F] Module.Dual F K := {
    toFun := fun u => f.comp (Algebra.lmul F K u)
    map_add' := by intro u v; ext z; change f ((u+v)*z)=f (u*z)+f (v*z); rw [add_mul,map_add]
    map_smul' := by intro c u; ext z; change f ((c • u)*z)=c • f (u*z); rw [smul_mul_assoc,map_smul] }
  have inj : Function.Injective form := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    apply (Submodule.mem_bot F).mpr
    by_contra n
    obtain ⟨z,nz⟩ := nonzero
    have zero := LinearMap.congr_fun (show form u=0 from hu) (z/u)
    change f (u*(z/u))=0 at zero
    exact nz (by rwa [show u*(z/u)=z by field_simp] at zero)
  have fi : Function.Injective (form.comp U.subtype) := inj.comp Subtype.val_injective
  have eq := LinearMap.finrank_range_of_inj fi
  have sub : range (form.comp U.subtype)≤V.dualAnnihilator := by
    rintro _ ⟨u,rfl⟩; exact (V.mem_dualAnnihilator _).mpr (fun v hv => kill u.val u.property v hv)
  have small := Submodule.finrank_mono sub
  have add := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  omega

variable {k a : ℕ}

theorem limits (p : Fin k→Prop) (i₀ : Fin k) (hi : p i₀) (U : Submodule F (V k))
    (P : V k→ₗ[F] K) (L : K→ₗ[F] V k) (deg : finrank F K=2*a)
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
  · let eval := (LinearMap.proj i₀ : V k→ₗ[F] F).comp U.subtype
    let T := ker eval
    let mult := (Algebra.lmul F K (P (unit i₀))).comp ((P.comp U.subtype).comp T.subtype)
    have inside (x : T) : mult x∈ker L := by
      change L (P (unit i₀)*P x.val.val)=0
      have z : x.val.val i₀=0 := x.property
      rw [mul_comm,pure x.val.val x.val.property,supported_mul,z,zero_smul]
    let lift := mult.codRestrict (ker L) inside
    have inject : Function.Injective lift := by
      intro x y eq
      apply Subtype.ext
      apply pinj
      exact mul_left_cancel₀ (nz i₀ hi) (congrArg Subtype.val eq)
    have lower : finrank F T≤finrank F (ker L) := LinearMap.finrank_le_finrank_of_injective inject
    have split := eval.finrank_range_add_finrank_ker
    have one := Submodule.finrank_le (range eval)
    rw [finrank_self] at one
    change finrank F (range eval)+finrank F T=finrank F U at split
    omega
  · rintro _ ⟨z,rfl⟩ i ni
    by_contra ne
    let f := (LinearMap.proj i : V k→ₗ[F] F).comp L
    have lim := orthogonal f ⟨z,ne⟩ R (range P) (by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,rfl⟩
      change L (P u*P v) i=0
      rw [pure u hu]; change u i*v i=0; rw [inGroup hu i ni,zero_mul])
    omega

end
end FieldGroupDimension

namespace ConditionalSepticGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem group (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+4) (deg : finrank F A=2*a) (seven : finrank F K=7)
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
  obtain ⟨U,us,uk,ur⟩ := SharedSeptic.split_rank S C
  obtain ⟨V',vt,vk,vr⟩ := SharedSeptic.split_rank T C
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
  have ⟨maxSize,support⟩ := FieldGroupDimension.limits p i pi U P L deg us (by omega) high low present pureA
  change finrank F S≤a+1 at maxSize
  exact ⟨by change finrank F S=_; omega,by change finrank F (S.map C)=_; omega,support⟩

end
end ConditionalSepticGroup

namespace GroupedEvenSeptic
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem exclude (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+4) 
    (da : finrank F A=2*a) (db : finrank F B=2*b) (seven : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capC : ¬PackA 4 K)
    (ha : a<finrank F (range P)) (hb : b<finrank F (range Q))
    (la : finrank F (ker L)<a) (lb : finrank F (ker M)<b) (room : finrank F (ker D)≤3)
    (both : ∀ i,P (unit i)≠0 → Q (unit i)=0)
    (ca : ∀ i,P (unit i)≠0 → C (unit i)≠0) (cb : ∀ i,Q (unit i)≠0 → C (unit i)≠0) : False := by
  classical
  let p (i : Fin k) := P (unit i)≠0
  let q (i : Fin k) := Q (unit i)≠0
  obtain ⟨i,pi⟩ := GroupedCriticalProduct.exists_column P (by omega)
  obtain ⟨j,qj⟩ := GroupedCriticalProduct.exists_column Q (by omega)
  have dis (s) (h : p s) : ¬q s := fun n => n (both s h)
  have silA (s) (h : ¬p s) : P (unit s)=0 := Classical.byContradiction h
  have silB (s) (h : ¬q s) : Q (unit s)=0 := Classical.byContradiction h
  have reverse (s) (h : q s) : P (unit s)=0 := silA s (fun m => dis s m h)
  obtain ⟨sx,ux,dx⟩ := ConditionalSepticGroup.group P Q C L M D law size da seven capA capB ha la room p i j pi
    (fun m => dis j m qj) (ca i pi) (cb j qj) (fun _ h => h) silA both
  obtain ⟨sy,uy,dy⟩ := ConditionalSepticGroup.group Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (by omega : k=b+a+4) db seven capB capA hb lb room q j i qj (dis i pi) (cb j qj) (ca i pi)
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
end GroupedEvenSeptic

namespace NineFieldProducts
noncomputable section
open Module LinearMap OddAlgebraRelations
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

def scaled (x : K) (S : Submodule F K) := S.map (Algebra.lmul F K x)

theorem scaled_rank {x : K} (nx : x≠0) (S : Submodule F K) :
    finrank F (scaled x S)=finrank F S := by
  let L := (Algebra.lmul F K x).comp S.subtype
  have inj : Function.Injective L := fun _ _ eq => Subtype.ext (mul_left_cancel₀ nx eq)
  have dim := LinearMap.finrank_range_of_inj inj
  change finrank F (range ((Algebra.lmul F K x).comp S.subtype))=_ at dim
  rwa [LinearMap.range_comp,Submodule.range_subtype] at dim

theorem fixed_four (degree : finrank F K=9) {S : Submodule F K} (four : finrank F S=4)
    {w : K} (nw : w≠0) (closed : ∀ x∈S,w*x∈S) : w=1 := by
  have small := SmallFieldProducts.stabilizes S nw closed
  rw [four] at small
  change w^15=1 at small
  have big := SmallFieldProducts.stabilizes (⊤ : Submodule F K) nw (fun _ _ => Submodule.mem_top)
  rw [finrank_top,degree] at big
  change w^511=1 at big
  rw [show 511=15*34+1 by decide,pow_succ,pow_mul,small,one_pow,one_mul] at big
  exact big

theorem four_side (P Q W : Submodule F K) (degree : finrank F K=9)
    (dim : finrank F P=4) (small : finrank F W≤4)
    (products : ∀ a∈Q,∀ x∈P,a*x∈W) : finrank F Q≤1 := by
  by_contra! many
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  let L := SmallFieldProducts.scale P W a (products a aq)
  have inj : Function.Injective L := SmallFieldProducts.scale_inj P W an (products a aq)
  have size := LinearMap.finrank_le_finrank_of_injective inj
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F P=finrank F W)).mp inj
  have same (b : K) (bq : b∈Q) (bn : b≠0) : b=a := by
    have eq := fixed_four degree dim (div_ne_zero bn an) (w:=b/a) (by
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
    · rw [same _ hx z]; exact Submodule.subset_span (Set.mem_singleton _)
  have bound := Submodule.finrank_mono sub
  rw [finrank_span_singleton an] at bound
  omega

/-- The linear addition transform keeps the product span inside a rescaling
of the old one while preserving the sum of the input dimensions. -/
theorem transformed (P Q W : Submodule F K) (products : ∀ p∈P,∀ q∈Q,p*q∈W) (x : K) :
    ∀ t∈P⊓scaled x Q,∀ r∈P⊔scaled x Q,t*r∈scaled x W := by
  intro t ht r hr
  obtain ⟨p,hp,b,hb,rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨u,hu,ue⟩ := ht.2
  obtain ⟨v,hv,ve⟩ := hb
  have xu : x*u=t := ue
  have xv : x*v=b := ve
  refine ⟨p*u+t*v,W.add_mem (products p hp u hu) (products t ht.1 v hv),?_⟩
  change x*(p*u+t*v)=t*(p+b)
  rw [←xu,←xv]; ring

theorem intersect_full (degree : finrank F K=9) (P Q W : Submodule F K) (dp : finrank F P=3)
    (dq : finrank F Q=3) (dw : finrank F W≤4) (products : ∀ p∈P,∀ q∈Q,p*q∈W)
    (x : K) (nx : x≠0) (meets : P⊓scaled x Q≠⊥) : P=scaled x Q := by
  let S := scaled x Q
  let R := P⊔S
  let T := P⊓S
  have ds : finrank F S=3 := (scaled_rank nx Q).trans dq
  have dt : 1≤finrank F T := Submodule.one_le_finrank_iff.mpr meets
  have sum : finrank F R+finrank F T=finrank F P+finrank F S := Submodule.finrank_sup_add_finrank_inf_eq P S
  obtain ⟨t,ht,tn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot meets
  have prods := transformed P Q W products x
  have maxR := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj R (scaled x W) tn (prods t ht))
  have sizeW := scaled_rank nx W
  have sum6 : finrank F R+finrank F T=6 := sum.trans (by rw [dp,ds])
  have atMost : finrank F R≤4 := maxR.trans (sizeW.le.trans dw)
  have low : finrank F T≤3 := (Submodule.finrank_mono (inf_le_left : T≤P)).trans dp.le
  have large : finrank F T=3 := by
    by_cases smaller : finrank F T<3
    · have four : finrank F R=4 := by omega
      have one : finrank F T≤1 := four_side R T (scaled x W) degree four (sizeW.le.trans dw) prods
      omega
    · omega
  have lp : T=P := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have ls : T=S := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact lp.symm.trans ls

end
end NineFieldProducts

namespace TwoSpaceProducts
noncomputable section
open Module LinearMap OddAlgebraRelations NineFieldProducts
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Two nonempty input spaces spanning at least four dimensions between
  them, whose mixed products fit in two dimensions, each have dimension two.
  Products inside the first space also lie in two dimensions. -/
theorem squares (P Q W : Submodule F K) (np : P≠⊥) (nq : Q≠⊥)
    (rank : 4≤finrank F P+finrank F Q) (low : finrank F W≤2)
    (prod : ∀ u∈P,∀ v∈Q,u*v∈W) : finrank F Q=2 ∧
      ∃ Z : Submodule F K,finrank F Z=2 ∧ ∀ u∈P,∀ v∈P,u*v∈Z := by
  obtain ⟨p,hp,pn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot np
  obtain ⟨q,hq,qn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nq
  have flip (v) (hv : v∈Q) (u) (hu : u∈P) : v*u∈W := mul_comm u v ▸ prod u hu v hv
  have ip := SmallFieldProducts.scale_inj P W qn (flip q hq)
  have iq := SmallFieldProducts.scale_inj Q W pn (prod p hp)
  have rp := LinearMap.finrank_le_finrank_of_injective ip
  have rq := LinearMap.finrank_le_finrank_of_injective iq
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F Q=finrank F W)).mp iq
  refine ⟨by omega,scaled (p/q) W,(scaled_rank (div_ne_zero pn qn) W).trans (by omega),?_⟩
  intro u hu v hv
  obtain ⟨y,eq⟩ := onto ⟨q*v,flip q hq v hv⟩
  have rep : p*y.val=q*v := congrArg Subtype.val eq
  refine ⟨u*y.val,prod u hu y.val y.property,?_⟩
  change p/q*(u*y.val)=u*v
  field_simp
  linear_combination u*rep

end
end TwoSpaceProducts

namespace GroupedAnchor
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {k : ℕ} {R : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]

/-- On a coordinate group, the products of an injectively multiplying column
with the other input directions give a kernel independent of the decoded axes. -/
theorem floor (p : Fin k→Prop) (i : Fin k) (pi : p i)
    (E : V k→ₗ[F] R) (D : R→ₗ[F] V k) (Z : Submodule F R)
    (law : ∀ x∈space p,∀ y,D (E x*E y)=x*y)
    (products : ∀ x∈space p,∀ y∈space p,E x*E y∈Z)
    (cancel : Function.Injective (fun z : R => E (unit i)*z)) :
    2*finrank F (space p)≤finrank F Z+1 := by
  classical
  let S := space p
  let bit := (LinearMap.proj i : V k→ₗ[F] F).comp S.subtype
  let T := ker bit
  let J := D.comp Z.subtype
  have ei (x y : S) (eq : E x.val=E y.val) : x=y := by
    apply Subtype.ext
    simpa using (law x.val x.property 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y.val y.property 1))
  let one := mask p (1 : V k)
  have oneIn : one∈S := by intro t h; simp [one,mask_apply,h]
  have keep (x : S) : x.val*one=x.val := by
    funext t
    change x.val t*mask p (1 : V k) t=x.val t
    by_cases h : p t
    · simp [mask_apply,h]
    · have z : x.val t=0 := x.property t h
      simp [mask_apply,h,z]
  have image : S≤range J := by
    intro x hx
    refine ⟨⟨E x*E one,products x hx one oneIn⟩,?_⟩
    exact (law x hx one).trans (keep ⟨x,hx⟩)
  have im := Submodule.finrank_mono image
  have unitIn := SmallFieldGroup.unit_mem pi
  let mult := (Algebra.lmul F R (E (unit i))).comp (E.comp (S.subtype.comp T.subtype))
  let into := mult.codRestrict Z (fun x => products (unit i) unitIn x.val.val x.val.property)
  have vanish (x : T) : into x∈ker J := by
    change D (E (unit i)*E x.val.val)=0
    rw [law _ unitIn]
    funext t
    have z : x.val.val i=0 := x.property
    by_cases eq : i=t
    · subst t; simp [unit,z]
    · simp [unit,eq]
  let lift := into.codRestrict (ker J) vanish
  have inj : Function.Injective lift := by
    intro x y eq
    exact Subtype.ext (ei x.val y.val (cancel (congrArg (fun z : ker J => z.val.val) eq)))
  have cap : finrank F T≤finrank F (ker J) := LinearMap.finrank_le_finrank_of_injective inj
  have all := J.finrank_range_add_finrank_ker
  have split := bit.finrank_range_add_finrank_ker
  have atMost := Submodule.finrank_le (range bit)
  rw [finrank_self] at atMost
  change finrank F (range bit)+finrank F T=finrank F S at split
  change 2*finrank F S≤_ 
  omega

end
end GroupedAnchor

namespace NonicGroupFloor
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {k a : ℕ} {A K : Type} [Field A] [Field K] [Algebra F A] [Algebra F K]
    [FiniteDimensional F A] [FiniteDimensional F K]

theorem cap (p : Fin k→Prop) (i : Fin k) (pi : p i)
    (P : V k→ₗ[F] A) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x∈space p,∀ y,L (P x*P y)+D (C x*C y)=x*y)
    (pa : P (unit i)≠0) (ci : C (unit i)≠0) (da : finrank F A=2*a)
    (W : Submodule F K) (size : finrank F W=3)
    (prod : ∀ u∈(space p).map C,∀ v∈(space p).map C,u*v∈W) : finrank F (space p)≤a+2 := by
  let inc := (LinearMap.id : A→ₗ[F] A).prodMap W.subtype
  let Z := range inc
  have low := GroupedAnchor.floor p i pi (P.prod C) (L.coprod D) Z (fun x hx y => law x hx y) (by
    intro x hx y hy
    exact ⟨(P x*P y,⟨C x*C y,prod _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩⟩),rfl⟩) (by
    intro x y h
    exact Prod.ext (mul_left_cancel₀ pa (congrArg Prod.fst h)) (mul_left_cancel₀ ci (congrArg Prod.snd h)))
  have high : finrank F Z≤finrank F (A×W) := LinearMap.finrank_range_le inc
  rw [Module.finrank_prod,da,size] at high
  omega

end
end NonicGroupFloor

namespace SplitSexticGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem rank_cover (p : Fin k→Prop) (Q : V k→ₗ[F] B) :
    finrank F (range Q)≤finrank F ((space p).map Q)+finrank F ((space fun j => ¬p j).map Q) := by
  let U := (space p).map Q
  let V' := (space fun j => ¬p j).map Q
  have sub : range Q≤U⊔V' := by
    rintro _ ⟨x,rfl⟩; rw [←sum_unit x,map_sum]
    apply (U⊔V').sum_mem
    intro j _; rw [map_smul]; apply (U⊔V').smul_mem
    by_cases pj : p j
    · exact (le_sup_left : U≤U⊔V') ⟨unit j,SmallFieldGroup.unit_mem pj,rfl⟩
    · exact (le_sup_right : V'≤U⊔V') ⟨unit j,SmallFieldGroup.unit_mem pj,rfl⟩
  have cap := Submodule.finrank_mono sub
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U V'
  change _≤finrank F U+finrank F V'
  omega

/-- A sextic field used on a support group missing the septic and also used
on its complement loses too many independent coordinates. -/
theorem limit (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (qi : Q (unit i)≠0) (qj : Q (unit j)≠0) (noK : ∀ t,p t → C (unit t)=0)
    (small : (∀ t,p t → P (unit t)=0) ∨ (P (unit i)≠0 ∧ ∀ t,¬p t → P (unit t)=0))
    (cross : ∀ u∈space p,∀ v∈space (fun t => ¬p t),M (Q u*Q v)=0)
    (da : finrank F A=2*a) (high : 4≤finrank F (range Q)) (low : finrank F (ker M)≤2)
    (capK : ¬PackA 4 K) (capAK : ¬PackA (a+3+1) (A×K)) : k≤a+6 := by
  classical
  let S := space p
  let T := space fun t => ¬p t
  let U := S.map Q
  let V' := T.map Q
  have nonU : U≠⊥ := by
    intro eq
    have hit : Q (unit i)∈U := ⟨unit i,SmallFieldGroup.unit_mem pi,rfl⟩
    exact qi ((Submodule.mem_bot F).mp (eq ▸ hit))
  have nonV : V'≠⊥ := by
    intro eq
    have hit : Q (unit j)∈V' := ⟨unit j,SmallFieldGroup.unit_mem (p:=fun t => ¬p t) nj,rfl⟩
    exact qj ((Submodule.mem_bot F).mp (eq ▸ hit))
  obtain ⟨two,Z,dz,prod⟩ := TwoSpaceProducts.squares U V' (ker M) nonU nonV (high.trans (rank_cover p Q)) low (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact cross x hx y hy)
  have product (x) (hx : x∈S) (y) (hy : y∈S) : Q x*Q y∈Z := prod _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have cz (x) (hx : x∈S) : C x=0 := from_units p C noK x hx
  obtain ⟨H,ht,hq,rank⟩ := SharedSeptic.split_rank T Q
  change finrank F H+finrank F V'=finrank F T at rank
  have total : finrank F S+finrank F T=k := dims p
  rcases small with onlyB|⟨pa,noA⟩
  · have sx := GroupedAnchor.floor p i pi Q M Z (by
      intro x hx y
      simpa [cz x hx,from_units p P onlyB x hx] using law x y) product (fun _ _ eq => mul_left_cancel₀ qi eq)
    change 2*finrank F S≤finrank F Z+1 at sx
    have uh : finrank F H≤a+3 := by
      by_contra! many
      apply capAK
      apply from_subspace H ((P.prod C).comp H.subtype) (L.coprod D) _ (by omega)
      intro x y
      have z : Q x.val=0 := hq x.property
      change L (P x.val*P y.val)+D (C x.val*C y.val)=_
      simpa [z] using law x.val y.val
    omega
  · let inc := (LinearMap.id : A→ₗ[F] A).prodMap Z.subtype
    have sx := GroupedAnchor.floor p i pi (P.prod Q) (L.coprod M) (range inc) (by
      intro x hx y
      change L (P x*P y)+M (Q x*Q y)=_
      simpa [cz x hx] using law x y) (by
      intro x hx y hy
      exact ⟨(P x*P y,⟨Q x*Q y,product x hx y hy⟩),rfl⟩) (by
      intro x y h; exact Prod.ext (mul_left_cancel₀ pa (congrArg Prod.fst h)) (mul_left_cancel₀ qi (congrArg Prod.snd h)))
    change 2*finrank F S≤finrank F (range inc)+1 at sx
    have room := LinearMap.finrank_range_le inc
    rw [Module.finrank_prod,da,dz] at room
    have uh : finrank F H≤3 := by
      by_contra! many
      apply capK
      apply from_subspace H (C.comp H.subtype) D _ (by omega)
      intro x y
      have z : Q x.val=0 := hq x.property
      have v : P x.val=0 := from_units (fun t => ¬p t) P noA x.val (ht x.property)
      simpa [z,v] using law x.val y.val
    omega

end
end SplitSexticGroup

namespace CriticalSexticFields
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+7) (small : a=1 ∨ a=2) (da : finrank F A=2*a) (db : finrank F B=6) (dk : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA 4 B) (capK : ¬PackA 4 K)
    (ab : ¬PackA (a+3+1) (A×B)) (ak : ¬PackA (a+3+1) (A×K)) (bk : ¬PackA 7 (B×K)) : False := by
  classical
  have al (x y) : L (P x*P y)+(M.coprod D) ((Q.prod C) x*(Q.prod C) y)=x*y := (add_assoc ..).symm.trans (law x y)
  have bl (x y) : M (Q x*Q y)+(L.coprod D) ((P.prod C) x*(P.prod C) y)=x*y := by
    change M (Q x*Q y)+(L (P x*P y)+D (C x*C y))=x*y
    rw [add_left_comm,←add_assoc,law]
  have cl (x y) : D (C x*C y)+(L.coprod M) ((P.prod Q) x*(P.prod Q) y)=x*y := (add_comm ..).trans (law x y)
  obtain ⟨ha,la⟩ := FactorRankBounds.bounds (n:=6) P (Q.prod C) L (M.coprod D) al bk
  obtain ⟨hb,lb⟩ := FactorRankBounds.bounds Q (P.prod C) M (L.coprod D) bl ak
  obtain ⟨hc,lc⟩ := FactorRankBounds.bounds C (P.prod Q) D (L.coprod M) cl ab
  have ra := L.finrank_range_add_finrank_ker
  have rb := M.finrank_range_add_finrank_ker
  have rc := D.finrank_range_add_finrank_ker
  have noUnit (i) (pi : P (unit i)≠0) (qi : Q (unit i)≠0) : C (unit i)=0 := by
    by_contra n; have bad := anchor i pi qi n; omega
  have af := SeparateSupports.flags P Q C L M D law noUnit (by rcases small with h|h <;> omega)
  have cut (p : Fin k→Prop) (i j) (pi : p i) (nj : ¬p j) (qi : Q (unit i)≠0) (qj : Q (unit j)≠0)
      (noK : ∀ t,p t → C (unit t)=0)
      (oneSide : (∀ t,p t → P (unit t)=0) ∨ (P (unit i)≠0 ∧ ∀ t,¬p t → P (unit t)=0)) : False := by
    have cross (u) (hu : u∈space p) (v) (hv : v∈space fun t => ¬p t) : M (Q u*Q v)=0 := by
      have z := law u v
      have ck := from_units p C noK u hu
      have prod := CoordinatePartition.mixed p u v hu hv
      rcases oneSide with left|⟨_,right⟩
      · simpa [from_units p P left u hu,ck,prod] using z
      · simpa [from_units (fun t => ¬p t) P right v hv,ck,prod] using z
    have bound := SplitSexticGroup.limit P Q C L M D law p i j pi nj qi qj noK oneSide cross da (by omega) (by omega) capK ak
    omega
  by_cases overlap : ∃ i,P (unit i)≠0 ∧ Q (unit i)≠0
  · obtain ⟨i,pi,qi⟩ := overlap
    have empty (t) (pt : P (unit t)≠0) : C (unit t)=0 := (af i t pi pt).2.mp (noUnit i pi qi)
    by_cases more : ∃ j,Q (unit j)≠0 ∧ P (unit j)=0
    · obtain ⟨j,qj,pj⟩ := more
      exact cut (fun t => P (unit t)≠0) i j pi (not_not.mpr pj) qi qj empty (Or.inr ⟨pi,fun _ h => Classical.byContradiction h⟩)
    · have bd := SeparateSupports.disjoint_bound C (P.prod Q) D (L.coprod M) cl capK ab (by
        intro j cj
        have pj : P (unit j)=0 := by by_contra n; exact cj (empty j n)
        exact Prod.ext pj (Classical.byContradiction fun n => more ⟨j,n,pj⟩))
      omega
  have dis (t) (pt : P (unit t)≠0) : Q (unit t)=0 := Classical.byContradiction fun h => overlap ⟨t,pt,h⟩
  have reverse (t) (qt : Q (unit t)≠0) : P (unit t)=0 := Classical.byContradiction fun h => qt (dis t h)
  have ca (i) (pi : P (unit i)≠0) : C (unit i)≠0 := by
    intro z
    have bd := SeparateSupports.disjoint_bound (b:=6) P (Q.prod C) L (M.coprod D) al capA bk (by
      intro j pj; exact Prod.ext (dis j pj) ((af i j pi pj).2.mp z))
    omega
  have cb (i) (qi : Q (unit i)≠0) : C (unit i)≠0 := by
    intro z
    by_cases other : ∃ j,Q (unit j)≠0 ∧ C (unit j)≠0
    · obtain ⟨j,qj,cj⟩ := other
      exact cut (fun t => Q (unit t)≠0 ∧ C (unit t)=0) i j ⟨qi,z⟩ (fun h => cj h.2) qi qj
        (fun _ h => h.2) (Or.inl fun t h => reverse t h.1)
    · have bd := SeparateSupports.disjoint_bound (a:=3) Q (P.prod C) M (L.coprod D) bl capB ak (by
        intro t qt; exact Prod.ext (reverse t qt) (Classical.byContradiction fun ct => other ⟨t,qt,ct⟩))
      omega
  exact GroupedEvenSeptic.exclude (b:=3) P Q C L M D law (by omega) da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end CriticalSexticFields

namespace SexticThreeFieldCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem fields (size : k=a+7) (aSize : a=1 ∨ a=2)
    (da : finrank F A=2*a) (db : finrank F B=6) (dk : finrank F K=7) (capK : ¬PackA 4 K) :
    ¬PackA k ((A×B)×K) := by
  classical
  have capA : ¬PackA (a+1) A := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have capB : ¬PackA 4 B := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have ab : ¬PackA (a+3+1) (A×B) := by
    apply ShortLocalAlgebra.product (a:=a) (b:=3) (⊥ : Submodule F A)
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
  apply CriticalSexticFields.split P Q C L M D rules _ size aSize da db dk capA capB capK ab
    (ThreeFieldCapacity.even_seven da dk capA capK) (ThreeFieldCapacity.even_seven (a:=3) db dk capB capK)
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
end SexticThreeFieldCapacity

namespace NineFieldSquares
noncomputable section
open Module LinearMap OddAlgebraRelations NineFieldProducts
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- When both input spaces have dimension three, the products within either
space already lie in a three-dimensional space. -/
theorem squares (degree : finrank F K=9) (P Q W : Submodule F K) (dp : finrank F P=3)
    (dq : finrank F Q=3) (dw : finrank F W≤4) (products : ∀ p∈P,∀ q∈Q,p*q∈W) :
    ∃ Z : Submodule F K,finrank F Z=3 ∧ ∀ u∈P,∀ v∈P,u*v∈Z := by
  obtain ⟨p,hp,pn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F P))
  obtain ⟨q,hq,qn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  have copy (u : K) (hu : u∈P) (un : u≠0) : P=scaled (u/q) Q := by
    apply intersect_full degree P Q W dp dq dw products _ (div_ne_zero un qn)
    intro eq
    have hit : u∈P⊓scaled (u/q) Q := ⟨hu,q,hq,by change u/q*q=u; field_simp⟩
    exact un ((Submodule.mem_bot F).mp (eq ▸ hit))
  refine ⟨scaled p P,(scaled_rank pn P).trans dp,?_⟩
  intro u hu v hv
  by_cases zu : u=0
  · rw [zu,zero_mul]; exact Submodule.zero_mem _
  obtain ⟨z,hz,ez⟩ := (copy p hp pn ▸ hv : v∈scaled (p/q) Q)
  have vz : p/q*z=v := ez
  have inside : u/q*z∈P := (copy u hu zu).symm ▸ (show u/q*z∈scaled (u/q) Q from ⟨z,hz,rfl⟩)
  refine ⟨u/q*z,inside,?_⟩
  change p*(u/q*z)=u*v
  rw [←vz]; ring

/-- A product space of dimension at most four either has input rank sum at
most five, or both inputs have dimension three and satisfy the square bound. -/
theorem alternatives (degree : finrank F K=9) (P Q W : Submodule F K) (np : P≠⊥) (nq : Q≠⊥)
    (dw : finrank F W≤4) (prod : ∀ p∈P,∀ q∈Q,p*q∈W) : finrank F P+finrank F Q≤5 ∨
    ((∃ Z : Submodule F K,finrank F Z=3 ∧ ∀ u∈P,∀ v∈P,u*v∈Z) ∧
     (∃ Z : Submodule F K,finrank F Z=3 ∧ ∀ u∈Q,∀ v∈Q,u*v∈Z)) := by
  obtain ⟨p,hp,pn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot np
  obtain ⟨q,hq,qn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nq
  have flip (u) (hu : u∈Q) (v) (hv : v∈P) : u*v∈W := mul_comm v u ▸ prod v hv u hu
  have lp := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj P W qn (flip q hq))
  have lq := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj Q W pn (prod p hp))
  by_cases a : finrank F P=4
  · have z := four_side P Q W degree a dw flip; exact Or.inl (by omega)
  by_cases b : finrank F Q=4
  · have z := four_side Q P W degree b dw prod; exact Or.inl (by omega)
  by_cases low : finrank F P+finrank F Q≤5
  · exact Or.inl low
  exact Or.inr ⟨squares degree P Q W (by omega) (by omega) dw prod,
    squares degree Q P W (by omega) (by omega) dw flip⟩

end
end NineFieldSquares

namespace SharedNonic
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem group (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+5) (small : a=1 ∨ a=2) (deg : finrank F A=2*a) (degB : finrank F B=2*b) (nine : finrank F K=9)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (high : a<finrank F (range P))
    (low : finrank F (ker L)<a) (room : finrank F (ker D)≤4)
    (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (ci : C (unit i)≠0) (cj : C (unit j)≠0) (qj : Q (unit j)≠0)
    (present : ∀ t,p t → P (unit t)≠0)
    (away : ∀ t,¬p t → P (unit t)=0) (inside : ∀ t,p t → Q (unit t)=0) :
    finrank F (space p)=a+1 ∧ finrank F ((space p).map C)=1 ∧ range L≤space p := by
  classical
  let S := space p
  let T := space fun t => ¬p t
  have qz (x) (hx : x∈S) : Q x=0 := from_units p Q inside x hx
  have pz (x) (hx : x∈T) : P x=0 := from_units (fun t => ¬p t) P away x hx
  obtain ⟨U,us,uk,ur⟩ := SharedSeptic.split_rank S C
  obtain ⟨V',vt,vk,vr⟩ := SharedSeptic.split_rank T C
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
  have products : ∀ u∈S.map C,∀ v∈T.map C,u*v∈ker D := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [mem_ker]
    simpa [pz v hv,qz u hu,CoordinatePartition.mixed p u v hu hv] using law u v
  have add : finrank F S+finrank F T=k := CoordinatePartition.dims p
  have bound : finrank F (S.map C)+finrank F (T.map C)≤5 := by
    rcases NineFieldSquares.alternatives nine (S.map C) (T.map C) (ker D) nonS nonT room products with low|⟨⟨U',du,sq⟩,⟨V',dv,tq⟩⟩
    · exact low
    · have sx := NonicGroupFloor.cap p i pi P C L D (fun x hx y => by simpa [qz x hx] using law x y)
        (present i pi) ci deg U' du sq
      have tx := NonicGroupFloor.cap (fun t => ¬p t) j nj Q C M D (fun x hx y => by simpa [pz x hx] using law x y)
        qj cj degB V' dv tq
      change finrank F S≤a+2 at sx
      change finrank F T≤b+2 at tx
      omega
  have pos := Submodule.one_le_finrank_iff.mpr nonS
  have ⟨maxSize,support⟩ := SmallFieldGroup.limits p i pi U P L small deg us (by omega) high low present pureA
  change finrank F S≤a+1 at maxSize
  exact ⟨by change finrank F S=_; omega,by change finrank F (S.map C)=_; omega,support⟩

end
end SharedNonic

namespace NonicFive
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F K]

theorem spare (p q : Fin k→Prop) (dis : ∀ i,p i → ¬q i)
    (room : finrank F (space p)+finrank F (space q)+3≤k) :
    ∃ f : Fin 3 ↪ Fin k,∀ j,¬p (f j) ∧ ¬q (f j) := by
  classical
  let X := Finset.univ.filter p
  let Y := Finset.univ.filter q
  have apart : Disjoint X Y := Finset.disjoint_left.mpr (fun i hi he => dis i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp he).2)
  have card := Finset.card_sdiff_of_subset (Finset.subset_univ (X∪Y))
  rw [Finset.card_union_of_disjoint apart,Finset.card_univ,Fintype.card_fin] at card
  have x : finrank F (space p)=X.card := ResidualCoordinates.dim p
  have y : finrank F (space q)=Y.card := ResidualCoordinates.dim q
  let Z := Finset.univ\(X∪Y)
  have enough : 3≤Fintype.card ↥Z := by rw [Fintype.card_coe]; change 3≤(Finset.univ\(X∪Y)).card; omega
  let pick := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥Z).symm.toEmbedding
  refine ⟨pick.trans (Function.Embedding.subtype _),?_⟩
  intro j
  have outside := (Finset.mem_sdiff.mp (pick j).property).2
  simpa [X,Y] using outside

theorem recover (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p q : Fin k→Prop) (dis : ∀ i,p i → ¬q i)
    (smallA : ∀ i,¬p i → P (unit i)=0) (smallB : ∀ i,¬q i → Q (unit i)=0)
    (room : finrank F (space p)+finrank F (space q)+3≤k)
    (left : ∃ i,p i ∧ D (C (unit i)*C (unit i))∈space p ∧ D (C (unit i)*C (unit i)) i=1)
    (right : ∃ j,q j ∧ D (C (unit j)*C (unit j))∈space q ∧ D (C (unit j)*C (unit j)) j=1) : PackA 5 K := by
  classical
  obtain ⟨i,pi,si,vi⟩ := left
  obtain ⟨j,qj,sj,vj⟩ := right
  obtain ⟨e,out⟩ := spare p q dis room
  let s := e 0
  let t := e 1
  let w := e 2
  obtain ⟨ps,qs⟩ := out 0
  obtain ⟨pt,qt⟩ := out 1
  obtain ⟨pw,qw⟩ := out 2
  change ¬p s at ps
  change ¬q s at qs
  change ¬p t at pt
  change ¬q t at qt
  change ¬p w at pw
  change ¬q w at qw
  have st : s≠t := fun h => (by decide : (0:Fin 3)≠1) (e.injective h)
  have sw : s≠w := fun h => (by decide : (0:Fin 3)≠2) (e.injective h)
  have tw : t≠w := fun h => (by decide : (1:Fin 3)≠2) (e.injective h)
  have qi := dis i pi
  have pj : ¬p j := fun h => dis j h qj
  let f : Fin 5→Fin k := ![i,j,s,t,w]
  have ij : i≠j := fun h => pj (h ▸ pi)
  have is' : i≠s := fun h => ps (h ▸ pi)
  have it : i≠t := fun h => pt (h ▸ pi)
  have js : j≠s := fun h => qs (h ▸ qj)
  have jt : j≠t := fun h => qt (h ▸ qj)
  have iw : i≠w := fun h => pw (h ▸ pi)
  have jw : j≠w := fun h => qw (h ▸ qj)
  have inj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [f,ij,is',it,js,jt,st,sw,tw,iw,jw,Ne.symm sw,Ne.symm tw,Ne.symm iw,Ne.symm jw,Ne.symm ij,Ne.symm is',Ne.symm it,Ne.symm js,Ne.symm jt,Ne.symm st] at h ⊢
  have whichP (u : Fin 5) : p (f u) ↔ u=0 := by fin_cases u <;> simp [f,pi,pj,ps,pt,pw]
  have whichQ (u : Fin 5) : q (f u) ↔ u=1 := by fin_cases u <;> simp [f,qi,qj,qs,qt,qw]
  let read : V k→ₗ[F] V 5 := LinearMap.pi fun u => LinearMap.proj (f u)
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
end NonicFive

namespace GroupedNonicProduct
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
    (size : k=a+b+5) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (nine : finrank F K=9)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capC : ¬PackA 5 K)
    (ha : a<finrank F (range P)) (hb : b<finrank F (range Q))
    (la : finrank F (ker L)<a) (lb : finrank F (ker M)<b) (room : finrank F (ker D)≤4)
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
  obtain ⟨sx,ux,dx⟩ := SharedNonic.group P Q C L M D law size aSize da db nine capA capB ha la room p i j pi
    (fun m => dis j m qj) (ca i pi) (cb j qj) qj (fun _ h => h) silA both
  obtain ⟨sy,uy,dy⟩ := SharedNonic.group Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (by omega : k=b+a+5) bSize db da nine capB capA hb lb room q j i qj (dis i pi) (cb j qj) (ca i pi) pi
    (fun _ h => h) silB reverse
  have left := ResidualCoordinates.one_output p i pi P C L D (by omega) capA dx ux ca (by
    intro x hx y hy
    have z := from_units p Q both x hx
    simpa [z] using law x y)
  have right := ResidualCoordinates.one_output q j qj Q C M D (by omega) capB dy uy cb (by
    intro x hx y hy
    have z := from_units q P reverse x hx
    simpa [z] using law x y)
  exact capC (NonicFive.recover P Q C L M D law p q dis silA silB (by omega) left right)

end
end GroupedNonicProduct

namespace CriticalNonicFields
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+b+5) (smallA : a=1 ∨ a=2) (smallB : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=9)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capK : ¬PackA 5 K)
    (ab : ¬PackA (a+b+1) (A×B)) (ak : ¬PackA (a+4+1) (A×K)) (bk : ¬PackA (b+4+1) (B×K)) : False := by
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
  exact GroupedNonicProduct.exclude P Q C L M D law size smallA smallB da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end CriticalNonicFields

namespace NonicThreeFieldCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem even_nine (degree : finrank F A=2*a) (nine : finrank F K=9) (capA : ¬PackA (a+1) A)
    (capK : ¬PackA 5 K) : ¬PackA (a+4+1) (A×K) := by
  apply SplitAtEquality.separate (a:=a) (b:=4) (⊥ : Submodule F A)
    (fun x hx y _ => by rw [(Submodule.mem_bot F).mp hx,zero_mul])
    (fun x hx => isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq)))
    (by omega) (by omega) capA capK
  rw [Module.finrank_prod,degree,nine]; omega

theorem fields (size : k=a+b+5) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=9) (capK : ¬PackA 5 K) :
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
  apply CriticalNonicFields.split P Q C L M D rules _ size aSize bSize da db dk capA capB capK ab
    (even_nine da dk capA capK) (even_nine db dk capB capK)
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
end NonicThreeFieldCapacity

namespace HighResidueTriples
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37

/-- In a clean divisor of degree 15 or 17 the three distinct field factors
can have degrees (2,4,9), (2,6,7), (4,4,9), or (4,6,7). None supports the
critical number of independent products. -/
theorem exclude {k : ℕ} {a b c : P}
    (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c) (different : a≠b)
    (small : a.natDegree=2 ∨ a.natDegree=4)
    (pair : (b.natDegree=4 ∧ c.natDegree=9) ∨ (b.natDegree=6 ∧ c.natDegree=7))
    (count : k=a.natDegree/2+7) (p : NonicResidual.Residue k (a*b*c)) : False := by
  have ma := monic₂ ia.ne_zero; have mb := monic₂ ib.ne_zero; have mc := monic₂ ic.ne_zero
  have ab : IsCoprime a b := (ib.coprime_iff_not_dvd.mpr fun div =>
    different (eq_of_monic_of_dvd_of_natDegree_le mb ma div (by omega))).symm
  have ac := UndecicCapacity.cop_of_lt ia.ne_zero ic (by omega)
  have bc := UndecicCapacity.cop_of_lt ib.ne_zero ic (by omega)
  have first := FieldLocalCapacity.transport (a*b) c (ma.mul mb) mc (ac.mul_left bc) p
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  letI : Fact (Irreducible c) := ⟨ic⟩
  letI : FiniteDimensional F (AdjoinRoot a) := ma.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  have da : finrank OddAlgebraRelations.F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
  have db : finrank OddAlgebraRelations.F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  have dc : finrank OddAlgebraRelations.F (AdjoinRoot c)=c.natDegree := finrank_quotient_span_eq_natDegree
  let t := (QuadraticSeptic.crt a b ab).prodCongr (RingEquiv.refl (AdjoinRoot c))
  have pack := ExceptionalResidues.via_equiv t first
  rcases pair with ⟨four,nine⟩|⟨six,seven⟩
  · have cap : ¬PackA 5 (AdjoinRoot c) := by
      intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤5) h; omega
    exact NonicThreeFieldCapacity.fields (a:=a.natDegree/2) (b:=2) (by omega) (by omega)
      (by decide) (by omega) (by omega) (by omega) cap pack
  · have cap : ¬PackA 4 (AdjoinRoot c) := by
      intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤4) h; omega
    exact SexticThreeFieldCapacity.fields (a:=a.natDegree/2) count (by omega)
      (by omega) (by omega) (by omega) cap pack

end
end HighResidueTriples

namespace OddResidualFactor
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors LargeFactorShapes

/-- Taking an odd-degree factor through a proper splitting eventually gives
an irreducible odd-degree divisor. -/
theorem odd_prime (n : ℕ) : ∀ g : P, g.natDegree=n → n%2=1 →
    ∃ c : P, c∣g ∧ Irreducible c ∧ c.natDegree%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g deg odd
    by_cases prime : Irreducible g
    · exact ⟨g,dvd_refl _,prime,by simpa only [deg] using odd⟩
    have nz : g≠0 := by rintro rfl; rw [natDegree_zero] at deg; omega
    obtain ⟨a,b,_,af,bf,_,_,pa,ab,sum⟩ := ordered nz (by omega) prime
    by_cases ao : a.natDegree%2=1
    · obtain ⟨c,ca,ic,oc⟩ := ih a.natDegree (by omega) a rfl ao
      exact ⟨c,ca.trans af,ic,oc⟩
    · obtain ⟨c,cb,ic,oc⟩ := ih b.natDegree (by omega) b rfl (by omega)
      exact ⟨c,cb.trans bf,ic,oc⟩

/-- A clean degree-15 or degree-17 divisor separates into an irreducible odd
factor of degree at least seven and an even part of degree at most ten. -/
theorem split_even {g : P} (degree : g.natDegree=15 ∨ g.natDegree=17) (clean : NoOdd g) :
    ∃ a c : P, g=a*c ∧ a≠0 ∧ Irreducible c ∧ 7≤c.natDegree ∧ c.natDegree%2=1 ∧
      a.natDegree%2=0 ∧ a.natDegree≤10 ∧ a.natDegree+c.natDegree=g.natDegree ∧ NoOdd a := by
  have nz : g≠0 := by rintro rfl; rw [natDegree_zero] at degree; omega
  obtain ⟨c,cf,ic,odd⟩ := odd_prime g.natDegree g rfl (by omega)
  have exclude := clean c cf
  obtain ⟨a,eq⟩ := cf
  have z := nz; rw [eq] at z
  have az := right_ne_zero_of_mul z
  have sum := congrArg natDegree eq
  rw [natDegree_mul ic.ne_zero az] at sum
  have af : a∣g := ⟨c,eq.trans (mul_comm ..)⟩
  exact ⟨a,c,eq.trans (mul_comm ..),az,ic,by omega,odd,by omega,by omega,
    by omega,fun p hp => clean p (hp.trans af)⟩

end
end OddResidualFactor

namespace SquareFactorCut
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F
variable {k b : ℕ} {B : Type} [CommRing B] [Algebra F B]

/-- All products from the kernel of reduction modulo g vanish modulo g².
The remaining algebra therefore recovers a subspace of codimension at most deg g. -/
theorem bound (g : P) (mon : g.Monic) (cap : ¬PackA (b+1) B) (pack : PackA k (AdjoinRoot (g^2)×B)) :
    k≤g.natDegree+b := by
  letI : FiniteDimensional F (AdjoinRoot g) := mon.finite_adjoinRoot
  obtain ⟨E,D,law⟩ := pack
  let X := (LinearMap.fst F (AdjoinRoot (g^2)) B).comp E
  let Y := (LinearMap.snd F (AdjoinRoot (g^2)) B).comp E
  let red := (RepeatedQuadratic.reduce g).toLinearMap.comp X
  have size := red.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at size
  have price := Submodule.finrank_le (range red)
  have degree : finrank F (AdjoinRoot g)=g.natDegree := finrank_quotient_span_eq_natDegree
  by_contra! many
  apply cap
  apply from_subspace (ker red) (Y.comp (ker red).subtype) (D.comp (LinearMap.inr F (AdjoinRoot (g^2)) B)) _ (by omega)
  intro x y
  have zx : RepeatedQuadratic.reduce g (X x.val)=0 := x.property
  have zy : RepeatedQuadratic.reduce g (X y.val)=0 := y.property
  have eq : ((0 : AdjoinRoot (g^2)),Y x.val*Y y.val)=E x.val*E y.val := Prod.ext (RepeatedQuadratic.nil zx zy).symm rfl
  change D (0,Y x.val*Y y.val)=_
  rw [eq,law]

end
end SquareFactorCut

namespace CubedOddField
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
open CoordinatePartition (space mask)
abbrev P := Polynomial F
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem no_anchor {k : ℕ} (large : 6<k) {R : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    (size : finrank F (R×K)+1=2*k) (cap : ¬PackA 4 R)
    (E : V k→ₗ[F] R×K) (D : R×K→ₗ[F] V k) (law : ∀ x y,D (E x*E y)=x*y)
    (i : Fin k) (left : IsUnit (E (unit i)).1) (right : (E (unit i)).2≠0) : False := by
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

theorem effective {k : ℕ} {q : P} (mon : q.Monic) (E : V k→ₗ[F] AdjoinRoot (q^3)×K)
    (D : AdjoinRoot (q^3)×K→ₗ[F] V k) (law : ∀ x y,D (E x*E y)=x*y)
    (T : Submodule F (V k)) (nilp : ∀ x∈T,CubedQuadratic.reduce q (E x).1=0)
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

theorem residual {k r : ℕ} {q : P} [Fact (Irreducible q)] [FiniteDimensional F (AdjoinRoot q)]
    (mon : q.Monic) (two : finrank F (AdjoinRoot q)=2)
    (E : V k→ₗ[F] AdjoinRoot (q^3)×K) (D : AdjoinRoot (q^3)×K→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y) (p : Fin k→Prop)
    (left : ∀ x∈space p,(E x).2=0)
    (right : ∀ x∈space (fun i => ¬p i),CubedQuadratic.reduce q (E x).1=0)
    (three : 3≤finrank F (space p)) (enough : r≤finrank F (space fun i => ¬p i)) : PackA r K := by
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
  have recover (y : V k) (hy : CubedQuadratic.reduce q (L y)=0) :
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
  apply from_subspace T (P.comp T.subtype) (Z.comp (D.comp (LinearMap.inr F (AdjoinRoot (q^3)) K))) _ enough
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

theorem bound {b : ℕ} (large : 3≤b) {q : P} (irr : Irreducible q) (degree : q.natDegree=2)
    {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (odd : finrank F K=2*b+1) (fieldCap : ¬PackA (b+1) K) :
    ¬PackA (b+4) (AdjoinRoot (q^3)×K) := by
  classical
  rintro ⟨E,D,law⟩
  let mon := Packing37.monic₂ irr.ne_zero
  letI : Fact (Irreducible q) := ⟨irr⟩
  letI : FiniteDimensional F (AdjoinRoot q) := mon.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot (q^3)) := (mon.pow 3).finite_adjoinRoot
  have two : finrank F (AdjoinRoot q)=2 := finrank_quotient_span_eq_natDegree.trans degree
  have size : finrank F (AdjoinRoot (q^3)×K)+1=2*(b+4) := by
    have d : finrank F (AdjoinRoot (q^3))=(q^3).natDegree := finrank_quotient_span_eq_natDegree
    rw [Module.finrank_prod,d,natDegree_pow,degree,odd]; omega
  let L := (LinearMap.fst F (AdjoinRoot (q^3)) K).comp E
  let P := (LinearMap.snd F (AdjoinRoot (q^3)) K).comp E
  let p (i : Fin (b+4)) := P (unit i)=0
  have left (x) (hx : x∈space p) : (E x).2=0 := CoordinatePartition.from_units p P (fun _ hi => hi) x hx
  have right (x) (hx : x∈space fun i => ¬p i) : CubedQuadratic.reduce q (E x).1=0 := by
    apply CoordinatePartition.from_units (fun i => ¬p i) ((CubedQuadratic.reduce q).toLinearMap.comp L) _ x hx
    intro i hi
    by_contra nz
    exact no_anchor (by omega) size (CubedQuadratic.obstruction irr degree) E D law i (CubedSeptic.outside irr _ nz) hi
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
  have narrow : finrank F (space fun i => ¬p i)≤b+1 := by
    by_contra! high
    have pair : ¬PackA (1+b+1) (AdjoinRoot q×K) := by
      have leftCap : ¬PackA (1+1) (AdjoinRoot q) := by
        intro h; have cut := FieldLocalCapacity.elementary h; omega
      refine SplitAtEquality.separate (a:=1) (b:=b) (⊥ : Submodule F (AdjoinRoot q))
        (fun x hx y _ => by rw [(Submodule.mem_bot F).mp hx,zero_mul])
        (fun x hx => isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq))) (by omega) (by omega) leftCap fieldCap ?_
      rw [Module.finrank_prod,two,odd]; omega
    exact pair (effective mon E D law _ right (1+b+1) (by omega))
  have dims := CoordinatePartition.dims p
  exact fieldCap (residual mon two E D law p left right (by omega) (by omega))

end
end CubedOddField

namespace FifteenPrimaryBounds
noncomputable section
open Module Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37

theorem square_odd {g c : P} (nz : g≠0) (ic : Irreducible c) (cop : IsCoprime g c)
    (degree : 2*g.natDegree+c.natDegree=15) (odd : 7≤c.natDegree)
    (p : NonicResidual.Residue 8 ((g^2)*c)) : False := by
  letI : Fact (Irreducible c) := ⟨ic⟩
  have mon := monic₂ nz
  have mc := monic₂ ic.ne_zero
  have a := FieldLocalCapacity.transport (g^2) c (mon.pow 2) mc cop.pow_left p
  have tooSmall := SquareFactorCut.bound g mon (PrimaryFactorBounds.field ic) a
  unfold PrimaryFactorBounds.capacity at tooSmall
  split_ifs at tooSmall <;> omega

theorem cube_nine {q c : P} (iq : Irreducible q) (ic : Irreducible c)
    (dq : q.natDegree=2) (dc : c.natDegree=9) (p : NonicResidual.Residue 8 ((q^3)*c)) : False := by
  letI : Fact (Irreducible c) := ⟨ic⟩
  have mc := monic₂ ic.ne_zero
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  have cop := UndecicCapacity.cop_of_lt iq.ne_zero ic (by omega)
  have a := FieldLocalCapacity.transport (q^3) c ((monic₂ iq.ne_zero).pow 3) mc cop.pow_left p
  have size : finrank F (AdjoinRoot c)=9 := finrank_quotient_span_eq_natDegree.trans dc
  have cap : ¬PackA 5 (AdjoinRoot c) := by
    intro h; have k := FieldLocalCapacity.residue_field c mc (by decide : 4≤5) h; omega
  exact CubedOddField.bound (b:=4) (by decide) iq dq size cap a

theorem square_quartic_seven {q b c : P} (iq : Irreducible q) (ib : Irreducible b) (ic : Irreducible c)
    (dq : q.natDegree=2) (db : b.natDegree=4) (dc : c.natDegree=7)
    (p : NonicResidual.Residue 8 ((q^2)*(b*c))) : False := by
  letI : Fact (Irreducible b) := ⟨ib⟩
  letI : Fact (Irreducible c) := ⟨ic⟩
  have mq := monic₂ iq.ne_zero; have mb := monic₂ ib.ne_zero; have mc := monic₂ ic.ne_zero
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  have qb := UndecicCapacity.cop_of_lt iq.ne_zero ib (by omega)
  have qc := UndecicCapacity.cop_of_lt iq.ne_zero ic (by omega)
  have bc := UndecicCapacity.cop_of_lt ib.ne_zero ic (by omega)
  have t := FieldLocalCapacity.transport (q^2) (b*c) (mq.pow 2) (mb.mul mc) (qb.mul_right qc).pow_left p
  have sizeB : finrank F (AdjoinRoot b)=4 := finrank_quotient_span_eq_natDegree.trans db
  have sizeC : finrank F (AdjoinRoot c)=7 := finrank_quotient_span_eq_natDegree.trans dc
  have capB : ¬PackA 3 (AdjoinRoot b) := by
    intro h
    have k := FieldLocalCapacity.elementary h
    change 2*3≤finrank F (AdjoinRoot b)+1 at k
    rw [sizeB] at k
    omega
  have capC : ¬PackA 4 (AdjoinRoot c) := by
    intro h; have k := FieldLocalCapacity.residue_field c mc (by decide : 4≤4) h; omega
  have cap : ¬PackA 6 (AdjoinRoot (b*c)) := fun h =>
    ThreeFieldCapacity.even_seven (a:=2) sizeB sizeC capB capC (ExceptionalResidues.via_equiv (QuadraticSeptic.crt b c bc) h)
  have impossible := SquareFactorCut.bound (b:=5) q mq cap t
  omega

end
end FifteenPrimaryBounds

namespace FifteenQuadraticResidue
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors LargeFactorShapes FifteenPrimaryBounds

/-- A clean degree-15 divisor containing the quadratic place cannot recover
eight binary products. Remove the quadratic first. Its degree-13 complement
has an odd prime factor of degree at least seven, leaving at most six degrees
of even factors to consider. -/
theorem exclude {z : Divisor} (weight : wt z=15) (cl : Clear z) (has : Q.p∣z.p)
    (pack : NonicResidual.Residue 8 z.p) : False := by
  obtain ⟨degree,no⟩ := clean cl
  have dq := quadratic_degree
  have iq := irr Q.nz (Or.inl dq) (fun t h => no t (h.trans has))
  obtain ⟨r,zr⟩ := has
  have z0 := z.nz; rw [zr] at z0
  have rz := right_ne_zero_of_mul z0
  have dr := congrArg natDegree zr
  rw [natDegree_mul Q.nz rz] at dr
  obtain ⟨c,cf,ic,odd⟩ := OddResidualFactor.odd_prime 13 r (by omega) (by decide)
  have rf : r∣z.p := ⟨Q.p,zr.trans (mul_comm ..)⟩
  have nc := no c (cf.trans rf)
  have low : 7≤c.natDegree := by omega
  obtain ⟨a,ra⟩ := cf
  have nz := rz; rw [ra] at nz
  have az := right_ne_zero_of_mul nz
  have sum := congrArg natDegree ra
  rw [natDegree_mul ic.ne_zero az] at sum
  have af : a∣r := ⟨c,ra.trans (mul_comm ..)⟩
  have na : NoOdd a := fun p h => no p ((h.trans af).trans rf)
  have cop := UndecicCapacity.cop_of_lt Q.nz ic (by omega)
  have transport (g : P) (eq : z.p=g) : NonicResidual.Residue 8 g := eq ▸ pack
  have options : a.natDegree=0 ∨ a.natDegree=2 ∨ a.natDegree=4 ∨ a.natDegree=6 := by omega
  rcases options with zero|two|four|six
  · have one := eq_one_of_monic_natDegree_zero (monic₂ az) zero
    have p := transport (Q.p*c) (by rw [zr,ra,one,mul_one])
    exact PrimaryFactorBounds.two_fields iq ic (by omega) cop
      (by simp [dq,PrimaryFactorBounds.capacity])
      (by unfold PrimaryFactorBounds.capacity; rw [dq]; split_ifs <;> omega) p
  · have aq := UndecicCapacity.quadratic_eq (irr az (Or.inl two) na) two
    exact square_odd Q.nz ic cop (by omega) low (transport _ (by rw [zr,ra,aq]; ring))
  · have dc : c.natDegree=9 := by omega
    rcases quartic az four na with ia|sq
    · exact HighResidueTriples.exclude iq ia ic (fun eq => by rw [eq] at dq; omega)
        (Or.inl dq) (Or.inl ⟨four,dc⟩) (by omega) (transport _ (by rw [zr,ra]; ring))
    · exact cube_nine iq ic dq dc (transport _ (by rw [zr,ra,sq]; ring))
  · have dc : c.natDegree=7 := by omega
    by_cases ia : Irreducible a
    · exact HighResidueTriples.exclude iq ia ic (fun eq => by rw [eq] at dq; omega)
        (Or.inl dq) (Or.inr ⟨six,dc⟩) (by omega) (transport _ (by rw [zr,ra]; ring))
    obtain ⟨u,v,uv,uf,vf,uz,vz,pos,le,ds⟩ := ordered az (by omega) ia
    have nu := na u uf
    have nv := na v vf
    have du : u.natDegree=2 := by omega
    have dv : v.natDegree=4 := by omega
    have uq := UndecicCapacity.quadratic_eq (irr uz (Or.inl du) (fun p h => na p (h.trans uf))) du
    rcases quartic vz dv (fun p h => na p (h.trans vf)) with iv|sq
    · exact square_quartic_seven iq iv ic dq dv dc (transport _ (by rw [zr,ra,uv,uq]; ring))
    · exact square_odd (g:=Q.p^2) (pow_ne_zero 2 Q.nz) ic cop.pow_left
        (by rw [natDegree_pow,dq,dc]) low (transport _ (by rw [zr,ra,uv,uq,sq]; ring))

end
end FifteenQuadraticResidue

namespace SeventeenResidue
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors LargeFactorShapes ThirteenCapacity

/-- A clean degree-17 divisor without the quadratic place cannot carry nine
independent binary products. -/
theorem exclude {z : Divisor} (weight : wt z=17) (cl : Clear z) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 9 z.p) : False := by
  obtain ⟨degree,no⟩ := clean cl
  obtain ⟨a,c,eq,az,ic,lower,odd,even,upper,sum,_⟩ :=
    OddResidualFactor.split_even (Or.inr (degree.trans weight)) no
  have af : a∣z.p := ⟨c,eq⟩
  have tiny := small_factors z.nz no free
  have atiny : NoSmall a := fun v h => tiny v (h.trans af)
  have digits := tiny a af
  rw [eq] at pack
  by_cases zero : a.natDegree=0
  · have one := eq_one_of_monic_natDegree_zero (monic₂ az) zero
    rw [one,one_mul] at pack
    have impossible := Width53.field (by decide : 4≤9) ic pack
    omega
  by_cases ia : Irreducible a
  · have cop : IsCoprime a c := by
      by_cases le : a.natDegree<c.natDegree
      · exact UndecicCapacity.cop_of_lt az ic le
      · exact (UndecicCapacity.cop_of_lt ic.ne_zero ia (by omega)).symm
    exact PrimaryFactorBounds.two_fields ia ic (by omega) cop
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega)
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega) pack
  obtain ⟨u,v,uv,uf,vf,uz,vz,pos,le,ds⟩ := ordered az (by omega) ia
  have nu := atiny u uf
  have nv := atiny v vf
  have du : u.natDegree=4 := by omega
  have pair : (v.natDegree=4 ∧ c.natDegree=9) ∨ (v.natDegree=6 ∧ c.natDegree=7) := by omega
  have iu := prime uz (fun t h => atiny t (h.trans uf)) (Or.inl du)
  have iv := prime vz (fun t h => atiny t (h.trans vf)) (by omega)
  rw [uv] at pack
  by_cases same : u=v
  · subst v
    rw [←pow_two] at pack
    exact PrimaryFactorBounds.square_field iu ic (by omega)
      (UndecicCapacity.cop_of_lt uz ic (by omega)).pow_left (by omega)
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega) pack
  exact HighResidueTriples.exclude iu iv ic same (Or.inr du) pair (by omega) pack

end
end SeventeenResidue

#print axioms HighResidueTriples.exclude
#print axioms FifteenQuadraticResidue.exclude
#print axioms SeventeenResidue.exclude

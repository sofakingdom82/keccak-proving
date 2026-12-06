/-
Critical binary residue packings at degrees 17 and 19 in the width-74 investigation.
For the two remaining profiles, the exceptional modulus must be squarefree
and factor into three small even-degree irreducibles and one septic.

The prime-degree product-space estimate specializes the linear Cauchy–Davenport
theorem of Eliahou, Kervaire and Lecouvey. The support arguments apply it to
the track's binary polynomial product-recovery model.
sofakingdom82 with Codex, December 2026.
-/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.OrderOfElement
import PackingSquareFactors

/- A finite binary specialization of linear Cauchy-Davenport.
   Background: S. Eliahou, M. Kervaire and C. Lecouvey,
   On the product of vector spaces in a commutative field extension,
   Example 5.2, https://arxiv.org/abs/0802.4186.
   The proof below uses the dimension-preserving linear transform. -/
namespace PrimeProductDimension
noncomputable section
open Module LinearMap OddAlgebraRelations NineFieldProducts
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem scalar {S : Submodule F K} (prime : (finrank F K).Prime)
    (pos : 0<finrank F S) (proper : finrank F S<finrank F K)
    {w : K} (nw : w≠0) (closed : ∀ z∈S,w*z∈S) : w=1 := by
  have little := SmallFieldProducts.stabilizes S nw closed
  have whole := SmallFieldProducts.stabilizes (⊤ : Submodule F K) nw (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at whole
  have gcd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one whole) (orderOf_dvd_of_pow_eq_one little)
  have cop := prime.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt proper) (Nat.le_of_dvd pos h))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,cop.gcd_eq_one] at gcd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gcd)

theorem bound (prime : (finrank F K).Prime) (P Q W : Submodule F K) (np : P≠⊥) (nq : Q≠⊥)
    (proper : finrank F W<finrank F K) (products : ∀ p∈P,∀ q∈Q,p*q∈W) :
    finrank F P+finrank F Q≤finrank F W+1 := by
  classical
  generalize hq : finrank F Q=n
  induction n using Nat.strong_induction_on generalizing P Q W with
  | ind n ih =>
    obtain ⟨q,memq,qn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nq
    have dp := Submodule.one_le_finrank_iff.mpr np
    have scaleP := SmallFieldProducts.scale_inj P W qn (fun p hp => mul_comm p q ▸ products p hp q memq)
    have upper := LinearMap.finrank_le_finrank_of_injective scaleP
    by_cases existsCut : ∃ p∈P,p≠0 ∧ ¬scaled (p/q) Q≤P
    · obtain ⟨p,hp,pn,cut⟩ := existsCut
      let x := p/q
      have xn : x≠0 := div_ne_zero pn qn
      let S := scaled x Q
      let T := P⊓S
      let R := P⊔S
      have ds : finrank F S=n := (scaled_rank xn Q).trans hq
      have hit : p∈T := ⟨hp,q,memq,by change p/q*q=p; field_simp⟩
      have nonT : T≠⊥ := fun eq => pn ((Submodule.mem_bot F).mp (eq ▸ hit))
      have nonR : R≠⊥ := fun eq => np (eq_bot_iff.mpr (le_sup_left.trans (le_of_eq eq)))
      have sub : T≤S := inf_le_right
      have less : finrank F T<n := by
        by_contra! big
        have same := Submodule.eq_of_le_of_finrank_le sub (ds ▸ big)
        exact cut ((le_of_eq same.symm).trans inf_le_left)
      have moved := transformed P Q W products x
      have dw := scaled_rank xn W
      have cap := ih (finrank F T) less R T (scaled x W) nonR nonT (dw ▸ proper)
        (fun r hr t ht => mul_comm t r ▸ moved t ht r hr) rfl
      have eq : finrank F R+finrank F T=finrank F P+finrank F S := Submodule.finrank_sup_add_finrank_inf_eq P S
      omega
    · have one (v : K) (hv : v∈Q) (vn : v≠0) : v=q := by
        apply (div_eq_one_iff_eq qn).mp
        apply scalar prime dp (upper.trans_lt proper) (div_ne_zero vn qn)
        intro p hp
        by_cases z : p=0
        · simp [z]
        have inside : scaled (p/q) Q≤P := by
          by_contra h
          exact existsCut ⟨p,hp,z,h⟩
        apply inside
        exact ⟨v,hv,by change p/q*v=v/q*p; ring⟩
      have sub : Q≤Submodule.span F {q} := by
        intro v hv
        by_cases z : v=0
        · rw [z]; exact Submodule.zero_mem _
        · rw [one v hv z]; exact Submodule.subset_span (Set.mem_singleton _)
      have small := Submodule.finrank_mono sub
      rw [finrank_span_singleton qn] at small
      omega

end
end PrimeProductDimension

namespace UndecicSix
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F K]

theorem spare (p q : Fin k→Prop) (dis : ∀ i,p i → ¬q i)
    (room : finrank F (space p)+finrank F (space q)+4≤k) :
    ∃ f : Fin 4 ↪ Fin k,∀ j,¬p (f j) ∧ ¬q (f j) := by
  classical
  let X := Finset.univ.filter p
  let Y := Finset.univ.filter q
  have apart : Disjoint X Y := Finset.disjoint_left.mpr (fun i hi he => dis i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp he).2)
  have card := Finset.card_sdiff_of_subset (Finset.subset_univ (X∪Y))
  rw [Finset.card_union_of_disjoint apart,Finset.card_univ,Fintype.card_fin] at card
  have x : finrank F (space p)=X.card := ResidualCoordinates.dim p
  have y : finrank F (space q)=Y.card := ResidualCoordinates.dim q
  let Z := Finset.univ\(X∪Y)
  have enough : 4≤Fintype.card ↥Z := by rw [Fintype.card_coe]; change 4≤(Finset.univ\(X∪Y)).card; omega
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
    (room : finrank F (space p)+finrank F (space q)+4≤k)
    (left : ∃ i,p i ∧ D (C (unit i)*C (unit i))∈space p ∧ D (C (unit i)*C (unit i)) i=1)
    (right : ∃ j,q j ∧ D (C (unit j)*C (unit j))∈space q ∧ D (C (unit j)*C (unit j)) j=1) : PackA 6 K := by
  classical
  obtain ⟨i,pi,si,vi⟩ := left
  obtain ⟨j,qj,sj,vj⟩ := right
  obtain ⟨e,out⟩ := spare p q dis room
  let s := e 0
  let t := e 1
  let w := e 2
  let z := e 3
  obtain ⟨ps,qs⟩ := out 0
  obtain ⟨pt,qt⟩ := out 1
  obtain ⟨pw,qw⟩ := out 2
  obtain ⟨pz,qz⟩ := out 3
  change ¬p s at ps
  change ¬q s at qs
  change ¬p t at pt
  change ¬q t at qt
  change ¬p w at pw
  change ¬q w at qw
  change ¬p z at pz
  change ¬q z at qz
  have st : s≠t := fun h => (by decide : (0:Fin 4)≠1) (e.injective h)
  have sw : s≠w := fun h => (by decide : (0:Fin 4)≠2) (e.injective h)
  have tw : t≠w := fun h => (by decide : (1:Fin 4)≠2) (e.injective h)
  have qi := dis i pi
  have pj : ¬p j := fun h => dis j h qj
  let f : Fin 6→Fin k := ![i,j,s,t,w,z]
  have ij : i≠j := fun h => pj (h ▸ pi)
  have is' : i≠s := fun h => ps (h ▸ pi)
  have it : i≠t := fun h => pt (h ▸ pi)
  have js : j≠s := fun h => qs (h ▸ qj)
  have jt : j≠t := fun h => qt (h ▸ qj)
  have iw : i≠w := fun h => pw (h ▸ pi)
  have jw : j≠w := fun h => qw (h ▸ qj)
  have iz : i≠z := fun h => pz (h ▸ pi)
  have jz : j≠z := fun h => qz (h ▸ qj)
  have sz : s≠z := fun h => (by decide : (0:Fin 4)≠3) (e.injective h)
  have tz : t≠z := fun h => (by decide : (1:Fin 4)≠3) (e.injective h)
  have wz : w≠z := fun h => (by decide : (2:Fin 4)≠3) (e.injective h)
  have inj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [f,iz,jz,sz,tz,wz,Ne.symm iz,Ne.symm jz,Ne.symm sz,Ne.symm tz,Ne.symm wz,ij,is',it,js,jt,st,sw,tw,iw,jw,Ne.symm sw,Ne.symm tw,Ne.symm iw,Ne.symm jw,Ne.symm ij,Ne.symm is',Ne.symm it,Ne.symm js,Ne.symm jt,Ne.symm st] at h ⊢
  have whichP (u : Fin 6) : p (f u) ↔ u=0 := by fin_cases u <;> simp [f,pi,pj,ps,pt,pw,pz]
  have whichQ (u : Fin 6) : q (f u) ↔ u=1 := by fin_cases u <;> simp [f,qi,qj,qs,qt,qw,qz]
  let read : V k→ₗ[F] V 6 := LinearMap.pi fun u => LinearMap.proj (f u)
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
end UndecicSix

namespace SharedUndecic
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem group (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+6) (small : a=1 ∨ a=2) (deg : finrank F A=2*a) (degB : finrank F B=2*b) (eleven : finrank F K=11)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (high : a<finrank F (range P))
    (low : finrank F (ker L)<a) (room : finrank F (ker D)≤5)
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
  have prime : (finrank F K).Prime := eleven ▸ (by decide : Nat.Prime 11)
  have lin := PrimeProductDimension.bound prime (S.map C) (T.map C) (ker D) nonS nonT (by omega) products
  have bound : finrank F (S.map C)+finrank F (T.map C)≤6 := by omega
  have pos := Submodule.one_le_finrank_iff.mpr nonS
  have ⟨maxSize,support⟩ := SmallFieldGroup.limits p i pi U P L small deg us (by omega) high low present pureA
  change finrank F S≤a+1 at maxSize
  exact ⟨by change finrank F S=_; omega,by change finrank F (S.map C)=_; omega,support⟩

end
end SharedUndecic

namespace GroupedUndecicProduct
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
    (size : k=a+b+6) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (eleven : finrank F K=11)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capC : ¬PackA 6 K)
    (ha : a<finrank F (range P)) (hb : b<finrank F (range Q))
    (la : finrank F (ker L)<a) (lb : finrank F (ker M)<b) (room : finrank F (ker D)≤5)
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
  obtain ⟨sx,ux,dx⟩ := SharedUndecic.group P Q C L M D law size aSize da db eleven capA capB ha la room p i j pi
    (fun m => dis j m qj) (ca i pi) (cb j qj) qj (fun _ h => h) silA both
  obtain ⟨sy,uy,dy⟩ := SharedUndecic.group Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (by omega : k=b+a+6) bSize db da eleven capB capA hb lb room q j i qj (dis i pi) (cb j qj) (ca i pi) pi
    (fun _ h => h) silB reverse
  have left := ResidualCoordinates.one_output p i pi P C L D (by omega) capA dx ux ca (by
    intro x hx y hy
    have z := from_units p Q both x hx
    simpa [z] using law x y)
  have right := ResidualCoordinates.one_output q j qj Q C M D (by omega) capB dy uy cb (by
    intro x hx y hy
    have z := from_units q P reverse x hx
    simpa [z] using law x y)
  exact capC (UndecicSix.recover P Q C L M D law p q dis silA silB (by omega) left right)

end
end GroupedUndecicProduct

namespace CriticalUndecicFields
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+b+6) (smallA : a=1 ∨ a=2) (smallB : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=11)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA (b+1) B) (capK : ¬PackA 6 K)
    (ab : ¬PackA (a+b+1) (A×B)) (ak : ¬PackA (a+5+1) (A×K)) (bk : ¬PackA (b+5+1) (B×K)) : False := by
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
  exact GroupedUndecicProduct.exclude P Q C L M D law size smallA smallB da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end CriticalUndecicFields

namespace UndecicThreeFieldCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem even_eleven (degree : finrank F A=2*a) (eleven : finrank F K=11) (capA : ¬PackA (a+1) A)
    (capK : ¬PackA 6 K) : ¬PackA (a+5+1) (A×K) := by
  apply SplitAtEquality.separate (a:=a) (b:=5) (⊥ : Submodule F A)
    (fun x hx y _ => by rw [(Submodule.mem_bot F).mp hx,zero_mul])
    (fun x hx => isUnit_iff_ne_zero.mpr (fun eq => hx ((Submodule.mem_bot F).mpr eq)))
    (by omega) (by omega) capA capK
  rw [Module.finrank_prod,degree,eleven]; omega

theorem fields (size : k=a+b+6) (aSize : a=1 ∨ a=2) (bSize : b=1 ∨ b=2)
    (da : finrank F A=2*a) (db : finrank F B=2*b) (dk : finrank F K=11) (capK : ¬PackA 6 K) :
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
  apply CriticalUndecicFields.split P Q C L M D rules _ size aSize bSize da db dk capA capB capK ab
    (even_eleven da dk capA capK) (even_eleven db dk capB capK)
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
end UndecicThreeFieldCapacity

namespace GeneralSexticGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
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

/-- A sextic field used on a support group missing the odd field and also used
on its complement loses too many independent coordinates. -/
theorem limit (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (qi : Q (unit i)≠0) (qj : Q (unit j)≠0) (noK : ∀ t,p t → C (unit t)=0)
    (small : (∀ t,p t → P (unit t)=0) ∨ (P (unit i)≠0 ∧ ∀ t,¬p t → P (unit t)=0))
    (cross : ∀ u∈space p,∀ v∈space (fun t => ¬p t),M (Q u*Q v)=0)
    (da : finrank F A=2*a) (high : 4≤finrank F (range Q)) (low : finrank F (ker M)≤2)
    (capK : ¬PackA (b+1) K) (capAK : ¬PackA (a+b+1) (A×K)) : k≤a+b+3 := by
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
    have uh : finrank F H≤a+b := by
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
    have uh : finrank F H≤b := by
      by_contra! many
      apply capK
      apply from_subspace H (C.comp H.subtype) D _ (by omega)
      intro x y
      have z : Q x.val=0 := hq x.property
      have v : P x.val=0 := from_units (fun t => ¬p t) P noA x.val (ht x.property)
      simpa [z,v] using law x.val y.val
    omega

end
end GeneralSexticGroup

namespace GeneralNonicGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem group (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K)
    (L : A→ₗ[F] V k) (M : B→ₗ[F] V k) (D : K→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (size : k=a+b+5) (deg : finrank F A=2*a) (degB : finrank F B=2*b) (nine : finrank F K=9)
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
  have ⟨maxSize,support⟩ := FieldGroupDimension.limits p i pi U P L deg us (by omega) high low present pureA
  change finrank F S≤a+1 at maxSize
  exact ⟨by change finrank F S=_; omega,by change finrank F (S.map C)=_; omega,support⟩

end
end GeneralNonicGroup

namespace GeneralGroupedNonic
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
    (size : k=a+b+5)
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
  obtain ⟨sx,ux,dx⟩ := GeneralNonicGroup.group P Q C L M D law size da db nine capA capB ha la room p i j pi
    (fun m => dis j m qj) (ca i pi) (cb j qj) qj (fun _ h => h) silA both
  obtain ⟨sy,uy,dy⟩ := GeneralNonicGroup.group Q P C M L D (fun x y => by rw [add_comm (M _) (L _)]; exact law x y)
    (by omega : k=b+a+5) db da nine capB capA hb lb room q j i qj (dis i pi) (cb j qj) (ca i pi) pi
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
end GeneralGroupedNonic

namespace SexticNonicSupport
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+8) (small : a=1 ∨ a=2) (da : finrank F A=2*a) (db : finrank F B=6) (dk : finrank F K=9)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA 4 B) (capK : ¬PackA 5 K)
    (ab : ¬PackA (a+3+1) (A×B)) (ak : ¬PackA (a+4+1) (A×K)) (bk : ¬PackA 8 (B×K)) : False := by
  classical
  have al (x y) : L (P x*P y)+(M.coprod D) ((Q.prod C) x*(Q.prod C) y)=x*y := (add_assoc ..).symm.trans (law x y)
  have bl (x y) : M (Q x*Q y)+(L.coprod D) ((P.prod C) x*(P.prod C) y)=x*y := by
    change M (Q x*Q y)+(L (P x*P y)+D (C x*C y))=x*y
    rw [add_left_comm,←add_assoc,law]
  have cl (x y) : D (C x*C y)+(L.coprod M) ((P.prod Q) x*(P.prod Q) y)=x*y := (add_comm ..).trans (law x y)
  obtain ⟨ha,la⟩ := FactorRankBounds.bounds (n:=7) P (Q.prod C) L (M.coprod D) al bk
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
    have bound := GeneralSexticGroup.limit P Q C L M D law p i j pi nj qi qj noK oneSide cross da (by omega) (by omega) capK ak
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
    have bd := SeparateSupports.disjoint_bound (b:=7) P (Q.prod C) L (M.coprod D) al capA bk (by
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
  exact GeneralGroupedNonic.exclude (b:=3) P Q C L M D law (by omega) da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end SexticNonicSupport

namespace SexticNonicCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem fields (size : k=a+8) (aSize : a=1 ∨ a=2)
    (da : finrank F A=2*a) (db : finrank F B=6) (dk : finrank F K=9) (capK : ¬PackA 5 K) :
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
  apply SexticNonicSupport.split P Q C L M D rules _ size aSize da db dk capA capB capK ab
    (NonicThreeFieldCapacity.even_nine da dk capA capK) (NonicThreeFieldCapacity.even_nine (a:=3) db dk capB capK)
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
end SexticNonicCapacity

namespace OcticGroup
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem fixed_three (degree : finrank F K=8) {S : Submodule F K} (dim : finrank F S=3)
    {w : K} (nz : w≠0) (closed : ∀ x∈S,w*x∈S) : w=1 := by
  have a := SmallFieldProducts.stabilizes S nz closed
  have b := SmallFieldProducts.stabilizes (⊤ : Submodule F K) nz (fun _ _ => Submodule.mem_top)
  rw [finrank_top,degree] at b
  rw [dim] at a
  have gcd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gcd)
theorem three_side (P Q W : Submodule F K) (degree : finrank F K=8)
    (dim : finrank F P=3) (small : finrank F W≤3)
    (products : ∀ a∈Q,∀ x∈P,a*x∈W) : finrank F Q≤1 := by
  by_contra! many
  obtain ⟨a,aq,an⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F Q))
  let L := SmallFieldProducts.scale P W a (products a aq)
  have inj : Function.Injective L := SmallFieldProducts.scale_inj P W an (products a aq)
  have size := LinearMap.finrank_le_finrank_of_injective inj
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega : finrank F P=finrank F W)).mp inj
  have same (b : K) (bq : b∈Q) (bn : b≠0) : b=a := by
    have eq := fixed_three degree dim (div_ne_zero bn an) (w:=b/a) (by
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


theorem separate {k : ℕ} (p : Fin k→Prop) (i j : Fin k) (pi : p i) (nj : ¬p j)
    (Q : V k→ₗ[F] K) (M : K→ₗ[F] V k) (qi : Q (unit i)≠0) (qj : Q (unit j)≠0)
    (degree : finrank F K=8) (high : 5≤finrank F (range Q)) (low : finrank F (ker M)≤3)
    (cross : ∀ u∈space p,∀ v∈space (fun t => ¬p t),M (Q u*Q v)=0) : False := by
  let U := (space p).map Q
  let V' := (space fun t => ¬p t).map Q
  have iu : Q (unit i)∈U := ⟨unit i,SmallFieldGroup.unit_mem pi,rfl⟩
  have jv : Q (unit j)∈V' := ⟨unit j,SmallFieldGroup.unit_mem nj,rfl⟩
  have prod (u) (hu : u∈U) (v) (hv : v∈V') : u*v∈ker M := by
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact cross x hx y hy
  have flip (v) (hv : v∈V') (u) (hu : u∈U) : v*u∈ker M := mul_comm u v ▸ prod u hu v hv
  have maxU := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj U (ker M) qj (flip _ jv))
  have maxV := LinearMap.finrank_le_finrank_of_injective (SmallFieldProducts.scale_inj V' (ker M) qi (prod _ iu))
  have sum : finrank F (range Q)≤finrank F U+finrank F V' := SplitSexticGroup.rank_cover p Q
  by_cases full : finrank F U=3
  · have one := three_side U V' (ker M) degree full low flip
    omega
  · have one := three_side V' U (ker M) degree (by omega) low prod
    omega

end
end OcticGroup

namespace OcticSepticSupport
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (size : k=a+8) (small : a=1 ∨ a=2) (da : finrank F A=2*a) (db : finrank F B=8) (dk : finrank F K=7)
    (capA : ¬PackA (a+1) A) (capB : ¬PackA 5 B) (capK : ¬PackA 4 K)
    (ab : ¬PackA (a+4+1) (A×B)) (ak : ¬PackA (a+3+1) (A×K)) (bk : ¬PackA 8 (B×K)) : False := by
  classical
  have al (x y) : L (P x*P y)+(M.coprod D) ((Q.prod C) x*(Q.prod C) y)=x*y := (add_assoc ..).symm.trans (law x y)
  have bl (x y) : M (Q x*Q y)+(L.coprod D) ((P.prod C) x*(P.prod C) y)=x*y := by
    change M (Q x*Q y)+(L (P x*P y)+D (C x*C y))=x*y
    rw [add_left_comm,←add_assoc,law]
  have cl (x y) : D (C x*C y)+(L.coprod M) ((P.prod Q) x*(P.prod Q) y)=x*y := (add_comm ..).trans (law x y)
  obtain ⟨ha,la⟩ := FactorRankBounds.bounds (n:=7) P (Q.prod C) L (M.coprod D) al bk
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
    exact OcticGroup.separate p i j pi nj Q M qi qj db (by omega) (by omega) cross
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
    have bd := SeparateSupports.disjoint_bound (b:=7) P (Q.prod C) L (M.coprod D) al capA bk (by
      intro j pj; exact Prod.ext (dis j pj) ((af i j pi pj).2.mp z))
    omega
  have cb (i) (qi : Q (unit i)≠0) : C (unit i)≠0 := by
    intro z
    by_cases other : ∃ j,Q (unit j)≠0 ∧ C (unit j)≠0
    · obtain ⟨j,qj,cj⟩ := other
      exact cut (fun t => Q (unit t)≠0 ∧ C (unit t)=0) i j ⟨qi,z⟩ (fun h => cj h.2) qi qj
        (fun _ h => h.2) (Or.inl fun t h => reverse t h.1)
    · have bd := SeparateSupports.disjoint_bound (a:=4) Q (P.prod C) M (L.coprod D) bl capB ak (by
        intro t qt; exact Prod.ext (reverse t qt) (Classical.byContradiction fun ct => other ⟨t,qt,ct⟩))
      omega
  exact GroupedEvenSeptic.exclude (b:=4) P Q C L M D law (by omega) da db dk capA capB capK
    (by omega) (by omega) (by omega) (by omega) (by omega) dis ca cb

end
end OcticSepticSupport

namespace OcticSepticCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k a : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem fields (size : k=a+8) (aSize : a=1 ∨ a=2)
    (da : finrank F A=2*a) (db : finrank F B=8) (dk : finrank F K=7) (capK : ¬PackA 4 K) :
    ¬PackA k ((A×B)×K) := by
  classical
  have capA : ¬PackA (a+1) A := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have capB : ¬PackA 5 B := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have ab : ¬PackA (a+4+1) (A×B) := by
    apply ShortLocalAlgebra.product (a:=a) (b:=4) (⊥ : Submodule F A)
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
  apply OcticSepticSupport.split P Q C L M D rules _ size aSize da db dk capA capB capK ab
    (ThreeFieldCapacity.even_seven da dk capA capK) (ThreeFieldCapacity.even_seven (a:=4) db dk capB capK)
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
end OcticSepticCapacity

namespace CriticalTriples44
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37

/-- A degree-eleven odd factor paired with a quartic, or a degree-nine
    odd factor paired with a sextic, or a septic paired with an octic,
    excludes both critical channel counts. -/
theorem exclude {k : ℕ} {a b c : P}
    (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c) (different : a≠b)
    (small : a.natDegree=2 ∨ a.natDegree=4)
    (pair : (b.natDegree=4 ∧ c.natDegree=11) ∨ (b.natDegree=6 ∧ c.natDegree=9) ∨ (b.natDegree=8 ∧ c.natDegree=7))
    (count : k=a.natDegree/2+8) (p : NonicResidual.Residue k (a*b*c)) : False := by
  have ma := monic₂ ia.ne_zero; have mb := monic₂ ib.ne_zero; have mc := monic₂ ic.ne_zero
  have ab : IsCoprime a b := (ib.coprime_iff_not_dvd.mpr fun div =>
    different (eq_of_monic_of_dvd_of_natDegree_le mb ma div (by omega))).symm
  have ac := UndecicCapacity.cop_of_lt ia.ne_zero ic (by omega)
  have bc : IsCoprime b c := by
    by_cases sw : b.natDegree<c.natDegree
    · exact UndecicCapacity.cop_of_lt ib.ne_zero ic sw
    · exact (UndecicCapacity.cop_of_lt ic.ne_zero ib (by omega)).symm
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
  rcases pair with ⟨four,eleven⟩|⟨six,nine⟩|⟨eight,seven⟩
  · have cap : ¬PackA 6 (AdjoinRoot c) := by
      intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤6) h; omega
    exact UndecicThreeFieldCapacity.fields (a:=a.natDegree/2) (b:=2) (by omega)
      (by omega) (by decide) (by omega) (by omega) (by omega) cap pack
  · have cap : ¬PackA 5 (AdjoinRoot c) := by
      intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤5) h; omega
    exact SexticNonicCapacity.fields (a:=a.natDegree/2) (by omega)
      (by omega) (by omega) (by omega) (by omega) cap pack

  · have cap : ¬PackA 4 (AdjoinRoot c) := by
      intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤4) h; omega
    exact OcticSepticCapacity.fields (a:=a.natDegree/2) (by omega)
      (by omega) (by omega) (by omega) (by omega) cap pack

end
end CriticalTriples44

namespace TwoSexticOverlap
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem cross (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p : Fin k→Prop) (miss : ∀ i,p i → C (unit i)=0)
    (other : ∀ i,¬p i → P (unit i)≠0 → Q (unit i)=0) :
    ∀ x∈space p,∀ y∈space (fun i => ¬p i),L (P x*P y)=0 := by
  intro x hx y hy
  have zero := from_units p C miss x hx
  let read := (L.comp (Algebra.lmul F A (P x))).comp P
  apply from_units (fun i => ¬p i) read _ y hy
  intro j nj
  change L (P x*P (unit j))=0
  by_cases z : P (unit j)=0
  · rw [z,mul_zero,map_zero]
  have q := other j nj z
  have mixed := CoordinatePartition.mixed p x (unit j) hx (SmallFieldGroup.unit_mem (p:=fun i => ¬p i) nj)
  simpa only [q,zero,mul_zero,zero_mul,map_zero,add_zero,mixed] using law x (unit j)

theorem square_space (Q : V k→ₗ[F] A) (M : A→ₗ[F] V k) (p : Fin k→Prop)
    (i j : Fin k) (pi : p i) (nj : ¬p j) (qi : Q (unit i)≠0) (qj : Q (unit j)≠0)
    (high : 4≤finrank F (range Q)) (low : finrank F (ker M)≤2)
    (cut : ∀ x∈space p,∀ y∈space (fun t => ¬p t),M (Q x*Q y)=0) :
    finrank F ((space fun t => ¬p t).map Q)=2 ∧ ∃ Z : Submodule F A,finrank F Z=2 ∧
    ∀ x∈space p,∀ y∈space p,Q x*Q y∈Z := by
  let U := (space p).map Q
  let V' := (space fun t => ¬p t).map Q
  have u : Q (unit i)∈U := ⟨unit i,SmallFieldGroup.unit_mem pi,rfl⟩
  have v : Q (unit j)∈V' := ⟨unit j,SmallFieldGroup.unit_mem nj,rfl⟩
  obtain ⟨two,Z,dz,mul⟩ := TwoSpaceProducts.squares U V' (ker M)
    (fun e => qi ((Submodule.mem_bot F).mp (e ▸ u))) (fun e => qj ((Submodule.mem_bot F).mp (e ▸ v)))
    (high.trans (SplitSexticGroup.rank_cover p Q)) low (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact cut x hx y hy)
  exact ⟨two,Z,dz,fun x hx y hy => mul _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩⟩

theorem both (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (p : Fin k→Prop) (i j t : Fin k) (pi : p i) (nj : ¬p j) (nt : ¬p t)
    (pa : P (unit i)≠0) (qa : Q (unit i)≠0) (pj : P (unit j)≠0) (qt : Q (unit t)≠0)
    (noK : ∀ s,p s → C (unit s)=0) (highP : 4≤finrank F (range P)) (lowL : finrank F (ker L)≤2)
    (highQ : 4≤finrank F (range Q)) (lowM : finrank F (ker M)≤2) (capK : ¬PackA 4 K) (count : k=10)
    (left : ∀ x∈space p,∀ y∈space (fun s => ¬p s),L (P x*P y)=0)
    (right : ∀ x∈space p,∀ y∈space (fun s => ¬p s),M (Q x*Q y)=0) : False := by
  obtain ⟨dp,X,dx,px⟩ := square_space P L p i j pi nj pa pj highP lowL left
  obtain ⟨dq,Y,dy,qy⟩ := square_space Q M p i t pi nt qa qt highQ lowM right
  let T := space fun s => ¬p s
  let inc := X.subtype.prodMap Y.subtype
  have cost := GroupedAnchor.floor p i pi (P.prod Q) (L.coprod M) (range inc) (by
    intro x hx y
    simpa [from_units p C noK x hx] using law x y) (by
    intro x hx y hy; exact ⟨(⟨_,px x hx y hy⟩,⟨_,qy x hx y hy⟩),rfl⟩) (by
    intro x y h; exact Prod.ext (mul_left_cancel₀ pa (congrArg Prod.fst h)) (mul_left_cancel₀ qa (congrArg Prod.snd h)))
  have up := LinearMap.finrank_range_le inc
  rw [Module.finrank_prod,dx,dy] at up
  change 2*finrank F (space p)≤finrank F (range inc)+1 at cost
  have sum := dims (k:=k) p
  obtain ⟨H,ht,hp,rp⟩ := SharedSeptic.split_rank T P
  obtain ⟨J,jh,jq,rq⟩ := SharedSeptic.split_rank H Q
  have mono := Submodule.finrank_mono (Submodule.map_mono (f:=Q) ht)
  change finrank F H+finrank F (T.map P)=finrank F T at rp
  change finrank F J+finrank F (H.map Q)=finrank F H at rq
  change finrank F (H.map Q)≤finrank F (T.map Q) at mono
  change finrank F (T.map P)=2 at dp
  change finrank F (T.map Q)=2 at dq
  change finrank F (space p)+finrank F T=k at sum
  apply capK
  apply from_subspace J (C.comp J.subtype) D _ (by omega)
  intro x y
  have pz : P x.val=0 := hp (jh x.property)
  have qz : Q x.val=0 := jq x.property
  simpa [pz,qz] using law x.val y.val

end
end TwoSexticOverlap

namespace TwoSexticSupport
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem no_solo (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,M (Q x*Q y)+L (P x*P y)+D (C x*C y)=x*y)
    (cnt : k=10) (db : finrank F B=6) (hp : 4≤finrank F (range P)) (ll : finrank F (ker L)≤2)
    (ac : ¬PackA 4 A) (ck : ¬PackA 4 K) (bk : ¬PackA 7 (B×K))
    (dis : ∀ t,P (unit t)≠0 → Q (unit t)=0) (i : Fin k) (pi : P (unit i)≠0) : C (unit i)≠0 := by
  classical
  intro cz
  let p (t : Fin k) := P (unit t)≠0 ∧ C (unit t)=0
  have hit : p i := ⟨pi,cz⟩
  by_cases more : ∃ j,¬p j ∧ P (unit j)≠0
  · obtain ⟨j,nj,pj⟩ := more
    have sil (t) (h : p t) := dis t h.1
    have noK (t) (h : p t) := h.2
    have cross (u) (hu : u∈space p) (v) (hv : v∈space (fun i => ¬p i)) : L (P u*P v)=0 := by
      simpa [from_units p Q sil u hu,from_units p C noK u hu,CoordinatePartition.mixed p u v hu hv] using law u v
    have bound := SplitSexticGroup.limit (a:=3) Q P C M L D law p i j hit nj pi pj noK
      (Or.inl sil) cross db hp ll ck bk
    omega
  · have add (u v) : L (P u*P v)+(M.coprod D) ((Q.prod C) u*(Q.prod C) v)=u*v := by
      change L (P u*P v)+(M (Q u*Q v)+D (C u*C v))=_
      rw [←add_assoc,add_comm (L _) (M _),law]
    have bound := SeparateSupports.disjoint_bound (a:=3) (b:=6) P (Q.prod C) L (M.coprod D) add ac bk (by
      intro j pj
      have hj : p j := by by_contra nj; exact more ⟨j,nj,pj⟩
      exact Prod.ext (dis j pj) hj.2)
    omega

theorem split (P : V k→ₗ[F] A) (Q : V k→ₗ[F] B) (C : V k→ₗ[F] K) (L : A→ₗ[F] V k)
    (M : B→ₗ[F] V k) (D : K→ₗ[F] V k) (law : ∀ x y,L (P x*P y)+M (Q x*Q y)+D (C x*C y)=x*y)
    (anchor : ∀ i,P (unit i)≠0 → Q (unit i)≠0 → C (unit i)≠0 → finrank F (range C)≤3)
    (cnt : k=10) (da : finrank F A=6) (db : finrank F B=6) (dk : finrank F K=7)
    (ac : ¬PackA 4 A) (bc : ¬PackA 4 B) (ck : ¬PackA 4 K)
    (ab : ¬PackA 7 (A×B)) (ak : ¬PackA 7 (A×K)) (bk : ¬PackA 7 (B×K)) : False := by
  classical
  have rev (x y) : M (Q x*Q y)+L (P x*P y)+D (C x*C y)=x*y := by rw [add_comm (M _) (L _),law]
  have al (x y) : L (P x*P y)+(M.coprod D) ((Q.prod C) x*(Q.prod C) y)=x*y := (add_assoc ..).symm.trans (law x y)
  have bl (x y) : M (Q x*Q y)+(L.coprod D) ((P.prod C) x*(P.prod C) y)=x*y := (add_assoc ..).symm.trans (rev x y)
  have cl (x y) : D (C x*C y)+(L.coprod M) ((P.prod Q) x*(P.prod Q) y)=x*y := (add_comm ..).trans (law x y)
  obtain ⟨ha,la⟩ := FactorRankBounds.bounds (n:=6) P (Q.prod C) L (M.coprod D) al bk
  obtain ⟨hb,lb⟩ := FactorRankBounds.bounds (n:=6) Q (P.prod C) M (L.coprod D) bl ak
  obtain ⟨hc,lc⟩ := FactorRankBounds.bounds (n:=6) C (P.prod Q) D (L.coprod M) cl ab
  have ra := L.finrank_range_add_finrank_ker; have rb := M.finrank_range_add_finrank_ker
  have rc := D.finrank_range_add_finrank_ker
  let p (i : Fin k) := P (unit i)≠0 ∧ Q (unit i)≠0
  have noK (i) (h : p i) : C (unit i)=0 := by
    by_contra n; have bad := anchor i h.1 h.2 n; omega
  by_cases overlap : ∃ i,p i
  · obtain ⟨i,pi⟩ := overlap
    have x := TwoSexticOverlap.cross P Q C L M D law p noK (by intro t n pt; by_contra qt; exact n ⟨pt,qt⟩)
    have y := TwoSexticOverlap.cross Q P C M L D rev p noK (by intro t n qt; by_contra pt; exact n ⟨pt,qt⟩)
    by_cases outA : ∃ j,¬p j ∧ P (unit j)≠0
    · obtain ⟨j,nj,pj⟩ := outA
      by_cases outB : ∃ t,¬p t ∧ Q (unit t)≠0
      · obtain ⟨t,nt,qt⟩ := outB
        exact TwoSexticOverlap.both P Q C L M D law p i j t pi nj nt pi.1 pi.2 pj qt noK
          (by omega) (by omega) (by omega) (by omega) ck cnt x y
      have silent (s) (ns : ¬p s) : Q (unit s)=0 := by by_contra n; exact outB ⟨s,ns,n⟩
      have bound := SplitSexticGroup.limit (a:=3) Q P C M L D rev p i j pi nj pi.1 pj noK
        (Or.inr ⟨pi.2,silent⟩) x db (by omega) (by omega) ck bk
      omega
    have silentA (s) (ns : ¬p s) : P (unit s)=0 := by by_contra n; exact outA ⟨s,ns,n⟩
    by_cases outB : ∃ j,¬p j ∧ Q (unit j)≠0
    · obtain ⟨j,nj,qj⟩ := outB
      have bound := SplitSexticGroup.limit (a:=3) P Q C L M D law p i j pi nj pi.2 qj noK
        (Or.inr ⟨pi.1,silentA⟩) y da (by omega) (by omega) ck ak
      omega
    have bound := SeparateSupports.disjoint_bound (a:=3) (b:=6) C (P.prod Q) D (L.coprod M) cl ck ab (by
      intro j nz
      have miss : ¬p j := fun h => nz (noK j h)
      exact Prod.ext (silentA j miss) (Classical.byContradiction fun qj => outB ⟨j,miss,qj⟩))
    omega
  have dis (t) (pt : P (unit t)≠0) : Q (unit t)=0 := by by_contra qt; exact overlap ⟨t,pt,qt⟩
  have other (t) (qt : Q (unit t)≠0) : P (unit t)=0 := by by_contra pt; exact qt (dis t pt)
  exact GroupedEvenSeptic.exclude (a:=3) (b:=3) P Q C L M D law (by omega) da db dk ac bc ck
    (by omega) (by omega) (by omega) (by omega) (by omega) dis
    (no_solo P Q C L M D rev cnt db (by omega) (by omega) ac ck bk dis)
    (no_solo Q P C M L D law cnt da (by omega) (by omega) bc ck ak other)

end
end TwoSexticSupport

namespace DoubleSexticCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {A B K : Type} [Field A] [Field B] [Field K]
  [Algebra F A] [Algebra F B] [Algebra F K] [FiniteDimensional F A] [FiniteDimensional F B] [FiniteDimensional F K]

theorem fields (size : k=10)
    (da : finrank F A=6) (db : finrank F B=6) (dk : finrank F K=7) (capK : ¬PackA 4 K) :
    ¬PackA k ((A×B)×K) := by
  classical
  have capA : ¬PackA 4 A := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have capB : ¬PackA 4 B := by intro h; have low := FieldLocalCapacity.elementary h; omega
  have ab : ¬PackA 7 (A×B) := by
    apply ShortLocalAlgebra.product (a:=3) (b:=3) (⊥ : Submodule F A)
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
  apply TwoSexticSupport.split P Q C L M D rules _ size da db dk capA capB capK ab
    (ThreeFieldCapacity.even_seven (a:=3) da dk capA capK) (ThreeFieldCapacity.even_seven (a:=3) db dk capB capK)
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
end DoubleSexticCapacity

namespace DoubleSexticResidue
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37

theorem exclude {a b c : P} (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c)
    (different : a≠b) (sixA : a.natDegree=6) (sixB : b.natDegree=6) (seven : c.natDegree=7)
    (p : NonicResidual.Residue 10 (a*b*c)) : False := by
  have ma := monic₂ ia.ne_zero; have mb := monic₂ ib.ne_zero; have mc := monic₂ ic.ne_zero
  have ab : IsCoprime a b := (ib.coprime_iff_not_dvd.mpr fun div =>
    different (eq_of_monic_of_dvd_of_natDegree_le mb ma div (by omega))).symm
  have ac := UndecicCapacity.cop_of_lt ia.ne_zero ic (by omega)
  have bc : IsCoprime b c := by
    by_cases sw : b.natDegree<c.natDegree
    · exact UndecicCapacity.cop_of_lt ib.ne_zero ic sw
    · exact (UndecicCapacity.cop_of_lt ic.ne_zero ib (by omega)).symm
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
  have cap : ¬PackA 4 (AdjoinRoot c) := by
    intro h; have lo := FieldLocalCapacity.residue_field c mc (by decide : 4≤4) h; omega
  exact DoubleSexticCapacity.fields rfl (by omega) (by omega) (by omega) cap pack

end
end DoubleSexticResidue

namespace FinalFourProfiles
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors LargeFactorShapes ThirteenCapacity

def Four (g : P) (small : ℕ) := ∃ a b c s : P, g=a*b*c*s ∧
  a.natDegree=small ∧ b.natDegree=4 ∧ c.natDegree=4 ∧ s.natDegree=7 ∧
  Irreducible a ∧ Irreducible b ∧ Irreducible c ∧ Irreducible s

theorem seventeen {z : Divisor} (cl : Clear z) (weight : wt z=17) (has : Q.p∣z.p)
    (pack : NonicResidual.Residue 9 z.p) : Four z.p 2 := by
  obtain ⟨deg,no⟩ := clean cl
  have dq := quadratic_degree
  have iq := irr Q.nz (Or.inl dq) (fun t h => no t (h.trans has))
  obtain ⟨r,zr⟩ := has
  have zz := z.nz; rw [zr] at zz
  have rz := right_ne_zero_of_mul zz
  have dr := congrArg natDegree zr
  rw [natDegree_mul Q.nz rz] at dr
  have rf : r∣z.p := ⟨Q.p,zr.trans (mul_comm ..)⟩
  have free : ¬Q.p∣r := by
    rintro ⟨q,h⟩
    exact SquarefreeFrontier.no_square cl (Or.inl weight) (by omega) pack Q.p (by omega) ⟨q,by rw [zr,h]; ring⟩
  have tiny := small_factors rz (fun t h => no t (h.trans rf)) free
  obtain ⟨s,sr,is,odd⟩ := OddResidualFactor.odd_prime 15 r (by omega) (by decide)
  have ns := tiny s sr
  obtain ⟨b,rs⟩ := sr
  have r0 := rz; rw [rs] at r0
  have bz := right_ne_zero_of_mul r0
  have pair := congrArg natDegree rs
  rw [natDegree_mul is.ne_zero bz] at pair
  have bf : b∣r := ⟨s,rs.trans (mul_comm ..)⟩
  have nb := tiny b bf
  have trans (p : P) (eq : z.p=p) : NonicResidual.Residue 9 p := eq ▸ pack
  by_cases zero : b.natDegree=0
  · have one := eq_one_of_monic_natDegree_zero (monic₂ bz) zero
    exact (PrimaryFactorBounds.two_fields iq is (by omega) (UndecicCapacity.cop_of_lt Q.nz is (by omega))
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega)
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega) (trans _ (by rw [zr,rs,one,mul_one]))).elim
  by_cases ib : Irreducible b
  · exact (CriticalTriples44.exclude iq ib is (fun h => by rw [h] at dq; omega) (Or.inl dq)
      (by omega) (by omega) (trans _ (by rw [zr,rs]; ring))).elim
  obtain ⟨u,v,uv,uf,vf,uz,vz,pos,le,sum⟩ := ordered bz (by omega) ib
  have bu := tiny u (uf.trans bf); have bv := tiny v (vf.trans bf)
  have iu := prime uz (fun t h => tiny t (h.trans (uf.trans bf))) (Or.inl (by omega))
  have iv := prime vz (fun t h => tiny t (h.trans (vf.trans bf))) (Or.inl (by omega))
  exact ⟨Q.p,u,v,s,by rw [zr,rs,uv]; ring,dq,by omega,by omega,by omega,iq,iu,iv,is⟩

theorem nineteen {z : Divisor} (cl : Clear z) (weight : wt z=19) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 10 z.p) : Four z.p 4 := by
  obtain ⟨deg,no⟩ := clean cl
  have tiny := small_factors z.nz no free
  obtain ⟨a,b,s,eq,pa,order,is,odd,low⟩ := ThreeFactorsAt44.split cl (Or.inr weight) (by omega) pack
  have nz := z.nz; rw [eq] at nz
  have ab := left_ne_zero_of_mul nz
  have az := left_ne_zero_of_mul ab; have bz := right_ne_zero_of_mul ab
  have sum := congrArg natDegree eq
  rw [natDegree_mul ab is.ne_zero,natDegree_mul az bz] at sum
  have af : a∣z.p := ⟨b*s,by rw [eq,mul_assoc]⟩
  have bf : b∣z.p := ⟨a*s,by rw [eq]; ring⟩
  have na := tiny a af; have nb := tiny b bf
  have ia := prime az (fun t h => tiny t (h.trans af)) (by omega)
  have distinct : a≠b := by
    rintro rfl
    exact SquarefreeFrontier.no_square cl (Or.inr weight) (by omega) pack a pa ⟨s,by rw [eq,pow_two]⟩
  have recover := eq ▸ pack
  by_cases ib : Irreducible b
  · by_cases four : a.natDegree=4
    · exact (CriticalTriples44.exclude ia ib is distinct (Or.inr four) (by omega) (by omega) recover).elim
    · exact (DoubleSexticResidue.exclude ia ib is distinct (by omega) (by omega) (by omega) recover).elim
  obtain ⟨u,v,uv,uf,vf,uz,vz,pos,le,ds⟩ := ordered bz (by omega) ib
  have nu := tiny u (uf.trans bf); have nv := tiny v (vf.trans bf)
  have iu := prime uz (fun t h => tiny t (h.trans (uf.trans bf))) (Or.inl (by omega))
  have iv := prime vz (fun t h => tiny t (h.trans (vf.trans bf))) (Or.inl (by omega))
  exact ⟨a,u,v,s,by rw [eq,uv]; ring,by omega,by omega,by omega,by omega,ia,iu,iv,is⟩

end
end FinalFourProfiles

#print axioms FinalFourProfiles.seventeen
#print axioms FinalFourProfiles.nineteen

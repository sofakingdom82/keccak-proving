/-
Exact packing widths at 38 and 39 binary channels.
sofakingdom82 and Codex, December 2026.

The minimum widths are 63 at 38 channels and 65 at 39. For k ≥ 39, every
unrestricted binary polynomial packing satisfies 7k ≤ 4d+16. In particular
(40,66) is the next equality case. The optimum at 64 remains between 108
and 115 inclusive. See PackingWidth37.lean for the upper construction.

The exclusion uses disjoint maximal reader supports. At width 2k−14
each positive reader fits in a divisor of weight 2h−1 and codimension h.
Independent coordinates assigned to a divisor avoiding the eleven small
odd places satisfy a stricter capacity bound. At degree seven this uses
the previous field obstruction from PR 93; at degree nine it also uses
the quadratic–septic product obstruction in PackingWidth33.lean.
Checked subsets of the remaining divisors shorten to impossible widths.

https://github.com/MuncleUscles/keccak-proving/pull/93
https://github.com/MuncleUscles/keccak-proving/pull/129
https://github.com/MuncleUscles/keccak-proving/pull/140
-/
import PackingWidth37

namespace Tight55
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts IndependentFrontier
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}


theorem previous {k d : ℕ} (limit : k≤33) (p : Pack k d) : 2*k≤d+12 := by
  by_cases small : k≤30
  · have h := slim_rate _ _ p; omega
  have opts : k=31 ∨ k=32 ∨ k=33 := by omega
  rcases opts with rfl|rfl|rfl
  · have h := (exact31 d).1 p; omega
  · have h := (exact32 d).1 p; omega
  · have h := (Width53.exact33 d).1 p; omega

end
end Tight55

namespace BoundaryBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k : ℕ}
variable (c : Code U m n)

structure Hyp (k n : ℕ) : Prop where
  line : 2*k=n+15
  minimal : ∀ d,Pack k d → n+1≤d
  earlier : ∀ j d,j<k → Pack j d → 2*j≤d+13

def Tight (a : Divisor) := 0<wt a ∧ wt a≤n ∧ 2*fee c a=wt a+1
def Maximal (a : Divisor) := Tight c a ∧ ∀ b,Tight c b → factor a b → a=b
abbrev Block := {a : Divisor // Maximal c a}

theorem cut (hyp : Hyp k n) (dim : finrank F U=k) (a : Divisor) (pos : 0<wt a) (low : wt a≤n) :
    wt a+1≤2*fee c a := by
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank F (space c a)=finrank F U at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank F (space c a)) (n-wt a+1) at child
  have drop : finrank F (space c a)<k := by
    by_contra! high
    have eq : finrank F (space c a)=k := by omega
    rw [eq] at child
    have b := hyp.minimal _ child
    omega
  have bound := hyp.earlier _ _ drop child
  have line := hyp.line
  omega

theorem small (hyp : Hyp k n) (dim : finrank F U=k) {a : Divisor} (h : Tight c a) :
    34+fee c a≤k ∧ wt a+69≤2*k := by
  obtain ⟨_,low,eq⟩ := h
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank F (space c a)=finrank F U at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank F (space c a)) (n-wt a+1) at child
  have line := hyp.line
  by_contra! fail
  have back := Tight55.previous (by omega : finrank F (space c a)≤33) child
  omega

theorem extend (hyp : Hyp k n) (dim : finrank F U=k) {a : Divisor} (h : Tight c a) :
    ∃ b,Maximal c b ∧ factor a b := by
  classical
  let good (j : ℕ) := ∃ b,Tight c b ∧ factor a b ∧ wt b+j=n
  have ex : ∃ j,good j := ⟨n-wt a,a,h,factor_self _,by have := h.2.1; omega⟩
  obtain ⟨b,t,ab,wb⟩ := Nat.find_spec ex
  refine ⟨b,⟨t,?_⟩,ab⟩
  intro d td bd
  have cand : good (n-wt d) := ⟨d,td,factor_trans ab bd,by have := td.2.1; omega⟩
  have pick := Nat.find_min' ex cand
  exact factor_eq bd (by have := td.2.1; have := factor_wt bd; omega)

theorem separate (hyp : Hyp k n) (dim : finrank F U=k) (range : k≤61) {a b : Divisor}
    (ha : Maximal c a) (hb : Maximal c b) (ne : a≠b) : Apart a b := by
  apply apart_of_zero
  by_contra! pos
  have wa := (small c hyp dim ha.1).2
  have wb := (small c hyp dim hb.1).2
  have line := hyp.line
  have size := weight_sum a b
  have lm := factor_wt (meet_left a b)
  have rm := factor_wt (meet_right a b)
  have p := ha.1.1
  have gt := cut c hyp dim (meet a b) (by omega) (by omega)
  have jt := cut c hyp dim (join a b) (by omega) (by omega)
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have cheaper := codim_anti incl
  have sum := codim_sum (space c a) (space c b)
  rw [←space_join c (by omega : wt a≤n) (by omega : wt b≤n) (by omega)] at sum
  change fee c (meet a b)≤_ at cheaper
  change _+fee c (join a b)=fee c a+fee c b at sum
  have ea := ha.1.2.2; have eb := hb.1.2.2
  have tight : Tight c (join a b) := ⟨by omega,by omega,by omega⟩
  have left : factor a (join a b) := ⟨dvd_lcm_left _ _,le_max_left _ _⟩
  have right : factor b (join a b) := ⟨dvd_lcm_right _ _,le_max_right _ _⟩
  exact ne ((ha.2 _ tight left).trans (hb.2 _ tight right).symm)

theorem reader (hyp : Hyp k n) (dim : finrank F U=k) (i : Fin m) :
    ∃ (r : ℕ) (g : P) (s : Support c i g r),
    r=0 ∨ ∃ b, Maximal c b ∧ factor (lift g r s.nonzero) b := by
  let r := width (c.read i) n n
  have rank := rank_cap c i
  change r+2*finrank F U≤2*(n+1)+1 at rank
  have line := hyp.line
  have low : r≤n := by omega
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl low
  let a := lift g r s.nonzero
  have w : wt a=r := wt_lift _ s.degree
  refine ⟨r,g,s,?_⟩
  by_cases z : r=0
  · exact Or.inl z
  have hi : 2*fee c a≤r+1 := by change 2*cost c g (wt a)≤r+1; rw [w]; exact s.price
  have p := cut c hyp dim a (by omega) (by omega)
  exact Or.inr (extend c hyp dim (⟨by omega,by omega,by omega⟩ : Tight c a))

end
end BoundaryBlocks

namespace BoundaryCuts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k : ℕ}
variable (c : Code U m n)


theorem product (hyp : Hyp k n) (dim : finrank F U=k) (range : k≤61) (I : Finset (BoundaryBlocks.Block c)) :
    ∃ p : Divisor, wt p=∑ b∈I,wt b.val ∧
      (∀ b : BoundaryBlocks.Block c,b∉I → Apart b.val p) ∧
      ∀ v,(∀ b∈I,factor b.val v) → factor p v := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨trivialD,by simp [wunit],fun _ _ => ⟨isCoprime_one_right,Or.inr rfl⟩,fun v _ => unit_divides v⟩
  | @insert b I fresh ih =>
    obtain ⟨p,weight,dis,div⟩ := ih
    refine ⟨mulD b.val p,?_,?_,?_⟩
    · rw [wt_mul,weight,Finset.sum_insert fresh]
    · intro a outside
      have ne : a.val≠b.val := fun h => outside (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
      exact apart_product (separate c hyp dim range a.property b.property ne)
        (dis a (fun h => outside (Finset.mem_insert_of_mem h)))
    · intro v hit
      exact NineQuintics.combine (dis b fresh) (hit _ (Finset.mem_insert_self _ _))
        (div v (fun j hj => hit _ (Finset.mem_insert_of_mem hj)))

theorem test (hyp : Hyp k n) (dim : finrank F U=k) (range : k≤61) (I : Finset (BoundaryBlocks.Block c)) :
    let w := ∑ b∈I,wt b.val
    let h := ∑ b∈I,fee c b.val
    (w≤n → (k≤n+1-w+h ∧ 5*k≤3*(n+1-w)+8+5*h)) ∧ (n<w → k≤h) := by
  classical
  dsimp only
  obtain ⟨p,weight,_,div⟩ := product c hyp dim range I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) n nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  constructor
  · intro low
    have wp : wt p≤n := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤n-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (n-wt p+1) at child
    have a := input_width child
    have b := slim_rate _ _ child
    omega
  · intro high
    have van : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      apply c.enc_inj
      rw [map_zero]
      apply Subtype.ext
      by_contra nz
      have lim := factor_wt (force x hx nz)
      rw [wt_lift _ (c.enc x).property] at lim
      omega
    rw [van,finrank_bot] at ds
    rw [van] at cs
    omega

def classSet (I : Finset (BoundaryBlocks.Block c)) (w : ℕ) := I.filter (fun b => wt b.val=w)

theorem sample (I : Finset (BoundaryBlocks.Block c)) (w h u : ℕ) (wh : 2*h=w+1)
    (avail : u≤(classSet c I w).card) :
    ∃ J : Finset (BoundaryBlocks.Block c), (∀ b∈J,wt b.val=w) ∧ (∑ b∈J,wt b.val)=w*u ∧
      (∑ b∈J,fee c b.val)=h*u := by
  classical
  obtain ⟨J,sub,card⟩ := Finset.exists_subset_card_eq avail
  have hit (b) (hb : b∈J) : wt b.val=w := (Finset.mem_filter.mp (sub hb)).2
  have price (b) (hb : b∈J) : fee c b.val=h := by
    have eq := b.property.1.2.2
    have weight := hit b hb
    omega
  exact ⟨J,hit,by simp [Finset.sum_congr rfl hit,card,Nat.mul_comm],
    by simp [Finset.sum_congr rfl price,card,Nat.mul_comm]⟩


theorem pick_four (hyp : Hyp k n) (dim : finrank F U=k) (range : k≤61) (I : Finset (BoundaryBlocks.Block c))
    (b q s t : ℕ) (bc : b≤(classSet c I 3).card) (qc : q≤(classSet c I 5).card)
    (sc : s≤(classSet c I 7).card) (tc : t≤(classSet c I 9).card) :
    let w := 3*b+5*q+7*s+9*t
    let h := 2*b+3*q+4*s+5*t
    (w≤n → k≤n+1-w+h ∧ 5*k≤3*(n+1-w)+8+5*h) ∧ (n<w → k≤h) := by
  classical
  obtain ⟨B,wb,Wb,Pb⟩ := sample c I 3 2 b (by decide) bc
  obtain ⟨Q,wq,Wq,Pq⟩ := sample c I 5 3 q (by decide) qc
  obtain ⟨S,ws,Ws,Ps⟩ := sample c I 7 4 s (by decide) sc
  obtain ⟨T,wt,Wt,Pt⟩ := sample c I 9 5 t (by decide) tc
  have dis {A B : Finset (BoundaryBlocks.Block c)} {x y : ℕ} (a : ∀ z∈A, _root_.B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking.wt z.val=x) (b : ∀ z∈B, _root_.B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking.wt z.val=y)
      (ne : x≠y) : Disjoint A B := Finset.disjoint_left.mpr (fun z az bz => ne ((a z az).symm.trans (b z bz)))
  have bq := dis wb wq (by decide)
  have bs := dis wb ws (by decide)
  have qs := dis wq ws (by decide)
  have bt := dis wb wt (by decide)
  have qt := dis wq wt (by decide)
  have st := dis ws wt (by decide)
  have ps := Finset.disjoint_union_left.mpr ⟨bs,qs⟩
  have pt := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨bt,qt⟩,st⟩
  have checked := test c hyp dim range (((B∪Q)∪S)∪T)
  simpa only [Finset.sum_union pt,Finset.sum_union ps,Finset.sum_union bq,Wb,Wq,Ws,Wt,Pb,Pq,Ps,Pt] using checked

end
end BoundaryCuts

namespace BoundaryReaders
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks LinearMap Finset
open NonicFactors (Clear)
abbrev Full (k n : ℕ) := Code (V k) k n
variable {k n : ℕ}

theorem standard (h : Pack k (n+1)) : ∃ c : Full k n, c.bits=LinearMap.id := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp⟩ := h
  let en := linearize e he
  let enc := en.codRestrict (D n) (fun u => mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr (short u)))
  have inj : Function.Injective enc := by
    intro u v eq
    funext j
    have ee : e u=e v := congrArg Subtype.val eq
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) j) ee
  exact ⟨⟨enc,inj,LinearMap.id,Function.injective_id,fun j => (LinearMap.proj j).comp (linearize p hp),
    fun j u v => prod u v j⟩,rfl⟩

def Uses (c : Full k n) (i : Fin k) (b : BoundaryBlocks.Block c) := ∃ (r : ℕ) (g : P) (s : Support c i g r),
    factor (lift g r s.nonzero) b.val

theorem locate (c : Full k n) (hyp : Hyp k n) (pos : 0<k) (id : c.bits=LinearMap.id) (i : Fin k) : ∃ b, Uses c i b := by
  have dim : finrank F (V k)=k := finrank_fin_fun ..
  obtain ⟨r,g,s,zero|⟨b,live,f⟩⟩ := reader c hyp dim i
  · have w : wt (lift g r s.nonzero)=0 := (wt_lift _ s.degree).trans zero
    have u := factor_eq (unit_divides (lift g r s.nonzero)) (wunit.trans w.symm)
    have nx : (c.enc (1 : V k):P)≠0 := by
      intro h
      have z : (1:V k)=0 := c.enc_inj (by rw [map_zero]; exact Subtype.ext h)
      exact zero_ne_one ((congrFun z i).symm : (0:F)=1)
    let v := lift (c.enc (1:V k):P) n nx
    have f : factor (lift g r s.nonzero) (mulD v v) := u ▸ unit_divides _
    have contradiction := kills_square c s nx f
    rw [id] at contradiction
    exact (one_ne_zero (show (1:F)=0 from contradiction)).elim
  · exact ⟨⟨b,live⟩,r,g,s,f⟩

theorem vanishes (c : Full k n) (id : c.bits=LinearMap.id) {i b} (use : Uses c i b)
    {x : V k} (hx : x∈space c b.val) : x i=0 := by
  obtain ⟨r,g,s,f⟩ := use
  by_cases nx : (c.enc x:P)=0
  · have z : x=0 := c.enc_inj (by rw [map_zero]; exact Subtype.ext nx)
    simp [z]
  let v := lift (c.enc x:P) n nx
  have inside := factor_trans f (factor_trans (member_factor c b.property.1.2.1 nx hx) (left_mul v v))
  simpa only [id,LinearMap.id_apply] using kills_square c s nx inside

theorem price (c : Full k n) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c) (I : Finset (Fin k))
    (use : ∀ i∈I,Uses c i b) : I.card≤fee c b.val := by
  classical
  let L : V k →ₗ[F] (↥I→F) := LinearMap.pi fun j => LinearMap.proj j.val
  have onto : Function.Surjective L := by
    intro y
    refine ⟨fun i => if hi : i∈I then y ⟨i,hi⟩ else 0,?_⟩
    funext j
    change (if hi : j.val∈I then y ⟨j.val,hi⟩ else 0)=y j
    simp [j.property]
  have inclusion : space c b.val≤ker L := by
    intro x hx
    apply mem_ker.mpr
    funext j
    exact vanishes c id (use j.val j.property) hx
  have lower := codim_anti inclusion
  change finrank F ((V k) ⧸ ker L)≤fee c b.val at lower
  rw [L.quotKerEquivOfSurjective onto |>.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at lower
  exact lower

theorem kills {c : Full k n} {i} {b : BoundaryBlocks.Block c} (use : Uses c i b) :
    ∀ q∈D (2*n-wt b.val),c.read i (b.val.p*q)=0 := by
  obtain ⟨r,g,s,⟨a,ha⟩,hei⟩ := use
  change b.val.p=g*a at ha
  have nz : a≠0 := fun z => b.val.nz (by rw [ha,z,mul_zero])
  have sum := congrArg natDegree ha
  rw [natDegree_mul s.nonzero nz] at sum
  have hg := memD.mp s.degree
  change r-g.natDegree≤b.val.e at hei
  intro q hq
  rw [ha,mul_assoc]
  apply s.kills
  apply memD.mpr
  have dq := memD.mp hq
  have wd := b.property.1.2.1
  have deg := natDegree_mul_le (p:=a) (q:=q)
  unfold wt at wd dq
  omega

def embed {j : ℕ} (f : Fin j ↪ Fin k) : V j →ₗ[F] V k :=
  LinearMap.pi fun i => if h : ∃ j,f j=i then LinearMap.proj (Classical.choose h) else 0

theorem embed_hit {m : ℕ} (f : Fin m ↪ Fin k) (x : V m) (j) : embed f x (f j)=x j := by
  classical
  have h : ∃ t,f t=f j := ⟨j,rfl⟩
  simp [embed]

theorem residue (c : Full k n) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c) (clear : Clear b.val)
    (I : Finset (Fin k)) (use : ∀ i∈I,Uses c i b) (r : ℕ) (many : r≤I.card) : NonicResidual.Residue r b.val.p := by
  classical
  have enough : r≤Fintype.card ↥I := by rwa [Fintype.card_coe]
  let index : Fin r ↪ ↥I := (Fin.castLEEmb enough).trans (Fintype.equivFin ↥I).symm.toEmbedding
  let f : Fin r ↪ Fin k := index.trans (Function.Embedding.subtype _)
  let E : V r →ₗ[F] P := ((D n).subtype.comp c.enc).comp (embed f)
  let Dm : P →ₗ[F] V r := LinearMap.pi fun j => c.read (f j)
  refine ⟨E,Dm,?_⟩
  intro x y
  funext j
  let v := E x*E y
  have mon := monic₂ b.val.nz
  have degree := (NonicFactors.clean clear).1
  have dx : (E x).natDegree≤n := memD.mp (c.enc (embed f x)).property
  have dy : (E y).natDegree≤n := memD.mp (c.enc (embed f y)).property
  have low : v /ₘ b.val.p∈D (2*n-wt b.val) := by
    apply memD.mpr
    rw [natDegree_divByMonic v mon,degree]
    have le := natDegree_mul_le (p:=E x) (q:=E y)
    change (E x*E y).natDegree-wt b.val≤2*n-wt b.val
    omega
  have zero := kills (use (f j) (index j).property) _ low
  have h := (c.read (f j)).map_add (v %ₘ b.val.p) (b.val.p*(v /ₘ b.val.p))
  rw [modByMonic_add_div,zero,add_zero] at h
  have exactp := c.exact_prod (f j) (embed f x) (embed f y)
  rw [id] at exactp
  change c.read (f j) (v %ₘ b.val.p)=x j*y j
  exact h.symm.trans (by simpa only [v,E,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.id_apply,embed_hit] using exactp)

end
end BoundaryReaders

namespace BoundarySlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
open BoundaryCuts (classSet)
variable {k n : ℕ} {c : Full k n}

theorem slots (hyp : Hyp k n) (range : k≤61) {ι : Type} [Fintype ι] (I : Finset (BoundaryBlocks.Block c)) (p : ι→Divisor)
    (pos : ∀ i,0<wt (p i)) (cover : ∀ b∈I,∃ i,factor (p i) b.val) : I.card≤Fintype.card ι := by
  classical
  let pick (b : I) := Classical.choose (cover b.val b.property)
  have hit (b : I) : factor (p (pick b)) b.val.val := Classical.choose_spec (cover b.val b.property)
  have inj : Function.Injective pick := by
    intro x y eq
    by_contra ne
    have diff : x.val.val≠y.val.val := fun e => ne (Subtype.ext (Subtype.ext e))
    have sep := separate c hyp (by rw [finrank_fin_fun]) range x.val.property y.val.property diff
    have hy := hit y
    rw [←eq] at hy
    exact (Nat.ne_of_gt (pos (pick x))) (both_zero sep (hit x) hy)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj

theorem lowSlot (a : Divisor) (odd : wt a=1 ∨ wt a=3 ∨ wt a=5) : ∃ s,factor (place s) a := by
  rcases odd with w|w|w
  · obtain ⟨j,rfl⟩ := is_rational a w
    exact ⟨.inl j,factor_self _⟩
  · rcases rational_or_cubic a w with ⟨j,h⟩|⟨j,rfl⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl j),factor_self _⟩
  · rcases high_cover a w with ⟨j,h⟩|⟨j,_,h⟩|⟨j,rfl⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl j),h⟩
    · exact ⟨.inr (.inr j),factor_self _⟩

theorem limits (hyp : Hyp k n) (range : k≤61) (I : Finset (BoundaryBlocks.Block c)) :
    (classSet c I 3).card≤5 ∧ (classSet c I 5).card≤10 ∧
    (classSet c I 3).card+(classSet c I 5).card≤11 := by
  classical
  let A := classSet c I 3
  let B := classSet c I 5
  have a {b} (h : b∈A) : wt b.val=3 := (Finset.mem_filter.mp h).2
  have b {j} (h : j∈B) : wt j.val=5 := (Finset.mem_filter.mp h).2
  let low : Fin 3 ⊕ Fin 2 → Divisor := Sum.elim R Cb
  let high : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have la := slots hyp range A low (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · change 0<wt (Cb j); simp) (by
    intro x hx
    rcases rational_or_cubic x.val (a hx) with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr j,h ▸ factor_self _⟩)
  have lb := slots hyp range B high (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · rcases j with j|j
      · change 0<wt Q; simp
      · change 0<wt (H j); simp) (by
    intro x hx
    rcases high_cover x.val (b hx) with ⟨j,h⟩|⟨_,q,_⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl ()),q⟩
    · exact ⟨.inr (.inr j),h ▸ factor_self _⟩)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x l r => by have := a l; have := b r; omega)
  have lc := slots hyp range (A∪B) place place_positive (by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact lowSlot x.val (Or.inr (Or.inl (a h)))
    · exact lowSlot x.val (Or.inr (Or.inr (b h))))
  rw [Finset.card_union_of_disjoint dis] at lc
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using And.intro la (And.intro lb lc)

def mark (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0


theorem per_block (hyp : Hyp k n) (upper : k≤39) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inl h); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inl h)); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inr h)); exact (clear s f).elim
    · have cap : J.card≤3 := by
        by_contra! high
        exact Width53.no_seven h clear (BoundaryReaders.residue c id b clear J use 4 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤4 := by
        by_contra! high
        exact Width53.no_nine h clear (BoundaryReaders.residue c id b clear J use 5 (by omega))
      simpa [mark,clear,h] using cap
  · rcases shape with h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem mark_sum {α : Type} (I : Finset α) (p : α→Prop) [DecidablePred p] :
    (∑ b∈I,mark (p b))=(I.filter p).card := by
  calc
    (∑ b∈I,mark (p b)) = ∑ b∈I,if p b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : p b <;> simp [mark,h]
    _ = _ := by simp only [Finset.sum_boole,Nat.cast_id]

theorem account (hyp : Hyp k n) (upper : k≤39) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)) := by
    apply Finset.sum_le_sum
    intro b hb
    exact per_block hyp upper id b (bits b) (fun i hi => (Finset.mem_filter.mp hi).2 ▸ use i)
  let healthy := I.filter fun b => ¬Clear b.val
  have used := slots hyp (by omega) healthy place place_positive (by
    intro b hb
    have h : ¬ Clear b.val := (Finset.mem_filter.mp hb).2
    unfold Clear at h
    push_neg at h
    exact h)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at bound
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  exact ⟨I,by omega⟩

end
end BoundarySlots

namespace Width62Generic
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction PackingShorten Module Packing37
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open BoundaryBlocks BoundaryCuts

theorem previous {k d : ℕ} (limit : k≤37) (p : Pack k d) : 2*k≤d+13 := by
  by_cases small : k≤33
  · have h := Tight55.previous small p; omega
  · have h := StrictSeven.bound d k (by omega) p; omega

theorem boundary : Hyp 38 61 where
  line := by decide
  earlier k d low p := previous (by omega) p
  minimal d p := by have h := StrictSeven.bound d 38 (by decide) p; omega

theorem count {c : BoundaryReaders.Full 38 61} (I : Finset (BoundaryBlocks.Block c))
    (cubes : (classSet c I 3).card≤5) (quints : (classSet c I 5).card≤10)
    (slots : (classSet c I 3).card+(classSet c I 5).card≤11) :
    (classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card≤26 := by
  let B := (classSet c I 3).card
  let Q := (classSet c I 5).card
  let S := (classSet c I 7).card
  have forbid (b q s : ℕ) (hb : b≤B) (hq : q≤Q) (hs : s≤S) :=
    pick_four c boundary (by rw [finrank_fin_fun]) (by decide) I b q s 0 hb hq hs (Nat.zero_le _)
  have n1 : B<0 ∨ Q<0 ∨ S<5 := by
    by_contra! enough
    have z := forbid 0 0 5 enough.1 enough.2.1 enough.2.2
    norm_num at z
  have n2 : B<0 ∨ Q<7 ∨ S<4 := by
    by_contra! enough
    have z := forbid 0 7 4 enough.1 enough.2.1 enough.2.2
    norm_num at z
  have n3 : B<0 ∨ Q<8 ∨ S<3 := by
    by_contra! enough
    have z := forbid 0 8 3 enough.1 enough.2.1 enough.2.2
    norm_num at z
  have n4 : B<1 ∨ Q<9 ∨ S<2 := by
    by_contra! enough
    have z := forbid 1 9 2 enough.1 enough.2.1 enough.2.2
    norm_num at z
  have n5 : B<2 ∨ Q<7 ∨ S<3 := by
    by_contra! enough
    have z := forbid 2 7 3 enough.1 enough.2.1 enough.2.2
    norm_num at z
  have n6 : B<3 ∨ Q<5 ∨ S<4 := by
    by_contra! enough
    have z := forbid 3 5 4 enough.1 enough.2.1 enough.2.2
    norm_num at z
  change B≤5 at cubes
  change Q≤10 at quints
  change B+Q≤11 at slots
  change B+2*Q+3*S≤26
  omega

theorem absent38 : ¬Pack 38 62 := by
  classical
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (n:=61) h
  obtain ⟨I,many⟩ := BoundarySlots.account boundary (by decide) (by decide) id
  obtain ⟨cu,qu,slots⟩ := BoundarySlots.limits boundary (by decide) I
  have few := count I cu qu slots
  have no : classSet c I 9=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have w : wt b.val=9 := (Finset.mem_filter.mp hb).2
    have lim := (BoundaryBlocks.small c boundary (by rw [finrank_fin_fun]) b.property.1).2
    omega
  rw [no,Finset.card_empty] at many
  omega

end
end Width62Generic

namespace StrictThirtyEight
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingReduction PackingShorten Module Packing37

theorem exact38 (d : ℕ) : Pack 38 d ↔ 63≤d := by
  constructor
  · intro p
    by_contra! fail
    exact Width62Generic.absent38 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 38 (by decide) (by decide)
    have h : Pack 38 63 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen h bound

theorem bound (d : ℕ) : ∀ k,38≤k → Pack k d → 7*k≤4*d+17 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := StrictSeven.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+18 := by omega
    by_cases low : k≤41
    · have endpoint : k=38 ∧ d=62 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact Width62Generic.absent38 p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have base := StrictSeven.bound _ s (by omega) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

end
end StrictThirtyEight

namespace Census39
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts

structure Profile where
  cubes : ℕ
  quints : ℕ
  septics : ℕ
  nonics : ℕ
deriving Inhabited

def weight (p : Profile) := 3*p.cubes+5*p.quints+7*p.septics+9*p.nonics
def price (p : Profile) := 2*p.cubes+3*p.quints+4*p.septics+5*p.nonics
def fits (p : Profile) (b q s t : ℕ) := p.cubes≤b ∧ p.quints≤q ∧ p.septics≤s ∧ p.nonics≤t
instance (p b q s t) : Decidable (fits p b q s t) := by unfold fits; infer_instance

def test (p : Profile) := (weight p≤63 → 39≤64-weight p+price p ∧ 195≤3*(64-weight p)+8+5*price p) ∧
    (63<weight p → 39≤price p)
instance (p) : Decidable (test p) := by unfold test; infer_instance

def obstructions : Array Profile := #[
  ⟨0,0,2,2⟩,⟨0,0,0,3⟩,⟨0,0,4,1⟩,⟨0,7,4,0⟩,⟨0,0,6,0⟩,⟨0,8,2,1⟩,
  ⟨0,8,1,2⟩,⟨1,5,5,0⟩,⟨1,6,3,1⟩,⟨1,8,3,0⟩,⟨0,9,0,2⟩,⟨3,6,1,2⟩,
  ⟨2,6,4,0⟩,⟨0,10,2,0⟩,⟨1,9,1,1⟩,⟨2,7,2,1⟩,⟨3,4,5,0⟩,⟨3,5,3,1⟩]
def row (i : Fin 18) := obstructions[i.val]!

theorem invalid : ∀ i,¬test (row i) := by decide +kernel
theorem covers : ∀ (b : Fin 6) (q : Fin 11) (s : Fin 6) (t : Fin 3),
    b.val+q.val≤11 → 28≤b.val+2*q.val+3*s.val+4*t.val →
    ∃ i,fits (row i) b.val q.val s.val t.val := by decide +kernel

theorem bound {c : Code (PackingReduction.V 39) 39 63} (hyp : Hyp 39 63) (I : Finset (Block c))
    (cubes : (classSet c I 3).card≤5) (quints : (classSet c I 5).card≤10)
    (slots : (classSet c I 3).card+(classSet c I 5).card≤11) :
    (classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card≤27 := by
  let b := (classSet c I 3).card
  let q := (classSet c I 5).card
  let s := (classSet c I 7).card
  let t := (classSet c I 9).card
  have checked (p : Profile) (f : fits p b q s t) : test p := by
    exact pick_four c hyp (by rw [finrank_fin_fun]) (by decide) I _ _ _ _ f.1 f.2.1 f.2.2.1 f.2.2.2
  have ss : s<6 := by
    by_contra! too
    exact invalid 4 (checked (row 4) ⟨Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _⟩)
  have tt : t<3 := by
    by_contra! too
    exact invalid 1 (checked (row 1) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too⟩)
  change b+2*q+3*s+4*t≤27
  by_contra! high
  change b≤5 at cubes
  change q≤10 at quints
  obtain ⟨i,hit⟩ := covers ⟨b,by omega⟩ ⟨q,by omega⟩ ⟨s,ss⟩ ⟨t,tt⟩ slots (Nat.succ_le_of_lt high)
  exact invalid i (checked (row i) hit)

end Census39

namespace Width64
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37
open BoundaryBlocks BoundaryCuts

theorem boundary : Hyp 39 63 where
  line := by decide
  minimal d p := by have h := StrictSeven.bound d 39 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k≤37
    · exact Width62Generic.previous early p
    · have eq : k=38 := by omega
      subst k
      have floor := (StrictThirtyEight.exact38 d).1 p
      omega

theorem absent39 : ¬Pack 39 64 := by
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=39) (n:=63) h
  obtain ⟨I,many⟩ := BoundarySlots.account boundary (by decide) (by decide) id
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits boundary (by decide) I
  have few := Census39.bound boundary I cubes quints slots
  omega

theorem exact39 (d : ℕ) : Pack 39 d ↔ 65≤d := by
  constructor
  · intro p
    by_contra! fail
    exact absent39 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 39 (by decide) (by decide)
    have p : Pack 39 65 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,39≤k → Pack k d → 7*k≤4*d+16 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := StrictThirtyEight.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+17 := by omega
    by_cases low : k≤42
    · have endpoint : k=39 ∧ d=64 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent39 p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have within : 38≤s := by omega
    have base := StrictThirtyEight.bound _ s within child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

end
end Width64

namespace ExactThrough39
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤39) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  by_cases old : k≤37
  · exact ExactPackingWidth.optimal_width lo old
  · have cases : k=38 ∨ k=39 := by omega
    rcases cases with rfl|rfl
    · exact StrictThirtyEight.exact38 d
    · exact Width64.exact39 d

end ExactThrough39

#print axioms StrictThirtyEight.exact38
#print axioms Width64.exact39
#print axioms ExactThrough39.optimal_width
#print axioms Width64.bound

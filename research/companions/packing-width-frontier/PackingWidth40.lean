/-
The exact width for 40 binary product channels and a lower bound of 109 for 64.
sofakingdom82, with Codex assistance, December 2026.

In the binary polynomial product-packing model of PR 23, 40 independent
channels require 67 coefficients. PR 140 supplies the matching construction.
The resulting inequality for k ≥ 40 is 7k ≤ 4d+15.

The residue step extends the field argument of PR 93 to products with a
degree-two or degree-four component, including a repeated quadratic. It
excludes six independent coordinates in any degree-eleven block with no
linear, cubic or quintic factor. PR 137 independently studied degree eleven
by computation for the linked-CRT construction. The result here treats
arbitrary linear encoders and decoders for the indicated residue algebras.

At width 66 the subset tests force five cubic, six quintic and four septic
blocks. Cutting the quintics and septics removes 58 coefficients at a cost
of at most 34 input dimensions. Each surviving cubic forces a distinct
nonzero linear check on at most two dimensions of dual space. Five such
checks cannot fit over the binary field.

https://github.com/MuncleUscles/keccak-proving/pull/23
https://github.com/MuncleUscles/keccak-proving/pull/93
https://github.com/MuncleUscles/keccak-proving/pull/132
https://github.com/MuncleUscles/keccak-proving/pull/137
https://github.com/MuncleUscles/keccak-proving/pull/140
-/
import PackingWidth39
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

namespace OddAlgebraRelations
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
abbrev V (k : ℕ) := Fin k → F
variable {k : ℕ}
def unit (i : Fin k) : V k := fun j => if i=j then 1 else 0

theorem sum_unit (x : V k) : ∑ i,x i • unit i=x := by
  funext j
  simp [unit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem unit_coords (x : V k) {i j : Fin k} (diff : i≠j)
    (rest : ∀ t,t≠i → t≠j → x t=0) : x=x i • unit i+x j • unit j := by
  funext t
  by_cases it : i=t
  · subst t; simp [unit,Ne.symm diff]
  by_cases jt : j=t
  · subst t; simp [unit,diff]
  simp [unit,it,jt,rest t (Ne.symm it) (Ne.symm jt)]

def Relation {A : Type} [CommRing A] (u : Fin k→A) (a : Fin k) := ∀ i j, i≠j →
  u i*u j=0 ∨ u i*u j=u a*u i ∨ u i*u j=u a*u j ∨ u i*u j=u a*(u i+u j)

/-- The kernel-lifting step of PR 93 needs only a cancellable anchor.
    The other basis vectors may be zero divisors. -/
theorem relation {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    (dim : finrank F A+1=2*k) (E : V k→ₗ[F] A) (D : A→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y) (a : Fin k)
    (cancel : Function.Injective (fun z : A => E (unit a)*z)) :
    Relation (fun i => E (unit i)) a := by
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
  have dims : finrank F H=finrank F (ker D) := by change finrank F (ker bit)=_; omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inject
  have lift (i j : Fin k) (diff : i≠j) : ∃ w : V k,u a*E w=u i*u j := by
    have zero : u i*u j∈ker D := by
      change D (E (unit i)*E (unit j))=0
      rw [law]; funext t
      by_cases eq : i=t
      · subst t; simp [unit,Ne.symm diff]
      · simp [unit,eq]
    obtain ⟨w,h⟩ := onto ⟨_,zero⟩
    exact ⟨w.val,congrArg Subtype.val h⟩
  intro i j diff
  obtain ⟨w,hw⟩ := lift i j diff
  have sparse (t) (ti : t≠i) (tj : t≠j) : w t=0 := by
    obtain ⟨v,hv⟩ := lift j t tj.symm
    have eq : E w*u t=u i*E v := by
      apply cancel
      change u a*(E w*u t)=u a*(u i*E v)
      calc u a*(E w*u t)=(u a*E w)*u t := (mul_assoc ..).symm
        _ = u i*(u j*u t) := by rw [hw,mul_assoc]
        _ = u a*(u i*E v) := by rw [←hv,mul_left_comm]
    have x := congrFun (congrArg D eq) t
    change D (E w*E (unit t)) t=D (E (unit i)*E v) t at x
    simpa [law,unit,Ne.symm ti] using x
  have rep := congrArg E (unit_coords w diff sparse)
  rw [map_add,map_smul,map_smul] at rep
  have bits : ∀ x : F,x=0 ∨ x=1 := by decide
  rw [←hw,rep]
  rcases bits (w i) with hi|hi <;> rcases bits (w j) with hj|hj <;> simp [hi,hj,u]

variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem exceptional {p : Fin k→K} {a i : Fin k} (rel : Relation p a)
    (nz : p i≠0) (diff : p i≠p a) {t : Fin k} (ne : i≠t)
    (tz : p t≠0) (ta : p t≠p a) : (p i-p a)*p t=p a*p i := by
  rcases rel i t ne with zero|left|right|both
  · exact ((mul_ne_zero nz tz) zero).elim
  · rw [mul_comm (p a) (p i)] at left
    exact (ta (mul_left_cancel₀ nz left)).elim
  · exact (diff (mul_right_cancel₀ tz right)).elim
  · calc (p i-p a)*p t=p i*p t-p a*p t := sub_mul .. 
      _ = p a*p i := by rw [both,mul_add]; ring

theorem three_values (p : Fin k→K) (a : Fin k) (rel : Relation p a) :
    ∃ x y,∀ i,p i=0 ∨ p i=p a ∨ p i=x ∨ p i=y := by
  classical
  by_cases pure : ∀ i,p i=0 ∨ p i=p a
  · exact ⟨0,0,fun i => (pure i).elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  push_neg at pure
  obtain ⟨i,nz,diff⟩ := pure
  by_cases extra : ∃ j,j≠i ∧ p j≠0 ∧ p j≠p a
  · obtain ⟨j,ji,jz,ja⟩ := extra
    refine ⟨p i,p j,?_⟩
    intro t
    by_cases z : p t=0
    · exact Or.inl z
    by_cases eq : p t=p a
    · exact Or.inr (Or.inl eq)
    by_cases same : t=i
    · exact Or.inr (Or.inr (Or.inl (congrArg p same)))
    have left := exceptional rel nz diff (Ne.symm same) z eq
    have right := exceptional rel nz diff (Ne.symm ji) jz ja
    exact Or.inr (Or.inr (Or.inr (mul_left_cancel₀ (sub_ne_zero.mpr diff) (left.trans right.symm))))
  · refine ⟨p i,p i,?_⟩
    intro t
    by_cases z : p t=0
    · exact Or.inl z
    by_cases eq : p t=p a
    · exact Or.inr (Or.inl eq)
    have same : t=i := by by_contra ne; exact extra ⟨t,ne,z,eq⟩
    exact Or.inr (Or.inr (Or.inl (congrArg p same)))

theorem bound (E : V k→ₗ[F] K) (a : Fin k) (rel : Relation (fun i => E (unit i)) a) :
    finrank F (range E)≤3 := by
  obtain ⟨b,c,values⟩ := three_values (fun i => E (unit i)) a rel
  obtain ⟨S,rank,ha,hb,hc⟩ := ProjectionBound.three (E (unit a)) b c
  have sub : range E≤S := by
    rintro x ⟨v,rfl⟩
    rw [←sum_unit v,map_sum]
    apply S.sum_mem
    intro i _
    rw [map_smul]
    apply S.smul_mem
    rcases values i with h|h|h|h
    · exact h ▸ S.zero_mem
    · exact h ▸ ha
    · exact h ▸ hb
    · exact h ▸ hc
  exact (Submodule.finrank_mono sub).trans rank

end
end OddAlgebraRelations

namespace LocalAlgebraSplit
noncomputable section
open Module LinearMap OddAlgebraRelations
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914

def PackA (k : ℕ) (R : Type) [CommRing R] [Algebra F R] := ∃ (E : V k→ₗ[F] R) (D : R→ₗ[F] V k),
    ∀ x y,D (E x*E y)=x*y

theorem from_subspace {R : Type} [CommRing R] [Algebra F R] {k r : ℕ} (S : Submodule F (V k))
    (E : S→ₗ[F] R) (D : R→ₗ[F] V k) (law : ∀ x y,D (E x*E y)=x.val*y.val)
    (enough : r≤finrank F S) : PackA r R := by
  obtain ⟨pick,t,ht⟩ := PackingCoordinates.select S.subtype Subtype.val_injective
  let f := Fin.castLEEmb enough
  let into := t.symm.toLinearMap.comp (BoundaryReaders.embed f)
  let proj : V k →ₗ[F] V r := LinearMap.pi fun i => LinearMap.proj (pick (f i))
  have hit (x : V r) (j : Fin r) : (into x).val (pick (f j))=x j := by
    change S.subtype (into x) (pick (f j))=x j
    rw [←ht]
    change t (t.symm (BoundaryReaders.embed f x)) (f j)=x j
    rw [t.apply_symm_apply,BoundaryReaders.embed_hit]
  refine ⟨E.comp into,proj.comp D,?_⟩
  intro x y
  funext j
  change D (E (into x)*E (into y)) (pick (f j))=x j*y j
  rw [law]
  exact congrArg₂ (·*·) (hit x j) (hit y j)

variable {R K : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [Field K] [Algebra F K] [FiniteDimensional F K]

theorem separate (J : Submodule F R) (nil : ∀ x∈J,∀ y∈J,x*y=0)
    (outside : ∀ x,x∉J → IsUnit x) {a b : ℕ} (small : a≤2) (cap : a+b≤5)
    (leftCap : ¬PackA (a+1) R) (rightCap : ¬PackA (b+1) K) (size : finrank F (R×K)=11) :
    ¬PackA 6 (R×K) := by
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
    have rel := relation (by omega : finrank F (R×K)+1=2*6) E D law i cancel
    have proj : Relation (fun j => P (unit j)) i := by
      intro j t diff
      rcases rel j t diff with h|h|h|h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (Or.inl (congrArg Prod.snd h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd h)))
    have le := OddAlgebraRelations.bound P i proj
    have dims := P.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at dims
    change finrank F (ker P)≤a at left
    omega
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

end
end LocalAlgebraSplit

namespace FieldLocalCapacity
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

theorem elementary {r : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (p : PackA (r+1) K) : 2*(r+1)≤finrank F K+1 := by
  classical
  obtain ⟨E,D,law⟩ := p
  have ei : Function.Injective E := by
    intro x y eq
    simpa using (law x 1).symm.trans ((congrArg (fun z => D (z*E 1)) eq).trans (law y 1))
  have ds : Function.Surjective D := fun x => ⟨E x*E 1,by simpa using law x 1⟩
  let i : Fin (r+1) := 0
  let u := E (unit i)
  have nz : u≠0 := by
    intro z
    have eq : unit i=0 := ei (z.trans (map_zero E).symm)
    have b := congrFun eq i
    simpa [unit] using b
  let bit : V (r+1)→ₗ[F] F := LinearMap.proj i
  let H := ker bit
  have bs : Function.Surjective bit := by intro z; exact ⟨fun _ => z,rfl⟩
  have dh := bit.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr bs,finrank_top,finrank_self,finrank_fin_fun] at dh
  have dd := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ds,finrank_top,finrank_fin_fun] at dd
  let mult := (Algebra.lmul F K u).comp (E.comp H.subtype)
  have mk (x : H) : mult x∈ker D := by
    rw [LinearMap.mem_ker]
    change D (E (unit i)*E x.val)=0
    rw [law]
    funext t
    have zero : x.val i=0 := x.property
    by_cases eq : i=t
    · subst t; simp [unit,zero]
    · simp [unit,eq]
  let into := mult.codRestrict (ker D) mk
  have inject : Function.Injective into := by
    intro x y h
    have prod : u*E x.val=u*E y.val := congrArg Subtype.val h
    exact Subtype.ext (ei (mul_left_cancel₀ nz prod))
  have le := LinearMap.finrank_le_finrank_of_injective inject
  change finrank F (ker bit)≤finrank F (ker D) at le
  omega

theorem residue_field {k : ℕ} (g : P) (hg : g.Monic) [ig : Fact (Irreducible g)]
    (lo : 4≤k) (p : PackA k (AdjoinRoot g)) : 2*k≤g.natDegree := by
  obtain ⟨E,D,law⟩ := p
  let e := (AdjoinRoot.modByMonicHom hg).comp E
  let d := D.comp (AdjoinRoot.mkₐ g).toLinearMap
  apply Width53.field lo ig.out
  refine ⟨e,d,?_⟩
  intro x y
  change D (AdjoinRoot.mk g ((e x*e y) %ₘ g))=x*y
  rw [QuadraticSeptic.mk_remainder _ _ hg,map_mul]
  change D (AdjoinRoot.mk g (AdjoinRoot.modByMonicHom hg (E x)) *
    AdjoinRoot.mk g (AdjoinRoot.modByMonicHom hg (E y)))=x*y
  rw [AdjoinRoot.mk_leftInverse hg,AdjoinRoot.mk_leftInverse hg,law]

theorem transport {k : ℕ} (a b : P) (ha : a.Monic) (hb : b.Monic) (cop : IsCoprime a b)
    (p : NonicResidual.Residue k (a*b)) : PackA k (AdjoinRoot a × AdjoinRoot b) := by
  obtain ⟨E,D,law⟩ := p
  let t := QuadraticSeptic.crt a b cop
  let forward := t.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let back := t.symm.toAddEquiv.toAddMonoidHom.toZModLinearMap 2
  let e := forward.comp ((AdjoinRoot.mkₐ (a*b)).toLinearMap.comp E)
  let d := D.comp ((AdjoinRoot.modByMonicHom (ha.mul hb)).comp back)
  refine ⟨e,d,?_⟩
  intro x y
  change D (AdjoinRoot.modByMonicHom (ha.mul hb)
    (t.symm (t (AdjoinRoot.mk (a*b) (E x))*t (AdjoinRoot.mk (a*b) (E y)))))=x*y
  rw [←map_mul,t.symm_apply_apply,←map_mul,AdjoinRoot.modByMonicHom_mk,law]

theorem pair {a b : P} (ia : Irreducible a) (ib : Irreducible b)
    (degrees : (a.natDegree=2 ∧ b.natDegree=9) ∨ (a.natDegree=4 ∧ b.natDegree=7))
    (cop : IsCoprime a b) (pack : NonicResidual.Residue 6 (a*b)) : False := by
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  have ma := Packing37.monic₂ ia.ne_zero
  have mb := Packing37.monic₂ ib.ne_zero
  letI : FiniteDimensional F (AdjoinRoot a) := ma.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have da : finrank F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
  have db : finrank F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  have size : finrank F (AdjoinRoot a × AdjoinRoot b)=11 := by
    rw [Module.finrank_prod,da,db]; rcases degrees with h|h <;> omega
  let J : Submodule F (AdjoinRoot a) := ⊥
  have nil (x) (hx : x∈J) (y) (_ : y∈J) : x*y=0 := by rw [(Submodule.mem_bot F).mp hx,zero_mul]
  have invert (x) (nx : x∉J) : IsUnit x := isUnit_iff_ne_zero.mpr (fun h => nx ((Submodule.mem_bot F).mpr h))
  have p := transport a b ma mb cop pack
  rcases degrees with ⟨two,nine⟩|⟨four,seven⟩
  · apply separate (a:=1) (b:=4) J nil invert (by decide) (by decide) _ _ size p
    · intro h; have bad := elementary h; omega
    · intro h; have bad := residue_field b mb (by decide) h; omega
  · apply separate (a:=2) (b:=3) J nil invert (by decide) (by decide) _ _ size p
    · intro h; have bad := elementary h; omega
    · intro h; have bad := residue_field b mb (by decide) h; omega

end
end FieldLocalCapacity

namespace RepeatedQuadratic
noncomputable section
open Module Polynomial LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

def reduce (q : P) : AdjoinRoot (q^2) →ₐ[F] AdjoinRoot q :=
  AdjoinRoot.algHomOfDvd F _ _ (by rw [sq]; exact dvd_mul_right ..)

theorem reduce_mk (q z : P) : reduce q (AdjoinRoot.mk (q^2) z)=AdjoinRoot.mk q z := by
  change (aeval (AdjoinRoot.root q)) z=AdjoinRoot.mk q z
  exact AdjoinRoot.aeval_eq z

theorem nil {q : P} {x y : AdjoinRoot (q^2)} (hx : reduce q x=0) (hy : reduce q y=0) : x*y=0 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [reduce_mk,AdjoinRoot.mk_eq_zero] at hx hy
  rw [←map_mul,AdjoinRoot.mk_eq_zero,sq]
  exact mul_dvd_mul hx hy

theorem outside {q : P} (iq : Irreducible q) {x : AdjoinRoot (q^2)} (hx : reduce q x≠0) : IsUnit x := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [reduce_mk,Ne,AdjoinRoot.mk_eq_zero] at hx
  have cop : IsCoprime (q^2) a := (iq.coprime_iff_not_dvd.mpr hx).pow_left
  obtain ⟨s,t,eq⟩ := cop
  have inv := congrArg (AdjoinRoot.mk (q^2)) eq
  simp only [map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_one] at inv
  exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans inv⟩

theorem cap {q : P} (iq : Irreducible q) (deg : q.natDegree=2) : ¬PackA 3 (AdjoinRoot (q^2)) := by
  rintro ⟨E,D,law⟩
  let T := (reduce q).toLinearMap.comp E
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have z : reduce q (E x)=0 := hx
    have p := law x x
    rw [nil z z,map_zero] at p
    apply (Submodule.mem_bot F).mpr
    funext i
    exact (mul_self_eq_zero.mp (congrFun p.symm i))
  letI : Fact (Irreducible q) := ⟨iq⟩
  letI : FiniteDimensional F (AdjoinRoot q) := (Packing37.monic₂ iq.ne_zero).finite_adjoinRoot
  have d : finrank F (AdjoinRoot q)=q.natDegree := finrank_quotient_span_eq_natDegree
  have bad := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_fin_fun,d,deg] at bad
  omega

theorem product {q b : P} (iq : Irreducible q) (ib : Irreducible b) (dq : q.natDegree=2) (db : b.natDegree=7)
    (cop : IsCoprime (q^2) b) (pack : NonicResidual.Residue 6 ((q^2)*b)) : False := by
  have mq := Packing37.monic₂ iq.ne_zero
  have mb := Packing37.monic₂ ib.ne_zero
  letI : Fact (Irreducible b) := ⟨ib⟩
  letI : FiniteDimensional F (AdjoinRoot (q^2)) := (mq.pow 2).finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have left : finrank F (AdjoinRoot (q^2))=(q^2).natDegree := finrank_quotient_span_eq_natDegree
  have right : finrank F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  have size : finrank F (AdjoinRoot (q^2) × AdjoinRoot b)=11 := by
    rw [Module.finrank_prod,left,right,natDegree_pow,dq,db]
  apply separate (a:=2) (b:=3) (ker (reduce q).toLinearMap)
    (fun _ hx _ hy => nil hx hy) (fun _ hx => outside iq hx) (by decide) (by decide)
    (cap iq dq) _ size (FieldLocalCapacity.transport _ _ (mq.pow 2) mb cop pack)
  intro h
  have lower := FieldLocalCapacity.residue_field b mb (by decide) h
  omega

end
end RepeatedQuadratic

namespace UndecicCapacity
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 NonicFactors

theorem quadratic_eq {p : P} (ip : Irreducible p) (degree : p.natDegree=2) : p=Q.p := by
  let a : Divisor := ⟨p,0,ip.ne_zero⟩
  have size : wt a=2 := by change p.natDegree+0=2; omega
  rcases classify a (by omega) with div|⟨i,h⟩|h|⟨i,h⟩|⟨i,h⟩
  · have bad (i : Fin 3) : ¬p ∣ (R i).p := by
      intro dvd
      have d := natDegree_le_of_dvd dvd (R i).nz
      have w := wR i; unfold wt at w; omega
    have dvd : p ∣ base.p*base.p := div.1
    have one : p ∣ base.p := (ip.prime.dvd_mul.mp dvd).elim id id
    change p ∣ ((R 0).p*(R 1).p)*(R 2).p at one
    rcases ip.prime.dvd_mul.mp one with pair|last
    · exact ((ip.prime.dvd_mul.mp pair).elim (bad 0) (bad 1)).elim
    · exact (bad 2 last).elim
  · rw [h,wtri] at size; contradiction
  · exact congrArg Divisor.p h
  · rw [h,wmix] at size; contradiction
  · rw [h,wC] at size; contradiction

theorem cop_of_lt {a b : P} (az : a≠0) (ib : Irreducible b) (lt : a.natDegree<b.natDegree) : IsCoprime a b :=
  (ib.coprime_iff_not_dvd.mpr (fun f => (not_le_of_gt lt) (natDegree_le_of_dvd f az))).symm

theorem four_seven {a b : P} (az : a≠0) (ib : Irreducible b) (da : a.natDegree=4) (db : b.natDegree=7)
    (no : NoOdd a) (pack : NonicResidual.Residue 6 (a*b)) : False := by
  have cop := cop_of_lt az ib (by omega)
  by_cases ia : Irreducible a
  · exact FieldLocalCapacity.pair ia ib (Or.inr ⟨da,db⟩) cop pack
  obtain ⟨p,q,eq,pp,pq⟩ := split az (by omega) ia
  have z := az; rw [eq] at z
  have pz := left_ne_zero_of_mul z
  have qz := right_ne_zero_of_mul z
  have sum := congrArg natDegree eq; rw [natDegree_mul pz qz] at sum
  have pd : p∣a := ⟨q,eq⟩
  have qd : q∣a := ⟨p,eq.trans (mul_comm ..)⟩
  have n1 := no p pd
  have n2 := no q qd
  have dp : p.natDegree=2 := by omega
  have dq : q.natDegree=2 := by omega
  have ip := irr pz (Or.inl dp) (fun t f => no t (f.trans pd))
  have iq := irr qz (Or.inl dq) (fun t f => no t (f.trans qd))
  have same := (quadratic_eq ip dp).trans (quadratic_eq iq dq).symm
  have square : a=p^2 := by rw [sq,eq,same]
  rw [square] at cop pack
  exact RepeatedQuadratic.product ip ib dp db cop pack

theorem two_nine {a b : P} (ia : Irreducible a) (bz : b≠0) (da : a.natDegree=2) (db : b.natDegree=9)
    (no : NoOdd (a*b)) (pack : NonicResidual.Residue 6 (a*b)) : False := by
  rcases nine bz db (fun t f => no t (f.trans (dvd_mul_left ..))) with ib|⟨q,s,eq,dq,ds,iq,is,_⟩
  · exact FieldLocalCapacity.pair ia ib (Or.inl ⟨da,db⟩) (cop_of_lt ia.ne_zero ib (by omega)) pack
  have four : (a*q).natDegree=4 := by rw [natDegree_mul ia.ne_zero iq.ne_zero,da,dq]
  rw [eq,←mul_assoc] at no pack
  exact four_seven (mul_ne_zero ia.ne_zero iq.ne_zero) is four ds (fun t f => no t (f.trans (dvd_mul_right ..))) pack

theorem no_eleven {d : Divisor} (w : wt d=11) (clear : Clear d) (pack : NonicResidual.Residue 6 d.p) : False := by
  obtain ⟨dw,no⟩ := clean clear
  by_cases ir : Irreducible d.p
  · have low := Width53.field (by decide : 4≤6) ir pack
    omega
  obtain ⟨a,b,eq,pa,pb⟩ := split d.nz (by omega) ir
  have z := d.nz; rw [eq] at z
  have az := left_ne_zero_of_mul z
  have bz := right_ne_zero_of_mul z
  have sum := congrArg natDegree eq; rw [natDegree_mul az bz] at sum
  have toA : a∣d.p := ⟨b,eq⟩
  have toB : b∣d.p := ⟨a,eq.trans (mul_comm ..)⟩
  have na : NoOdd a := fun t f => no t (f.trans toA)
  have nb : NoOdd b := fun t f => no t (f.trans toB)
  have n1 := no a toA; have n2 := no b toB
  have shape : a.natDegree=2 ∨ a.natDegree=4 ∨ a.natDegree=7 ∨ a.natDegree=9 := by omega
  rw [eq] at pack no
  rcases shape with h|h|h|h
  · exact two_nine (irr az (Or.inl h) na) bz h (by omega) no pack
  · exact four_seven az (irr bz (Or.inr (by omega)) nb) h (by omega) na pack
  · rw [mul_comm] at pack
    exact four_seven bz (irr az (Or.inr h) na) (by omega) h nb pack
  · rw [mul_comm] at pack no
    exact two_nine (irr bz (Or.inl (by omega)) nb) az (by omega) h no pack

end
end UndecicCapacity

namespace UndecicCuts
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k : ℕ}
variable (c : Code U m n)


theorem pick_five (hyp : Hyp k n) (dim : finrank F U=k) (range : k≤61) (I : Finset (BoundaryBlocks.Block c))
    (b q s t u : ℕ) (bc : b≤(classSet c I 3).card) (qc : q≤(classSet c I 5).card)
    (sc : s≤(classSet c I 7).card) (tc : t≤(classSet c I 9).card) (uc : u≤(classSet c I 11).card) :
    let w := 3*b+5*q+7*s+9*t+11*u
    let h := 2*b+3*q+4*s+5*t+6*u
    (w≤n → k≤n+1-w+h ∧ 5*k≤3*(n+1-w)+8+5*h) ∧ (n<w → k≤h) := by
  classical
  obtain ⟨B,wb,Wb,Pb⟩ := sample c I 3 2 b (by decide) bc
  obtain ⟨Q,wq,Wq,Pq⟩ := sample c I 5 3 q (by decide) qc
  obtain ⟨S,ws,Ws,Ps⟩ := sample c I 7 4 s (by decide) sc
  obtain ⟨T,wt,Wt,Pt⟩ := sample c I 9 5 t (by decide) tc
  obtain ⟨U,wu,Wu,Pu⟩ := sample c I 11 6 u (by decide) uc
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
  have pu := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dis wb wu (by decide),dis wq wu (by decide)⟩,dis ws wu (by decide)⟩,dis wt wu (by decide)⟩
  have checked := test c hyp dim range ((((B∪Q)∪S)∪T)∪U)
  simpa only [Finset.sum_union pu,Finset.sum_union pt,Finset.sum_union ps,Finset.sum_union bq,Wb,Wq,Ws,Wt,Wu,Pb,Pq,Ps,Pt,Pu] using checked

end
end UndecicCuts

namespace UndecicSlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
open BoundarySlots (mark mark_sum lowSlot slots)
open BoundaryCuts (classSet)
variable {k n : ℕ} {c : Full k n}

theorem per_block (hyp : Hyp k n) (upper : k≤40) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h|h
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
    · have cap : J.card≤5 := by
        by_contra! high
        exact UndecicCapacity.no_eleven h clear (BoundaryReaders.residue c id b clear J use 6 (by omega))
      simpa [mark,clear,h] using cap
  · rcases shape with h|h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem account (hyp : Hyp k n) (upper : k≤40) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)) := by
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
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  exact ⟨I,by omega⟩

end
end UndecicSlots

namespace Census40
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts

structure Profile where
  cubes : ℕ
  quints : ℕ
  septics : ℕ
  nonics : ℕ
  undecics : ℕ
deriving Inhabited

def weight (p : Profile) := 3*p.cubes+5*p.quints+7*p.septics+9*p.nonics+11*p.undecics
def price (p : Profile) := 2*p.cubes+3*p.quints+4*p.septics+5*p.nonics+6*p.undecics
def fits (p : Profile) (b q s t u : ℕ) := p.cubes≤b ∧ p.quints≤q ∧ p.septics≤s ∧ p.nonics≤t ∧ p.undecics≤u
instance (p b q s t u) : Decidable (fits p b q s t u) := by unfold fits; infer_instance

def test (p : Profile) := (weight p≤65 → 40≤66-weight p+price p ∧ 200≤3*(66-weight p)+8+5*price p) ∧
    (65<weight p → 40≤price p)
instance (p) : Decidable (test p) := by unfold test; infer_instance

def obstructions : Array Profile := #[
  ⟨0,0,7,0,0⟩,⟨0,0,0,4,0⟩,⟨0,0,0,0,3⟩,⟨0,0,2,1,1⟩,⟨0,0,3,2,0⟩,
  ⟨0,0,1,0,2⟩,⟨0,0,0,2,1⟩,⟨0,6,5,0,0⟩,⟨0,0,4,0,1⟩,⟨0,0,1,3,0⟩,
  ⟨0,0,5,1,0⟩,⟨0,7,3,1,0⟩,⟨0,0,0,1,2⟩,⟨0,8,1,2,0⟩,⟨0,8,2,0,1⟩,
  ⟨0,8,0,3,0⟩,⟨0,8,1,1,1⟩,⟨1,4,6,0,0⟩,⟨1,5,4,1,0⟩,⟨0,9,3,0,0⟩,
  ⟨1,6,2,2,0⟩,⟨1,6,3,0,1⟩,⟨1,7,4,0,0⟩,⟨0,9,0,0,2⟩,⟨1,8,2,1,0⟩,
  ⟨0,9,0,1,1⟩,⟨3,6,0,3,0⟩,⟨3,6,1,1,1⟩,⟨2,5,5,0,0⟩,⟨2,6,3,1,0⟩,
  ⟨1,8,0,0,2⟩,⟨0,10,1,1,0⟩,⟨1,9,0,2,0⟩,⟨1,9,1,0,1⟩,⟨2,7,1,2,0⟩,
  ⟨2,7,2,0,1⟩,⟨3,3,6,0,0⟩,⟨3,4,4,1,0⟩,⟨3,5,2,2,0⟩,⟨3,5,3,0,1⟩]
def row (i : Fin 40) := obstructions[i.val]!

theorem invalid : ∀ i,¬test (row i) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem covers : ∀ (b : Fin 6) (q : Fin 11) (s : Fin 7) (t : Fin 4) (u : Fin 3),
    b.val+q.val≤11 → 29≤b.val+2*q.val+3*s.val+4*t.val+5*u.val →
    (b.val=5 ∧ q.val=6 ∧ s.val=4) ∨ ∃ i,fits (row i) b.val q.val s.val t.val u.val := by decide +kernel

theorem restrict {c : Code (PackingReduction.V 40) 40 65} (hyp : Hyp 40 65) (I : Finset (Block c))
    (cubes : (classSet c I 3).card≤5) (quints : (classSet c I 5).card≤10)
    (slots : (classSet c I 3).card+(classSet c I 5).card≤11)
    (readers : 40≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+
      4*(classSet c I 9).card+5*(classSet c I 11).card) :
    (classSet c I 3).card=5 ∧ (classSet c I 5).card=6 ∧ (classSet c I 7).card=4 := by
  let b := (classSet c I 3).card
  let q := (classSet c I 5).card
  let s := (classSet c I 7).card
  let t := (classSet c I 9).card
  let u := (classSet c I 11).card
  have checked (p : Profile) (f : fits p b q s t u) : test p :=
    UndecicCuts.pick_five c hyp (by rw [finrank_fin_fun]) (by decide) I _ _ _ _ _ f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have hs : s<7 := by
    by_contra! too
    exact invalid 0 (checked (row 0) ⟨Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _⟩)
  have ht : t<4 := by
    by_contra! too
    exact invalid 1 (checked (row 1) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _⟩)
  have hu : u<3 := by
    by_contra! too
    exact invalid 2 (checked (row 2) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too⟩)
  change b≤5 at cubes
  change q≤10 at quints
  change 40≤11+b+2*q+3*s+4*t+5*u at readers
  have many : 29≤b+2*q+3*s+4*t+5*u := by omega
  rcases covers ⟨b,by omega⟩ ⟨q,by omega⟩ ⟨s,hs⟩ ⟨t,ht⟩ ⟨u,hu⟩ slots many with h|⟨i,hit⟩
  · exact h
  · exact (invalid i (checked (row i) hit)).elim

end Census40

namespace DualSpaceCount
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
variable {V ι : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype ι]

theorem bound (E : Submodule F V) (K : ι→Submodule F V)
    (proper : ∀ i,E⊔K i≠⊤) (pairs : Pairwise fun i j => K i⊔K j=⊤) :
    Fintype.card ι+1≤2^(finrank F (V ⧸ E)) := by
  classical
  choose φ nz vanish using fun i => (E⊔K i).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (proper i))
  let f (i) : E.dualAnnihilator := ⟨φ i,(E.mem_dualAnnihilator _).2 (fun x hx => vanish i ((le_sup_left : E≤E⊔K i) hx))⟩
  have nonzero (i) : f i≠0 := fun eq => nz i (congrArg Subtype.val eq)
  have different : Function.Injective f := by
    intro i j eq
    by_contra ne
    have h : φ i=φ j := congrArg Subtype.val eq
    have left : K i≤ker (φ j) := h ▸ (le_sup_right.trans (vanish i))
    have both := sup_le left (le_sup_right.trans (vanish j))
    rw [pairs ne] at both
    exact nz j (LinearMap.ker_eq_top.mp (top_unique both))
  let includeZero : Option ι→E.dualAnnihilator := fun x => x.elim 0 f
  have inject : Function.Injective includeZero := by
    rintro (_|i) (_|j) eq
    · rfl
    · exact (nonzero j eq.symm).elim
    · exact (nonzero i eq).elim
    · exact congrArg some (different eq)
  let basis := Module.finBasis F (V ⧸ E)
  let coords := (Subspace.quotEquivAnnihilator E).symm.trans basis.equivFun
  have card := Fintype.card_le_of_injective (coords ∘ includeZero) (coords.injective.comp inject)
  simpa only [Fintype.card_option,Fintype.card_fun,Fintype.card_fin,ZMod.card] using card

end
end DualSpaceCount

namespace ShortenedDual
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
variable {V ι : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype ι]

theorem inside (W A : Submodule F V) : finrank F (A.comap W.subtype)=finrank F (W⊓A : Submodule F V) := by
  have eq := (Submodule.equivSubtypeMap W (A.comap W.subtype)).finrank_eq
  rwa [Submodule.map_comap_subtype] at eq

theorem obstruction (E W : Submodule F V) (B : ι→Submodule F V)
    (small : finrank F W=8) (remain : 6≤finrank F (W⊓E : Submodule F V))
    (cuts : ∀ i,finrank F (W⊓B i : Submodule F V)=5)
    (pairs : ∀ i j,i≠j → finrank F (W⊓(B i⊓B j) : Submodule F V)=2)
    (fee : ∀ i,finrank F E≤finrank F (E⊓B i : Submodule F V)+2) : Fintype.card ι≤3 := by
  classical
  let X := E.comap W.subtype
  let K (i) := (B i).comap W.subtype
  have xdim : 6≤finrank F X := (inside W E).symm ▸ remain
  have kd (i) : finrank F (K i)=5 := (inside W (B i)).trans (cuts i)
  have meet (i j) (ne : i≠j) : finrank F (K i⊓K j : Submodule F W)=2 := by
    change finrank F ((B i⊓B j).comap W.subtype)=2
    exact (inside W _).trans (pairs i j ne)
  have full : Pairwise fun i j => K i⊔K j=⊤ := by
    intro i j ne
    apply Submodule.eq_top_of_finrank_eq
    have dims := Submodule.finrank_sup_add_finrank_inf_eq (K i) (K j)
    rw [kd,kd,meet i j ne] at dims
    omega
  have proper (i) : X⊔K i≠⊤ := by
    intro all
    have a := Submodule.finrank_sup_add_finrank_inf_eq X (K i)
    rw [all,finrank_top,kd] at a
    have dx : finrank F X=finrank F (W⊓E : Submodule F V) := inside W E
    have dy : finrank F (X⊓K i : Submodule F W)=finrank F (W⊓(E⊓B i) : Submodule F V) := by
      change finrank F ((E⊓B i).comap W.subtype)=_
      exact inside W (E⊓B i)
    have v := Submodule.finrank_sup_add_finrank_inf_eq (W⊓E) (E⊓B i)
    have le : (W⊓E)⊔(E⊓B i)≤E := sup_le inf_le_right inf_le_left
    have upper := Submodule.finrank_mono le
    rw [show (W⊓E)⊓(E⊓B i)=W⊓(E⊓B i) by rw [inf_assoc W E (E⊓B i),←inf_assoc E E (B i),inf_idem]] at v
    have f := fee i
    omega
  have h := DualSpaceCount.bound X K proper full
  have d := X.finrank_quotient_add_finrank
  have codim : finrank F (W ⧸ X)≤2 := by omega
  have count : (2:ℕ)^(finrank F (W ⧸ X))≤2^2 := Nat.pow_le_pow_right (by decide) codim
  have total : Fintype.card ι+1≤4 := h.trans count
  omega

end
end ShortenedDual

namespace DivisorAmbient
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37
open NineQuintics RelativeCuts BoundaryBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k : ℕ}

def multiples (n : ℕ) (a : Divisor) : Submodule F (D n) :=
  (range (times a.p (n-wt a))).comap (D n).subtype

theorem rank (a : Divisor) (h : wt a≤n) : finrank F (multiples n a)=n-wt a+1 := by
  have hg : a.p∈D (wt a) := memD.mpr (Nat.le_add_right ..)
  have sub : multiples n a=range (multIn a.p hg h) := by
    ext x
    constructor
    · rintro ⟨q,hq⟩; exact ⟨q,Subtype.ext hq⟩
    · rintro ⟨q,hq⟩; exact ⟨q,congrArg Subtype.val hq⟩
  rw [sub,finrank_range_of_inj (multIn_injective _ a.nz hg h),dimD]

theorem membership (a : Divisor) (low : wt a≤n) (x : D n) (nx : (x:P)≠0) :
    x∈multiples n a ↔ factor a (lift (x:P) n nx) := by
  change (∃ q : D (n-wt a),a.p*(q:P)=(x:P)) ↔ a.p∣(x:P) ∧ a.e≤n-(x:P).natDegree
  have bound := memD.mp x.property
  have wa : wt a=a.p.natDegree+a.e := rfl
  constructor
  · rintro ⟨q,hq⟩
    have d := memD.mp q.property
    have nz : (q:P)≠0 := fun z => nx (by rw [←hq,z,mul_zero])
    have deg := congrArg natDegree hq
    rw [natDegree_mul a.nz nz] at deg
    exact ⟨⟨_,hq.symm⟩,by omega⟩
  · rintro ⟨⟨q,hq⟩,e⟩
    have nz : q≠0 := fun z => nx (by rw [hq,z,mul_zero])
    have deg := congrArg natDegree hq
    rw [natDegree_mul a.nz nz] at deg
    exact ⟨⟨q,memD.mpr (by omega)⟩,hq.symm⟩

theorem intersect {a b : Divisor} (sep : Apart a b) (low : wt a+wt b≤n) :
    multiples n a⊓multiples n b=multiples n (mulD a b) := by
  ext x
  by_cases z : (x:P)=0
  · have eq : x=0 := Subtype.ext z
    simp [eq]
  rw [Submodule.mem_inf,membership a (by omega) x z,membership b (by omega) x z,
    membership (mulD a b) (by rwa [wt_mul]) x z]
  exact ⟨fun h => combine sep h.1 h.2,fun h => ⟨factor_trans (left_mul a b) h,
    factor_trans (NonicRegion.mul_right a b) h⟩⟩

theorem image_dim (c : Code U m n) (a : Divisor) :
    finrank F (multiples n a⊓range c.enc : Submodule F (D n))=finrank F (space c a) := by
  have sub : (multiples n a).comap c.enc=space c a := rfl
  have t := (Submodule.equivMapOfInjective c.enc c.enc_inj ((multiples n a).comap c.enc)).finrank_eq
  rw [Submodule.map_comap_eq] at t
  rw [←sub,inf_comm (multiples n a) (range c.enc)]
  exact t.symm

end
end DivisorAmbient

namespace CubicDualObstruction
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts DivisorAmbient
variable {c : Code (PackingReduction.V 40) 40 65}

theorem no_profile (hyp : Hyp 40 65) (I : Finset (BoundaryBlocks.Block c)) (bc : (classSet c I 3).card=5)
    (qc : (classSet c I 5).card=6) (sc : (classSet c I 7).card=4) : False := by
  classical
  let T := classSet c I 3
  let Q := classSet c I 5
  let S := classSet c I 7
  have weights {w : ℕ} {j : BoundaryBlocks.Block c} (hj : j∈classSet c I w) : wt j.val=w := (Finset.mem_filter.mp hj).2
  have dim : finrank F (PackingReduction.V 40)=40 := finrank_fin_fun F
  have dis : Disjoint Q S := Finset.disjoint_left.mpr (fun _ a b => by have x := weights a; have y := weights b; omega)
  obtain ⟨p,W,away,div⟩ := BoundaryCuts.product c hyp dim (by decide) (Q∪S)
  have weightSum {w : ℕ} : (∑ j∈classSet c I w,wt j.val) = (classSet c I w).card*w := by
    rw [Finset.sum_congr rfl (fun _ hj => weights hj)]; simp
  have priceSum {w h : ℕ} (eq : 2*h=w+1) : (∑ j∈classSet c I w,fee c j.val) = (classSet c I w).card*h := by
    have price (j) (hj : j∈classSet c I w) : fee c j.val=h := by
      have f := j.property.1.2.2; have d := weights hj; omega
    rw [Finset.sum_congr rfl price]; simp
  have wp : wt p=58 := by
    rw [Finset.sum_union dis] at W
    change wt p=(∑ j∈classSet c I 5,wt j.val)+(∑ j∈classSet c I 7,wt j.val) at W
    rw [weightSum,weightSum,qc,sc] at W
    exact W
  have price : (∑ j∈Q∪S,fee c j.val)=34 := by
    rw [Finset.sum_union dis]
    change (∑ j∈classSet c I 5,fee c j.val)+(∑ j∈classSet c I 7,fee c j.val)=34
    rw [priceSum (h:=3) (by decide),priceSum (h:=4) (by decide),qc,sc]
  obtain ⟨L,cost,inc⟩ := AwayCounts.family (U:=PackingReduction.V 40) (Q∪S) (fun b => space c b.val)
  change codim L≤∑ j∈Q∪S,fee c j.val at cost
  rw [price] at cost
  have subset : L≤space c p := by
    intro x hx
    by_cases nz : (c.enc x:P)=0
    · have zero : x=0 := c.enc_inj (by rw [map_zero]; exact Subtype.ext nz)
      rw [zero]; exact Submodule.zero_mem _
    have hit := div (lift (c.enc x:P) 65 nz) (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
    apply (mem_space c p (by omega) _).2
    have exponent := hit.2
    change p.e≤65-(c.enc x:P).natDegree at exponent
    exact ⟨hit.1,by have d := memD.mp (c.enc x).property; omega⟩
  let E := range c.enc
  let W := multiples 65 p
  let b (i : T) := i.val.val
  let B (i : T) := multiples 65 (b i)
  have wc (i : T) : wt (b i)=3 := weights i.property
  have apart (i : T) : Apart p (b i) := by
    apply apart_flip (away i.val ?_)
    intro hit
    have t := wc i
    change wt i.val.val=3 at t
    rcases Finset.mem_union.mp hit with l|r
    · have h := weights l; omega
    · have h := weights r; omega
  have pair (i j : T) (diff : i≠j) : Apart (b i) (b j) :=
    separate c hyp dim (by decide) i.val.property j.val.property (fun eq => diff (Subtype.ext (Subtype.ext eq)))
  have remain : 6≤finrank F (W⊓E : Submodule F (D 65)) := by
    have le := Submodule.finrank_mono subset
    have dims := L.finrank_quotient_add_finrank
    change codim L+finrank F L=finrank F (PackingReduction.V 40) at dims
    change 6≤finrank F (multiples 65 p⊓range c.enc : Submodule F (D 65))
    rw [image_dim]; omega
  have cuts (i : T) : finrank F (W⊓B i : Submodule F (D 65))=5 := by
    have wi := wc i
    change finrank F (multiples 65 p⊓multiples 65 (b i) : Submodule F (D 65))=_
    rw [intersect (apart i) (by omega),DivisorAmbient.rank _ (by rw [wt_mul]; omega),wt_mul,wp,wi]
  have pairs (i j : T) (diff : i≠j) : finrank F (W⊓(B i⊓B j) : Submodule F (D 65))=2 := by
    have wi := wc i; have wj := wc j
    change finrank F (multiples 65 p⊓(multiples 65 (b i)⊓multiples 65 (b j)) : Submodule F (D 65))=_
    rw [intersect (pair i j diff) (by omega),intersect (apart_product (apart i) (apart j)) (by rw [wt_mul]; omega),
      DivisorAmbient.rank _ (by rw [wt_mul,wt_mul]; omega),wt_mul,wt_mul,wp,wi,wj]
  have f (i : T) : finrank F E≤finrank F (E⊓B i : Submodule F (D 65))+2 := by
    change finrank F (range c.enc)≤finrank F (range c.enc⊓multiples 65 (b i) : Submodule F (D 65))+2
    rw [finrank_range_of_inj c.enc_inj,inf_comm,image_dim]
    have eq := i.val.property.1.2.2
    have wi := wc i
    change 2*fee c (b i)=wt (b i)+1 at eq
    have d := (space c (b i)).finrank_quotient_add_finrank
    change fee c (b i)+finrank F (space c (b i))=finrank F (PackingReduction.V 40) at d
    omega
  have size : finrank F W=8 := by
    change finrank F (multiples 65 p)=8
    rw [DivisorAmbient.rank _ (by omega),wp]
  have bound := ShortenedDual.obstruction E W B size remain cuts pairs f
  rw [Fintype.card_coe] at bound
  change (classSet c I 3).card≤3 at bound
  omega

end
end CubicDualObstruction

namespace Width66
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37
open BoundaryBlocks BoundaryCuts

theorem boundary : Hyp 40 65 where
  line := by decide
  minimal d p := by have h := Width64.bound d 40 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<39
    · exact Width64.boundary.earlier k d early p
    · have eq : k=39 := by omega
      subst k
      have floor := (Width64.exact39 d).1 p
      omega

theorem absent40 : ¬Pack 40 66 := by
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=40) (n:=65) h
  obtain ⟨I,many⟩ := UndecicSlots.account boundary (by decide) (by decide) id
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits boundary (by decide) I
  obtain ⟨bc,qc,sc⟩ := Census40.restrict boundary I cubes quints slots many
  exact CubicDualObstruction.no_profile boundary I bc qc sc

theorem exact40 (d : ℕ) : Pack 40 d ↔ 67≤d := by
  constructor
  · intro p
    by_contra! fail
    exact absent40 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 40 (by decide) (by decide)
    have p : Pack 40 67 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,40≤k → Pack k d → 7*k≤4*d+15 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width64.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+16 := by omega
    by_cases low : k≤43
    · have endpoint : k=40 ∧ d=66 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent40 p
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
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

theorem lower64 {d : ℕ} (p : Pack 64 d) : 109≤d := by
  have h := bound d 64 (by decide) p
  omega

end
end Width66

namespace ExactThrough40
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤40) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  by_cases old : k≤39
  · exact ExactThrough39.optimal_width lo old
  · have eq : k=40 := by omega
    subst k
    exact Width66.exact40 d
end ExactThrough40

#print axioms UndecicCapacity.no_eleven
#print axioms Width66.absent40
#print axioms ExactThrough40.optimal_width
#print axioms Width66.bound
#print axioms Width66.lower64

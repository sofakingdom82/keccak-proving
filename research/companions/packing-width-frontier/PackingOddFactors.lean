/-
The clean critical residues through degree 21.
sofakingdom82 with Codex, December 2026.
-/

import PackingCriticalFrames
import EvenDegreeScalar
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

namespace EvenModulus
noncomputable section
open Polynomial Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev P := Polynomial F

def HasRoot (h : P) := ∃ t : AdjoinRoot h,t*t+t+1=0

theorem trivial_root {h : P} (unit : IsUnit h) : HasRoot h := by
  refine ⟨0,?_⟩
  rw [zero_mul,zero_add,zero_add]
  exact (map_one (AdjoinRoot.mk h)).symm.trans (AdjoinRoot.mk_eq_zero.mpr (isUnit_iff_dvd_one.mp unit))

theorem combine {g h : P} (apart : IsCoprime g h) (left : HasRoot g) (right : HasRoot h) :
    HasRoot (g*h) := by
  obtain ⟨s,hs⟩ := left
  obtain ⟨t,ht⟩ := right
  let crt := QuadraticSeptic.crt g h apart
  refine ⟨crt.symm (s,t),?_⟩
  apply crt.injective
  rw [map_add,map_add,map_mul,crt.apply_symm_apply,map_one,map_zero]
  exact Prod.ext hs ht

theorem root (h : P) (nz : h≠0) (even : ∀ q : P,q∣h → Irreducible q → q.natDegree%2=0) : HasRoot h := by
  revert nz even
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P:=fun b : P => b≠0 → (∀ q : P,q∣b → Irreducible q → q.natDegree%2=0) → HasRoot b) h ?_ ?_ ?_ ?_
  · exact fun impossible => (impossible rfl).elim
  · intro u unit _ _; exact trivial_root unit
  · intro q n prime _ all
    cases n with
    | zero => rw [pow_zero]; exact trivial_root isUnit_one
    | succ n =>
      have dv : q∣q^(n+1) := ⟨q^n,by rw [pow_succ,mul_comm]⟩
      have degree := all q dv prime.irreducible
      exact EvenDegreeScalar.power_root prime.irreducible (show q.natDegree=2*(q.natDegree/2) by omega) _
  · intro a b rel ha hb nonzero small
    exact combine rel.isCoprime
      (ha (left_ne_zero_of_mul nonzero) (fun q dvd => small q (dvd.trans (dvd_mul_right ..))))
      (hb (right_ne_zero_of_mul nonzero) (fun q dvd => small q (dvd.trans (dvd_mul_left ..))))

theorem bound {k : ℕ} {h : P} (mh : h.Monic) (even : ∀ q : P,q∣h → Irreducible q → q.natDegree%2=0)
    (p : NonicResidual.Residue k h) : 2*k≤h.natDegree := by
  obtain ⟨E,D,law⟩ := p
  letI : FiniteDimensional F (AdjoinRoot h) := mh.finite_adjoinRoot
  obtain ⟨t,ht⟩ := root h mh.ne_zero even
  have pp : PackA k (AdjoinRoot h) := by
    refine ⟨(AdjoinRoot.mkₐ h).toLinearMap.comp E,D.comp (AdjoinRoot.modByMonicHom mh),?_⟩
    intro x y
    change D (AdjoinRoot.modByMonicHom mh (AdjoinRoot.mk h (E x)*AdjoinRoot.mk h (E y)))=_
    rw [←map_mul,AdjoinRoot.modByMonicHom_mk,law]
  exact (QuadraticScalar.bound t ht pp).trans_eq finrank_quotient_span_eq_natDegree

#print axioms bound
end
end EvenModulus

namespace FieldProductColumns
noncomputable section
open Module LinearMap OddAlgebraRelations

/-- In one field at most two columns can have values distinct from both zero
and the distinguished value. The assertion counts columns, including repeats. -/
theorem exceptional_count {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [DecidableEq K] (u : Fin k→K) (a : Fin k)
    (rel : Relation u a) :
    ((Finset.univ : Finset (Fin k)).filter fun i => u i≠0 ∧ u i≠u a).card≤2 := by
  classical
  let B := (Finset.univ : Finset (Fin k)).filter fun i => u i≠0 ∧ u i≠u a
  by_cases inhabited : B.Nonempty
  · obtain ⟨i,hi⟩ := inhabited
    have h (t) (ht : t∈B) := (Finset.mem_filter.mp ht).2
    have one : (B.erase i).card≤1 := by
      apply Finset.card_le_one.mpr
      intro j hj t ht
      by_contra ne
      have ji := Finset.mem_erase.mp hj
      have ti := Finset.mem_erase.mp ht
      have x := exceptional rel (h i hi).1 (h i hi).2 (Ne.symm ji.1) (h j ji.2).1 (h j ji.2).2
      have y := exceptional rel (h i hi).1 (h i hi).2 (Ne.symm ti.1) (h t ti.2).1 (h t ti.2).2
      have equal := mul_left_cancel₀ (sub_ne_zero.mpr (h i hi).2) (x.trans y.symm)
      have pair := exceptional rel (h j ji.2).1 (h j ji.2).2 ne (h t ti.2).1 (h t ti.2).2
      rw [←equal,sub_mul] at pair
      have charTwo : (2:K)=0 := by
        calc (2:K) = algebraMap F K (1+1) := by rw [map_add,map_one]; ring
             _ = 0 := by rw [show (1:F)+1=0 by decide,map_zero]
      have twice : u j*u j=0 := by
        calc u j*u j = u a*u j+u a*u j := by linear_combination pair
             _ = 0 := by rw [←two_mul,charTwo,zero_mul]
      exact (h j ji.2).1 (mul_self_eq_zero.mp twice)
    rw [Finset.card_erase_of_mem hi] at one
    change B.card≤2; omega
  · change B.card≤2
    rw [Finset.not_nonempty_iff_eq_empty.mp inhabited,Finset.card_empty]; omega

/-- A critical packing in a product of s fields with a cancellable basis
column has at most 2s+1 channels. -/
theorem bound {k : ℕ} {ι : Type} [Fintype ι] {K : ι→Type} [∀ l,Field (K l)]
    [∀ l,Algebra F (K l)] [∀ l,FiniteDimensional F (K l)]
    (E : V k→ₗ[F] (∀ l,K l)) (D : (∀ l,K l)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y) (dim : finrank F (∀ l,K l)+1=2*k)
    (a : Fin k) (anchor : ∀ l,E (unit a) l≠0) : k≤2*Fintype.card ι+1 := by
  classical
  let u (i : Fin k) := E (unit i)
  have canc : Function.Injective (fun z : (∀ l,K l) => u a*z) := by
    intro x y h; funext l; exact mul_left_cancel₀ (anchor l) (congrFun h l)
  have rel := relation dim E D law a canc
  let B (l : ι) := (Finset.univ : Finset (Fin k)).filter fun i => u i l≠0 ∧ u i l≠u a l
  have local_bound (l : ι) : (B l).card≤2 := by
    apply exceptional_count (fun i => u i l) a
    intro i j ne
    rcases rel i j ne with h|h|h|h
    · exact Or.inl (congrFun h l)
    · exact Or.inr (Or.inl (congrFun h l))
    · exact Or.inr (Or.inr (Or.inl (congrFun h l)))
    · exact Or.inr (Or.inr (Or.inr (congrFun h l)))
  have cover : Finset.univ.erase a⊆Finset.univ.biUnion B := by
    intro i hi
    have ia := (Finset.mem_erase.mp hi).1
    by_contra absent
    have square : u i*u i=u a*u i := by
      funext l
      have miss : i∉B l := fun h => absent (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,h⟩)
      have val : u i l=0 ∨ u i l=u a l := by by_contra! h; exact miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      change u i l*u i l=u a l*u i l
      rcases val with h|h <;> simp [h]
    have h := congrFun (congrArg D square) i
    change D (E (unit i)*E (unit i)) i=D (E (unit a)*E (unit i)) i at h
    simp [law,unit,Ne.symm ia] at h
  have cap := (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
  have num : (∑ l,(B l).card)≤∑ _l : ι,2 := Finset.sum_le_sum (fun l _ => local_bound l)
  rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ] at cap
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at num cap
  omega
#print axioms bound
end
end FieldProductColumns

namespace ZeroComponents
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k n : ℕ} {A R : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]

/-- A column invertible on A and zero on R puts a joint upper bound on the
encoder and decoder ranks carried by A. -/
theorem ranks (P : V k→ₗ[F] A) (E : V k→ₗ[F] R) (L : A→ₗ[F] V k) (D : R→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+D (E x*E y)=x*y)
    (a : Fin k) (zero : E (unit a)=0)
    (cancel : Function.Injective (fun z : A => P (unit a)*z)) :
    finrank F (range P)+finrank F (range L)≤finrank F A+1 := by
  let S := range P
  let mult := (Algebra.lmul F A (P (unit a))).comp S.subtype
  let M := L.comp mult
  let line := (LinearMap.id : F→ₗ[F] F).smulRight (unit a)
  have inc : range M≤range line := by
    rintro _ ⟨⟨_,x,rfl⟩,rfl⟩
    refine ⟨x a,?_⟩
    change x a • unit a=L (P (unit a)*P x)
    have recovery := law (unit a) x
    rw [zero,zero_mul,map_zero,add_zero] at recovery
    rw [recovery]
    funext i
    by_cases ai : a=i
    · subst i; simp [unit]
    · simp [unit,ai]
  have line_size := LinearMap.finrank_range_le line
  rw [finrank_self] at line_size
  have one := (Submodule.finrank_mono inc).trans line_size
  let into := (mult.comp (ker M).subtype).codRestrict (ker L) (fun x => x.property)
  have inj : Function.Injective into := by
    intro x y h
    exact Subtype.ext (Subtype.ext (cancel (congrArg Subtype.val h)))
  have ker_le := LinearMap.finrank_le_finrank_of_injective inj
  have hM := M.finrank_range_add_finrank_ker
  have hL := L.finrank_range_add_finrank_ker
  change finrank F (range M)+finrank F (ker M)=finrank F (range P) at hM
  omega

/-- At the critical dimension the components on which a column vanishes
must themselves be able to pack at least half their total dimension, rounded up. -/
theorem pack_zero_part (P : V k→ₗ[F] A) (E : V k→ₗ[F] R) (L : A→ₗ[F] V k) (D : R→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+D (E x*E y)=x*y)
    (a : Fin k) (zero : E (unit a)=0)
    (cancel : Function.Injective (fun z : A => P (unit a)*z))
    (critical : finrank F A+finrank F R+1=2*k) (required : 2*n<finrank F R) :
    PackA (n+1) R := by
  by_contra cap
  have bounds := FactorRankBounds.bounds P E L D law cap
  have sum := ranks P E L D law a zero cancel
  omega

#print axioms pack_zero_part
end
end ZeroComponents

namespace TripleSepticLimit
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev I := Fin 3
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
variable {k : ℕ} (E : V k→ₗ[F] (∀ j,K j)) (D : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y)

include law in
theorem missing (a : Fin k) (j : I) (zero : E (unit a) j=0)
    (live : ∀ i,i≠j → E (unit a) i≠0) (dim : ∀ i,finrank F (K i)=7) (nk : k=11) :
    PackA 4 (K j) := by
  classical
  let A := (i : {i : I // i≠j})→K i.val
  let P : V k→ₗ[F] A := LinearMap.pi fun i => (LinearMap.proj i.val).comp E
  let R := (LinearMap.proj j).comp E
  let lift : A→ₗ[F] (∀ i,K i) := LinearMap.pi fun i => if h : i=j then 0 else LinearMap.proj (⟨i,h⟩ : {l : I // l≠j})
  let sing := LinearMap.single F K j
  let L := D.comp lift
  let M := D.comp sing
  have recover (x y : V k) : L (P x*P y)+M (R x*R y)=x*y := by
    change D (lift (P x*P y))+D (sing (R x*R y))=_
    rw [←map_add,←law]
    congr 1
    funext i
    by_cases ij : i=j
    · subst i; simp [lift,sing,R]
    · simp [lift,sing,P,Pi.single_eq_of_ne ij,ij,Pi.mul_apply]
      rfl
  have canc : Function.Injective (fun z : A => P (unit a)*z) := by
    intro x y h; funext i; exact mul_left_cancel₀ (live i.val i.property) (congrFun h i)
  have m : finrank F A=14 := by
    change finrank F ((i : {i : I // i≠j})→K i.val)=14
    rw [finrank_pi_fintype]
    simp [dim,Fintype.card_subtype_compl]
  exact ZeroComponents.pack_zero_part P R L M recover a zero canc (by rw [m,dim,nk]) (by rw [dim]; decide)

theorem exclude (dim : ∀ j,finrank F (K j)=7) (cap : ∀ j,¬PackA 4 (K j)) : ¬PackA 11 (∀ j,K j) := by
  classical
  rintro ⟨E,D,law⟩
  have size : finrank F (∀ j,K j)+1=2*11 := by rw [finrank_pi_fintype]; simp [dim]
  have pure (a : Fin 11) : ∃ j : I,∀ i,i≠j → E (unit a) i=0 := by
    let B := (Finset.univ : Finset I).filter fun i => E (unit a) i≠0
    have no_full : ¬∀ i,E (unit a) i≠0 := by
      intro all
      have h := FieldProductColumns.bound E D law size a all
      simp [I] at h
    obtain ⟨j,z⟩ := not_forall.mp no_full
    have zero : E (unit a) j=0 := not_not.mp z
    have one : B.card≤1 := by
      by_contra! many
      have sub : B⊆Finset.univ.erase j := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp hi).2 (e ▸ zero),Finset.mem_univ _⟩
      have equal := Finset.eq_of_subset_of_card_le sub (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]; omega)
      apply cap j
      apply missing E D law a j zero _ dim rfl
      intro i ij
      have hit : i∈B := equal ▸ Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp hit).2
    by_cases any : B.Nonempty
    · obtain ⟨i,hi⟩ := any
      refine ⟨i,fun t ti => ?_⟩
      by_contra nz
      exact ti ((Finset.card_le_one.mp one) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩) _ hi)
    · exact ⟨0,fun t _ => by by_contra nz; exact any ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩⟩
  choose pick only using pure
  have price (j : I) : (Finset.univ.filter fun i => pick i=j).card≤3 := by
    let S := CoordinatePartition.space (fun i => pick i=j)
    by_contra! many
    apply cap j
    let L := (LinearMap.proj j).comp E
    apply from_subspace S (L.comp S.subtype) (D.comp (LinearMap.single F K j)) _ (by
      rw [ResidualCoordinates.dim]; omega)
    intro x y
    have empty (l : I) (lj : l≠j) : E x.val l=0 := by
      apply CoordinatePartition.from_units (fun i => pick i=j) ((LinearMap.proj l).comp E) _ x.val x.property
      intro i hi; exact only i l (hi ▸ lj)
    change D (Pi.single j (L x.val*L y.val))=_
    rw [←law]
    congr 1
    funext i
    by_cases ij : i=j
    · subst i; simp [L]
    · simp [Pi.single_eq_of_ne ij,Pi.mul_apply,empty i ij]
  have count := Finset.sum_card_fiberwise_eq_card_filter (s:=Finset.univ) (t:=(Finset.univ : Finset I)) (g:=pick)
  have upper := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => price j)
  simp at count upper
  omega
#print axioms exclude
end
end TripleSepticLimit

namespace ThreeSeptics
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37

private def three (q : Fin 3→P) : ((i : Fin 3)→AdjoinRoot (q i)) ≃+*
    (AdjoinRoot (q 0)×AdjoinRoot (q 1))×AdjoinRoot (q 2) where
  toFun x := ((x 0,x 1),x 2)
  invFun y := Fin.cons y.1.1 (Fin.cons y.1.2 (Fin.cons y.2 (fun i => i.elim0)))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem repeated {g h : P} (ig : Irreducible g) (ih : Irreducible h)
    (dg : g.natDegree=7) (dh : h.natDegree=7) (p : NonicResidual.Residue 11 (g^2*h)) : False := by
  have child := SquareResidueDescent.descend (monic₂ ig.ne_zero) (monic₂ ih.ne_zero)
    (by omega : 4≤11-g.natDegree) p
  have bound := Width53.field (by decide : 4≤4) ih child
  omega

private theorem cop {g h : P} (ig : Irreducible g) (ih : Irreducible h)
    (eq : g.natDegree=h.natDegree) (ne : g≠h) : IsCoprime g h := by
  apply IsCoprime.symm
  apply ih.coprime_iff_not_dvd.mpr
  intro dv
  exact ne (eq_of_monic_of_dvd_of_natDegree_le (monic₂ ih.ne_zero) (monic₂ ig.ne_zero) dv (by omega))

theorem exclude {a b c : P} (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c)
    (da : a.natDegree=7) (db : b.natDegree=7) (dc : c.natDegree=7) :
    ¬NonicResidual.Residue 11 (a*b*c) := by
  intro p
  by_cases ab : a=b
  · subst b; exact repeated ia ic da dc (by simpa only [pow_two] using p)
  by_cases ac : a=c
  · subst c; exact repeated ia ib da db (by rwa [show a^2*b=a*b*a by ring])
  by_cases bc : b=c
  · subst c; exact repeated ib ia db da (by rwa [show b^2*a=a*b*b by ring])
  let q : Fin 3→P := ![a,b,c]
  have irr (i : Fin 3) : Irreducible (q i) := by fin_cases i <;> first | exact ia | exact ib | exact ic
  have deg (i : Fin 3) : (q i).natDegree=7 := by fin_cases i <;> first | exact da | exact db | exact dc
  letI (i : Fin 3) : Fact (Irreducible (q i)) := ⟨irr i⟩
  letI (i : Fin 3) : FiniteDimensional F (AdjoinRoot (q i)) := (monic₂ (irr i).ne_zero).finite_adjoinRoot
  have dims (i : Fin 3) : finrank F (AdjoinRoot (q i))=7 := finrank_quotient_span_eq_natDegree.trans (deg i)
  apply TripleSepticLimit.exclude dims (fun i packed => ?_) 
  · have split := FieldLocalCapacity.transport (a*b) c ((monic₂ ia.ne_zero).mul (monic₂ ib.ne_zero)) (monic₂ ic.ne_zero)
      ((cop ia ic (by omega) ac).mul_left (cop ib ic (by omega) bc)) p
    let t := (QuadraticSeptic.crt a b (cop ia ib (by omega) ab)).prodCongr (RingEquiv.refl (AdjoinRoot c))
    exact ExceptionalResidues.via_equiv (three q).symm (ExceptionalResidues.via_equiv t split)
  · have lower := FieldLocalCapacity.residue_field (q i) (monic₂ (irr i).ne_zero) (by decide : 4≤4) packed
    have d := deg i
    omega

#print axioms exclude
end
end ThreeSeptics

namespace CleanOddShapes
noncomputable section
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar Packing37 NonicFactors

def EvenFactors (h : P) := ∀ q : P,q∣h → Irreducible q → q.natDegree%2=0

/-- A clean odd polynomial through degree 21 either has one odd prime
occurrence or splits completely into three degree-seven factors. -/
theorem split {g : P} (nz : g≠0) (clean : NoOdd g) (odd : g.natDegree%2=1)
    (limit : g.natDegree≤21) :
    (∃ h c : P,g=h*c ∧ h≠0 ∧ EvenFactors h ∧ Irreducible c ∧ 7≤c.natDegree ∧ c.natDegree%2=1) ∨
    (∃ a b c : P,g=a*b*c ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7) := by
  classical
  obtain ⟨c,cd,ic,oc⟩ := OddResidualFactor.odd_prime _ g rfl odd
  have nc := clean c cd
  obtain ⟨h,eq⟩ := cd
  have hn := right_ne_zero_of_mul (eq ▸ nz : c*h≠0)
  have ds := congrArg natDegree eq
  rw [natDegree_mul ic.ne_zero hn] at ds
  by_cases even : EvenFactors h
  · exact Or.inl ⟨h,c,eq.trans (mul_comm ..),hn,even,ic,by omega,oc⟩
  unfold EvenFactors at even
  push_neg at even
  obtain ⟨b,bd,ib,ob⟩ := even
  have hd : h∣g := ⟨c,eq.trans (mul_comm ..)⟩
  have nb := clean b (bd.trans hd)
  obtain ⟨t,et⟩ := bd
  have tn := right_ne_zero_of_mul (et ▸ hn : b*t≠0)
  have ts := congrArg natDegree et
  rw [natDegree_mul ib.ne_zero tn] at ts
  obtain ⟨a,ad,ia,oa⟩ := OddResidualFactor.odd_prime _ t rfl (by omega)
  have td : t∣h := ⟨b,et.trans (mul_comm ..)⟩
  have na := clean a (ad.trans (td.trans hd))
  have le := natDegree_le_of_dvd ad tn
  have same : t=a := eq_of_monic_of_dvd_of_natDegree_le (monic₂ ia.ne_zero) (monic₂ tn) ad (by omega)
  exact Or.inr ⟨a,b,c,by rw [eq,et,same]; ring,ia,ib,ic,by omega,by omega,by omega⟩

#print axioms split
end
end CleanOddShapes

namespace CleanLocalCapacity
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem mixed {k : ℕ} {h c : P} (hn : h≠0) (even : CleanOddShapes.EvenFactors h)
    (ic : Irreducible c) (odd : c.natDegree%2=1) (big : 7≤c.natDegree) (small : c.natDegree≤21)
    (pack : NonicResidual.Residue k (h*c)) : 2*k≤(h*c).natDegree := by
  let mh := monic₂ hn
  let mc := monic₂ ic.ne_zero
  letI : Fact (Irreducible c) := ⟨ic⟩
  letI : FiniteDimensional F (AdjoinRoot c) := mc.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot h) := mh.finite_adjoinRoot
  have cop : IsCoprime h c := ic.coprime_iff_not_dvd.mpr (fun dv => by have := even c dv ic; omega) |>.symm
  have split := FieldLocalCapacity.transport h c mh mc cop pack
  obtain ⟨t,root⟩ := EvenModulus.root h hn even
  have deg : finrank F (AdjoinRoot c)=c.natDegree := finrank_quotient_span_eq_natDegree
  have size : finrank F (AdjoinRoot h)=h.natDegree := finrank_quotient_span_eq_natDegree
  have forbidden (W : NormReadKernels.Frame k (AdjoinRoot c)) (full : finrank F W.W=finrank F (AdjoinRoot c)+1) : False := by
    have choice : c.natDegree=7 ∨ c.natDegree=9 ∨ c.natDegree=11 ∨ c.natDegree=13 ∨
        c.natDegree=15 ∨ c.natDegree=17 ∨ c.natDegree=19 ∨ c.natDegree=21 := by omega
    by_cases composite : c.natDegree=9 ∨ c.natDegree=15 ∨ c.natDegree=21
    · exact CompositeNormDescent.small W (by rwa [deg]) full
    · have prime : (finrank F (AdjoinRoot c)).Prime := by
        rw [deg]
        rcases choice with e|e|e|e|e|e|e|e <;> first | omega | rw [e]; decide
      exact PrimeNormDescent.frame W (m:=(c.natDegree-3)/2) (deg.trans (by omega)) (by omega) prime full
  have bound := PrimeNormDescent.by_frame t root (by rwa [deg]) forbidden split
  rw [size,deg] at bound
  rwa [natDegree_mul hn ic.ne_zero]

theorem exclude (z : Divisor) (k : ℕ) (clean : Clear z) (small : wt z≤21)
    (critical : wt z+1=2*k) : ¬NonicResidual.Residue k z.p := by
  intro pack
  obtain ⟨weight,no⟩ := NonicFactors.clean clean
  rcases CleanOddShapes.split z.nz no (by omega) (by omega) with
    ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨a,b,c,eq,ia,ib,ic,da,db,dc⟩
  · have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    have limit := mixed hn even ic odd big (by omega) pack
    rw [←eq] at limit
    omega
  · have ds := congrArg natDegree eq
    rw [natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    have exactK : k=11 := by omega
    subst k
    rw [eq] at pack
    exact ThreeSeptics.exclude ia ib ic da db dc pack

#print axioms exclude
end
end CleanLocalCapacity

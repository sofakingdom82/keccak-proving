/-
Local capacity at degree 23 and the ten-quintic obstruction.
sofakingdom82 with Codex, December 2026.
-/

import PackingOddFactors

namespace ThreeOddFields
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
abbrev I := Fin 3
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
variable {k : ℕ} (E : V k→ₗ[F] (∀ j,K j)) (D : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y)

include law in
theorem missing (a : Fin k) (j : I) (zero : E (unit a) j=0)
    (live : ∀ i,i≠j → E (unit a) i≠0) (size : finrank F (∀ i,K i)+1=2*k)
    (n : ℕ) (small : 2*n<finrank F (K j)) : PackA (n+1) (K j) := by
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
  have exactDim : finrank F A+finrank F (K j)=finrank F (∀ i,K i) := by
    change finrank F ((i : {i : I // i≠j})→K i.val)+_=_
    rw [finrank_pi_fintype,finrank_pi_fintype]
    rw [←Finset.subtype_univ (fun i : I => i≠j),Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun i : I => i≠j) (fun i : I => finrank F (K i))]
    simp only [ne_eq,Finset.filter_ne']
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  exact ZeroComponents.pack_zero_part P R L M recover a zero canc (by omega) small

theorem exclude (b : I→ℕ) (dim : ∀ j,finrank F (K j)=2*b j+1)
    (cap : ∀ j,¬PackA (b j+1) (K j)) (large : 7<k)
    (critical : (∑ i,b i)+2=k) : ¬PackA k (∀ j,K j) := by
  classical
  rintro ⟨E,D,law⟩
  have size : finrank F (∀ j,K j)+1=2*k := by
    rw [finrank_pi_fintype]
    simp only [dim,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  have pure (a : Fin k) : ∃ j : I,∀ i,i≠j → E (unit a) i=0 := by
    let B := (Finset.univ : Finset I).filter fun i => E (unit a) i≠0
    have no_full : ¬∀ i,E (unit a) i≠0 := by
      intro all
      have h := FieldProductColumns.bound E D law size a all
      simp [I] at h
      omega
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
      apply missing E D law a j zero _ size (b j) (by rw [dim]; omega)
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
  have price (j : I) : (Finset.univ.filter fun i => pick i=j).card≤b j := by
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
  simp at count
  omega
#print axioms exclude
end
end ThreeOddFields

namespace TripleOddLocal
noncomputable section
open Module LinearMap Polynomial OddAlgebraRelations LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37
open NonicResidual (Residue)

private theorem repeated {k : ℕ} {g h : P} (mg : g.Monic) (mh : h.Monic) (ih : Irreducible h)
    (big : 7≤h.natDegree) (p : Residue k (g^2*h)) : 2*k≤(g^2*h).natDegree := by
  rw [natDegree_mul (mg.pow 2).ne_zero mh.ne_zero,natDegree_pow]
  by_contra! excess
  let r := k-g.natDegree
  have large : 4≤r := by dsimp [r]; omega
  have child := SquareResidueDescent.descend mg mh (le_refl r) p
  have gap := Width53.field large ih child
  dsimp [r] at gap; omega

private theorem cop {g h : P} (mg : g.Monic) (mh : h.Monic) (ig : Irreducible g) (ih : Irreducible h)
    (ne : g≠h) : IsCoprime g h := by
  apply IsCoprime.symm
  apply ih.coprime_iff_not_dvd.mpr
  intro dv
  have assoc := ih.associated_of_dvd ig dv
  exact ne (Polynomial.eq_of_monic_of_associated mg mh assoc.symm)

private def three (q : Fin 3→P) : ((i : Fin 3)→AdjoinRoot (q i)) ≃+*
    (AdjoinRoot (q 0)×AdjoinRoot (q 1))×AdjoinRoot (q 2) where
  toFun x := ((x 0,x 1),x 2)
  invFun y := Fin.cons y.1.1 (Fin.cons y.1.2 (Fin.cons y.2 (fun i => i.elim0)))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem result (k r s t : ℕ) (a b c : P) (ma : a.Monic) (mb : b.Monic) (mc : c.Monic)
    (ia : Irreducible a) (ib : Irreducible b) (ic : Irreducible c)
    (da : a.natDegree=2*r+1) (db : b.natDegree=2*s+1) (dc : c.natDegree=2*t+1)
    (ra : 3≤r) (sb : 3≤s) (tc : 3≤t) (p : Residue k (a*b*c)) : k≤r+s+t+1 := by
  have degree : (a*b*c).natDegree=2*(r+s+t+1)+1 := by
    rw [natDegree_mul (ma.mul mb).ne_zero mc.ne_zero,natDegree_mul ma.ne_zero mb.ne_zero]; omega
  by_cases ab : a=b
  · subst b
    have h := repeated ma mc ic (by omega) (show Residue k (a^2*c) from by simpa only [pow_two] using p)
    rw [pow_two] at h; omega
  by_cases ac : a=c
  · subst c
    have e : a^2*b=a*b*a := by ring
    have h := repeated ma mb ib (by omega) (show Residue k (a^2*b) from e ▸ p)
    rw [e] at h; omega
  by_cases bc : b=c
  · subst c
    have e : b^2*a=a*b*b := by ring
    have h := repeated mb ma ia (by omega) (show Residue k (b^2*a) from e ▸ p)
    rw [e] at h; omega
  let q : Fin 3→P := ![a,b,c]
  let budget : Fin 3→ℕ := ![r,s,t]
  have ir (i : Fin 3) : Irreducible (q i) := by fin_cases i <;> first | exact ia | exact ib | exact ic
  have mo (i : Fin 3) : (q i).Monic := by fin_cases i <;> first | exact ma | exact mb | exact mc
  have dim (i : Fin 3) : (q i).natDegree=2*budget i+1 := by fin_cases i <;> first | exact da | exact db | exact dc
  have high (i : Fin 3) : 3≤budget i := by fin_cases i <;> first | exact ra | exact sb | exact tc
  letI (i : Fin 3) : Fact (Irreducible (q i)) := ⟨ir i⟩
  letI (i : Fin 3) : FiniteDimensional Apolar.F (AdjoinRoot (q i)) := (mo i).finite_adjoinRoot
  let n := r+s+t+2
  have sum : (∑ i,budget i)+2=n := by simp [budget,n,Fin.sum_univ_succ]; omega
  have fieldCap (i : Fin 3) : ¬PackA (budget i+1) (AdjoinRoot (q i)) := by
    intro h
    have hi := high i
    have low := FieldLocalCapacity.residue_field (q i) (mo i) (by omega : 4≤budget i+1) h
    rw [dim] at low; omega
  by_contra! excess
  apply ThreeOddFields.exclude (K:=fun i => AdjoinRoot (q i)) budget
    (fun i => finrank_quotient_span_eq_natDegree.trans (dim i)) fieldCap (by omega : 7<n) sum
  have split := FieldLocalCapacity.transport (a*b) c (ma.mul mb) mc
    ((cop ma mc ia ic ac).mul_left (cop mb mc ib ic bc)) p
  let first := (QuadraticSeptic.crt a b (cop ma mb ia ib ab)).prodCongr (RingEquiv.refl (AdjoinRoot c))
  obtain ⟨E,D,law⟩ := ExceptionalResidues.via_equiv (three q).symm (ExceptionalResidues.via_equiv first split)
  let S := (⊤ : Submodule Apolar.F (PackingReduction.V k))
  exact from_subspace S (E.comp S.subtype) D (fun x y => law x.val y.val) (by
    rw [show S=⊤ from rfl,finrank_top,finrank_fin_fun]; omega)

end
end TripleOddLocal

#print axioms TripleOddLocal.result

namespace CleanTwentyThree
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- An odd clean binary polynomial through degree 23 with no quadratic divisor has either
one odd factor or three odd factors and no cofactor. Multiplicities are allowed. -/
theorem split {g : P} (nz : g≠0) (clean : NoOdd g) (odd : g.natDegree%2=1)
    (limit : g.natDegree≤23) (no2 : ∀ s : P,s∣g → s.natDegree≠2) :
    (∃ h c : P,g=h*c ∧ h≠0 ∧ CleanOddShapes.EvenFactors h ∧ Irreducible c ∧ 7≤c.natDegree ∧ c.natDegree%2=1) ∨
    (∃ a b c : P,g=a*b*c ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧ 7≤c.natDegree ∧ c.natDegree%2=1) := by
  classical
  obtain ⟨c,cd,ic,oc⟩ := OddResidualFactor.odd_prime _ g rfl odd
  have nc := clean c cd
  obtain ⟨h,eq⟩ := cd
  have hn := right_ne_zero_of_mul (eq ▸ nz : c*h≠0)
  have ds := congrArg natDegree eq
  rw [natDegree_mul ic.ne_zero hn] at ds
  by_cases even : CleanOddShapes.EvenFactors h
  · exact Or.inl ⟨h,c,eq.trans (mul_comm ..),hn,even,ic,by omega,oc⟩
  unfold CleanOddShapes.EvenFactors at even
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
  obtain ⟨v,ev⟩ := ad
  have vn := right_ne_zero_of_mul (ev ▸ tn : a*v≠0)
  have dv := congrArg natDegree ev
  rw [natDegree_mul ia.ne_zero vn] at dv
  have vg : v∣g := (show v∣t from ⟨a,ev.trans (mul_comm ..)⟩).trans (td.trans hd)
  have neither := clean v vg
  have no := no2 v vg
  have one := eq_one_of_monic_natDegree_zero (monic₂ vn) (by omega)
  have same : t=a := by simpa only [one,mul_one] using ev
  exact Or.inr ⟨a,b,c,by rw [eq,et,same]; ring,ia,ib,ic,by omega,oa,by omega,by omega,by omega,oc⟩

theorem exclude (z : Divisor) (k : ℕ) (clear : Clear z) (weight : wt z=23)
    (no2 : ∀ s : P,s∣z.p → s.natDegree≠2) (crit : 2*k=24) : ¬NonicResidual.Residue k z.p := by
  intro pack
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  rcases split z.nz clean (by omega) (by omega) no2 with
    ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨a,b,c,eq,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
  · have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    by_cases low : c.natDegree≤21
    · have bound := CleanLocalCapacity.mixed hn even ic odd big low pack
      rw [←eq] at bound; omega
    · have d : c.natDegree=23 := by omega
      have unit := eq_one_of_monic_natDegree_zero (monic₂ hn) (by omega)
      rw [unit,one_mul] at pack
      have bound := Width53.field (by omega : 4≤k) ic pack
      omega
  · rw [eq] at pack
    have bound := TripleOddLocal.result
      k (a.natDegree/2) (b.natDegree/2) (c.natDegree/2) a b c
      (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) (monic₂ ic.ne_zero) ia ib ic
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pack
    have ds := congrArg natDegree eq
    rw [natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    omega

#print axioms exclude
end
end CleanTwentyThree

namespace TenQuintics23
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

theorem free_quadratic (hyp : Hyp k n) (limit : k≤61) (I : Finset (BoundaryBlocks.Block c))
    (ten : (classSet c I 5).card=10) (b : BoundaryBlocks.Block c) (degree : wt b.val≠5) : ¬Q.p∣b.val.p := by
  classical
  intro divides
  have degQ : 2≤Q.p.natDegree := by
    apply le_natDegree_of_ne_zero
    change (val quadratic).coeff 2≠0
    rw [coeff_val]
    decide
  have w := wQ
  unfold wt at w
  have hit : factor Q b.val := ⟨divides,by omega⟩
  let B := classSet c I 5
  have outside : b∉B := fun h => by have wc : wt b.val=5 := (Finset.mem_filter.mp h).2; omega
  let high : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have bound := slots hyp limit (insert b B) high (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · rcases j with j|j
      · change 0<wt Q; simp
      · change 0<wt (H j); simp) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|rest
    · exact ⟨.inr (.inl ()),hit⟩
    have five : wt x.val=5 := (Finset.mem_filter.mp rest).2
    rcases high_cover x.val five with ⟨j,h⟩|⟨_,q,_⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl ()),q⟩
    · exact ⟨.inr (.inr j),h ▸ factor_self _⟩)
  rw [Finset.card_insert_of_notMem outside] at bound
  change B.card=10 at ten
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at bound
  omega

theorem cap (hyp : Hyp k n) (limit : k≤61) (id : c.bits=LinearMap.id) (I : Finset (BoundaryBlocks.Block c))
    (ten : (classSet c I 5).card=10) (b : BoundaryBlocks.Block c) (degree : wt b.val=23)
    (clear : Clear b.val) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) : J.card≤11 := by
  by_contra! many
  have pack := BoundaryReaders.residue c id b clear J use 12 (by omega)
  apply CleanTwentyThree.exclude b.val 12 clear degree _ (by decide) pack
  intro s dv ds
  have sn : s≠0 := fun eq => b.val.nz (by simpa [eq] using dv)
  have no := (NonicFactors.clean clear).2
  have irr := NonicFactors.irr sn (Or.inl ds) (fun p h => no p (h.trans dv))
  have eq := UndecicCapacity.quadratic_eq irr ds
  exact free_quadratic hyp limit I ten b (by omega) (eq ▸ dv)

#print axioms cap
end
end TenQuintics23

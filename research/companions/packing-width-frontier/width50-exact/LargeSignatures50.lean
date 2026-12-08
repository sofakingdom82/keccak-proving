import ThreeLarge50

namespace LargeSignatures50
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

/-- The three odd fields are either all septic or two septics and a nonic, in any order. -/
def Odds (a b c : P) (n : ℕ) :=
  (a.natDegree=n ∧ b.natDegree=7 ∧ c.natDegree=7) ∨
  (a.natDegree=7 ∧ b.natDegree=n ∧ c.natDegree=7) ∨
  (a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=n)

def Cofactor (v : P) (w n : ℕ) :=
  (w=31 ∧ n=7 ∧ Irreducible v ∧ v.natDegree=10) ∨
  ∃ u t : P,v=u*t ∧ Irreducible u ∧ Irreducible t ∧ u≠t ∧
    u.natDegree=w-27 ∧ ((t.natDegree=6 ∧ n=7) ∨ (t.natDegree=4 ∧ n=9))

private theorem short_degree {n : ℕ} (lo : n≠0) (hi : n≤6) (no2 : n≠2) (clean : ¬(n=1 ∨ n=3 ∨ n=5)) : n=4 ∨ n=6 := by omega

theorem classify {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=29 ∨ wt z=31)
    (with2 : wt z=29 → ∃ q : P,q∣z.p ∧ q.natDegree=2)
    (no2 : wt z=31 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c n,z.p=v*(a*b*c) ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      a≠b ∧ a≠c ∧ b≠c ∧ Odds a b c n ∧ Cofactor v (wt z) n := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have free := SquareFree50.excludes_square clear (by clear with2 no2; omega) critical pack
  obtain ⟨v,a,b,c,eq,vg,pos,ia,ib,ic,ba,oa,bb,ob,bc,oc,ab,ac,bc'⟩ :=
    ThreeLarge50.factors clear width no2 critical pack
  have vn : v≠0 := by rintro rfl; simp at pos
  have ds := congrArg natDegree eq
  rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
    natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
  have minIr (iv : Irreducible v) : 10≤v.natDegree := by
    by_contra! sm
    have cap := FourFactorResidue.bound (a:=v.natDegree/2) (b:=a.natDegree/2) (c:=b.natDegree/2) (d:=c.natDegree/2)
      iv ia ib ic (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (eq ▸ pack)
    omega
  have odds (n : ℕ) (ns : n=7 ∨ n=9) (sz : a.natDegree+b.natDegree+c.natDegree=14+n) : Odds a b c n := by
    unfold Odds; omega
  by_cases iv : Irreducible v
  · have min := minIr iv
    refine ⟨v,a,b,c,7,eq,ia,ib,ic,ab,ac,bc',odds 7 (Or.inl rfl) (by clear with2 no2; omega),?_⟩
    exact Or.inl ⟨by clear with2 no2; omega,rfl,iv,by clear with2 no2; omega⟩
  have split (u t : P) (form : v=u*t) (iu : Irreducible u) (it : Irreducible t)
      (left : u.natDegree=wt z-27) (right : t.natDegree=4 ∨ t.natDegree=6) :
      ∃ n,Odds a b c n ∧ Cofactor v (wt z) n := by
    have dv := congrArg natDegree form
    rw [natDegree_mul iu.ne_zero it.ne_zero] at dv
    have ne : u≠t := by
      rintro rfl
      apply free u (by clear with2 no2; omega)
      exact (show u^2=v by rw [form,pow_two]) ▸ vg
    rcases right with four|six
    · exact ⟨9,odds 9 (Or.inr rfl) (by clear with2 no2; omega),Or.inr ⟨u,t,form,iu,it,ne,left,Or.inr ⟨four,rfl⟩⟩⟩
    · exact ⟨7,odds 7 (Or.inl rfl) (by clear with2 no2; omega),Or.inr ⟨u,t,form,iu,it,ne,left,Or.inl ⟨six,rfl⟩⟩⟩
  suffices h : ∃ n,Odds a b c n ∧ Cofactor v (wt z) n by
    obtain ⟨n,odd,cof⟩ := h
    exact ⟨v,a,b,c,n,eq,ia,ib,ic,ab,ac,bc',odd,cof⟩
  rcases width with w|w
  · obtain ⟨q,qg,dq⟩ := with2 w
    have qn : q≠0 := by rintro rfl; simp at dq
    have iq := NonicFactors.irr qn (Or.inl dq) (fun u d => clean u (d.trans qg))
    have miss (r : P) (ir : Irreducible r) (big : 7≤r.natDegree) : ¬q∣r := by
      intro d
      have same := Polynomial.eq_of_monic_of_associated (monic₂ qn) (monic₂ ir.ne_zero) (iq.associated_of_dvd ir d)
      have dd := congrArg natDegree same
      omega
    rw [eq] at qg
    have qv : q∣v := (iq.prime.dvd_mul.mp qg).resolve_right (fun h =>
      ((iq.prime.dvd_mul.mp h).resolve_right (miss c ic bc) |> iq.prime.dvd_mul.mp).elim (miss a ia ba) (miss b ib bb))
    obtain ⟨t,form⟩ := qv
    have tn := right_ne_zero_of_mul (show q*t≠0 from form ▸ vn)
    have dv := congrArg natDegree form
    rw [natDegree_mul qn tn] at dv
    by_cases unit : t.natDegree=0
    · rw [eq_one_of_monic_natDegree_zero (monic₂ tn) unit,mul_one] at form
      exact (iv (form ▸ iq)).elim
    have td := (show t∣v from ⟨q,form.trans (mul_comm ..)⟩).trans vg
    have noq (s : P) (st : s∣t) (sd : s.natDegree=2) : False := by
      have sn : s≠0 := by rintro rfl; simp at sd
      have is' := NonicFactors.irr sn (Or.inl sd) (fun u h => clean u ((h.trans st).trans td))
      have same := (UndecicCapacity.quadratic_eq is' sd).trans (UndecicCapacity.quadratic_eq iq dq).symm
      subst s
      obtain ⟨j,hj⟩ := st
      apply free q (by clear with2 no2; omega)
      exact (show q^2∣v from ⟨j,by rw [form,hj,pow_two,mul_assoc]⟩).trans vg
    have ct := clean t td
    have nt := noq t (dvd_refl _)
    have it := ThreeLarge50.short_factor clean free td (by clear with2 no2; omega) (Or.inr ⟨by clear with2 no2; omega,noq⟩)
    have poss : t.natDegree=4 ∨ t.natDegree=6 := by
      have bound : t.natDegree≤6 := by clear with2 no2; omega
      exact short_degree unit bound nt ct
    exact split q t form iq it (by rw [w,dq]) poss
  · obtain ⟨u,t,form,up,tp⟩ := NonicFactors.split vn pos iv
    have nz : u*t≠0 := form ▸ vn
    have dv := congrArg natDegree form
    rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at dv
    have uz := (show u∣v from ⟨t,form⟩).trans vg
    have tz := (show t∣v from ⟨u,form.trans (mul_comm ..)⟩).trans vg
    have cu := clean u uz
    have ct := clean t tz
    have nu := no2 w u uz
    have nt := no2 w t tz
    have iu := ThreeLarge50.short_factor clean free uz up (Or.inr ⟨by clear with2 no2; omega,fun q d => no2 w q (d.trans uz)⟩)
    have it := ThreeLarge50.short_factor clean free tz tp (Or.inr ⟨by clear with2 no2; omega,fun q d => no2 w q (d.trans tz)⟩)
    by_cases four : u.natDegree=4
    · exact split u t form iu it (by clear with2 no2; omega) (by clear with2 no2; omega)
    · exact split t u (form.trans (mul_comm ..)) it iu (by clear with2 no2; omega) (by clear with2 no2; omega)

#print axioms classify
end
end LargeSignatures50

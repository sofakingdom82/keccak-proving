import ThreeLarge51
import DecicResidue51

namespace LargeShapes51
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

def Pair (v : P) (w : ℕ) := ∃ u t : P,v=u*t ∧ Irreducible u ∧ Irreducible t ∧ u≠t ∧
  ((w=31 ∧ u.natDegree=2) ∨ (w=33 ∧ (u.natDegree=4 ∨ u.natDegree=6))) ∧
  (t.natDegree=4 ∨ t.natDegree=6 ∨ t.natDegree=8) ∧ u.natDegree≤t.natDegree

def Triple (v : P) (w : ℕ) := ∃ u r t : P,v=u*(r*t) ∧ Irreducible u ∧ Irreducible r ∧ Irreducible t ∧
  u≠r ∧ u≠t ∧ r≠t ∧ ((w=31 ∧ u.natDegree=2) ∨ (w=33 ∧ u.natDegree=4)) ∧
  r.natDegree=4 ∧ t.natDegree=4

def EvenShape (v : P) (w : ℕ) :=
  (w=33 ∧ Irreducible v ∧ v.natDegree=12) ∨ Pair v w ∨ Triple v w

private theorem split_last {z : Divisor} {v u t : P} {w : Nat} (clean : NoOdd z.p)
    (free : ∀ q : P,0<q.natDegree → ¬q^2∣z.p) (vg : v∣z.p)
    (eq : v=u*t) (iu : Irreducible u)
    (du : (w=31 ∧ u.natDegree=2) ∨ (w=33 ∧ (u.natDegree=4 ∨ u.natDegree=6)))
    (dt : t.natDegree=4 ∨ t.natDegree=6 ∨ t.natDegree=8) (order : u.natDegree≤t.natDegree)
    (limit : u.natDegree+t.natDegree≤w-21) (no2 : ∀ q : P,q∣t → q.natDegree≠2) : EvenShape v w := by
  have tp : 0<t.natDegree := by omega
  have up : 0<u.natDegree := by omega
  have tn : t≠0 := by rintro rfl; simp at tp
  have td := (show t∣v from ⟨u,eq.trans (mul_comm ..)⟩).trans vg
  by_cases it : Irreducible t
  · have ne : u≠t := by
      rintro rfl; apply free u up
      exact (show u^2=v by rw [eq,pow_two]) ▸ vg
    exact Or.inr (Or.inl ⟨u,t,eq,iu,it,ne,du,dt,order⟩)
  obtain ⟨r,s,er,rpos,spos⟩ := NonicFactors.split tn tp it
  have nz : r*s≠0 := er ▸ tn
  have size := congrArg natDegree er
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at size
  have rt : r∣t := ⟨s,er⟩
  have st : s∣t := ⟨r,er.trans (mul_comm ..)⟩
  have cr := clean r (rt.trans td); have cs := clean s (st.trans td)
  have nr := no2 r rt; have ns := no2 s st
  have dr : r.natDegree=4 := by omega
  have ds : s.natDegree=4 := by omega
  have ir := ThreeLarge50.short_factor clean free (rt.trans td) rpos (Or.inl dr.le)
  have is' := ThreeLarge50.short_factor clean free (st.trans td) spos (Or.inl ds.le)
  have ur : u≠r := by
    rintro rfl; apply free u up; exact (show u^2∣v from ⟨s,by rw [eq,er]; ring⟩).trans vg
  have us : u≠s := by
    rintro rfl; apply free u up; exact (show u^2∣v from ⟨r,by rw [eq,er]; ring⟩).trans vg
  have rs : r≠s := by
    rintro rfl; apply free r rpos; exact (show r^2∣t from ⟨1,by rw [er,pow_two,mul_one]⟩).trans td
  exact Or.inr (Or.inr ⟨u,r,s,er ▸ eq,iu,ir,is',ur,us,rs,by omega,dr,ds⟩)

theorem classify {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=31 ∨ wt z=33)
    (with2 : wt z=31 → ∃ q : P,q∣z.p ∧ q.natDegree=2)
    (no2 : wt z=33 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      7≤a.natDegree ∧ a.natDegree%2=1 ∧ 7≤b.natDegree ∧ b.natDegree%2=1 ∧
      7≤c.natDegree ∧ c.natDegree%2=1 ∧ a≠b ∧ a≠c ∧ b≠c ∧ EvenShape v (wt z) := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  have free := SquareFree51.excludes_square clear (by clear with2 no2; omega) critical pack
  obtain ⟨v,a,b,c,eq,vg,pos,ia,ib,ic,ba,oa,bb,ob,bc,oc,ab,ac,bcn⟩ :=
    ThreeLarge51.factors clear width critical pack
  have vn : v≠0 := by rintro rfl; simp at pos
  have ds := congrArg natDegree eq
  rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
    natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
  refine ⟨v,a,b,c,eq,ia,ib,ic,ba,oa,bb,ob,bc,oc,ab,ac,bcn,?_⟩
  by_cases iv : Irreducible v
  · have minIr : 10≤v.natDegree := by
      by_contra! sm
      have cap := FourFactorResidue.bound (a:=v.natDegree/2) (b:=a.natDegree/2) (c:=b.natDegree/2) (d:=c.natDegree/2)
        iv ia ib ic (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (by clear with2 no2; omega) (eq ▸ pack)
      clear with2 no2
      omega
    by_cases ten : v.natDegree=10
    · exact (DecicResidue51.excludes iv ia ib ic ten ⟨ba,oa⟩ ⟨bb,ob⟩ ⟨bc,oc⟩ ab ac bcn (by clear with2 no2; omega) (eq ▸ pack)).elim
    exact Or.inl ⟨by clear with2 no2; omega,iv,by clear with2 no2; omega⟩
  rcases width with w|w
  · obtain ⟨q,qg,dq⟩ := with2 w
    have qn : q≠0 := by rintro rfl; simp at dq
    have iq := NonicFactors.irr qn (Or.inl dq) (fun u d => clean u (d.trans qg))
    have miss (r : P) (ir : Irreducible r) (big : 7≤r.natDegree) : ¬q∣r := by
      intro d
      have same := Polynomial.eq_of_monic_of_associated (monic₂ qn) (monic₂ ir.ne_zero) (iq.associated_of_dvd ir d)
      have dd := congrArg natDegree same
      clear with2 no2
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
    have parity : t.natDegree%2=0 := by clear with2 no2; omega
    have bound : t.natDegree≤8 := by clear with2 no2; omega
    have nd : t.natDegree≠2 := nt
    have sz : t.natDegree=4 ∨ t.natDegree=6 ∨ t.natDegree=8 := by
      clear * - parity bound nd unit
      omega
    exact split_last (w:=wt z) clean free vg form iq (Or.inl ⟨w,dq⟩) sz (by omega) (by omega) noq
  · obtain ⟨u,t,form,up,tp⟩ := NonicFactors.split vn pos iv
    have ordered (q r : P) (e : v=q*r) (qp : 0<q.natDegree) (rp : 0<r.natDegree) (ord : q.natDegree≤r.natDegree) : EvenShape v (wt z) := by
      have nz : q*r≠0 := e ▸ vn
      have dv := congrArg natDegree e
      rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at dv
      have qz := (show q∣v from ⟨r,e⟩).trans vg
      have rz := (show r∣v from ⟨q,e.trans (mul_comm ..)⟩).trans vg
      have cq := clean q qz; have cr := clean r rz
      have nq := no2 w q qz; have nr := no2 w r rz
      have dq : q.natDegree=4 ∨ q.natDegree=6 := by clear with2 no2; omega
      have ir := ThreeLarge50.short_factor clean free qz qp (Or.inr ⟨by clear with2 no2; omega,fun s sd => no2 w s (sd.trans qz)⟩)
      exact split_last (w:=wt z) clean free vg e ir (Or.inr ⟨w,dq⟩) (by clear with2 no2; omega) ord (by clear with2 no2; omega) (fun s sd => no2 w s (sd.trans rz))
    rcases le_total u.natDegree t.natDegree with h|h
    · exact ordered u t form up tp h
    · exact ordered t u (form.trans (mul_comm ..)) tp up h

#print axioms classify
end
end LargeShapes51

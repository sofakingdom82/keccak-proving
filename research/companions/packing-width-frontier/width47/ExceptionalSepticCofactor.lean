import PackingOddDegree23

namespace ExceptionalSepticCofactor
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

private theorem separate_three {g : P} (nz : g≠0) (clean : NoOdd g) (odd : g.natDegree%2=1) :
    (∃ h c : P,g=h*c ∧ h≠0 ∧ CleanOddShapes.EvenFactors h ∧ Irreducible c ∧ 7≤c.natDegree ∧ c.natDegree%2=1) ∨
    (∃ v a b c : P,g=v*(a*b*c) ∧ v∣g ∧ v≠0 ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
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

  exact Or.inr ⟨v,a,b,c,by rw [eq,et,ev]; ring,vg,vn,ia,ib,ic,by omega,oa,by omega,by omega,by omega,oc⟩

private theorem small_irreducible {g v : P} (nz : v≠0) (clean : NoOdd g) (dv : v∣g)
    (degrees : v.natDegree=2 ∨ v.natDegree=4)
    (no2 : v.natDegree=4 → ∀ q : P,q∣g → q.natDegree≠2) : Irreducible v := by
  rcases degrees with two|four
  · exact NonicFactors.irr nz (Or.inl two) (fun q h => clean q (h.trans dv))
  · by_contra red
    obtain ⟨s,t,e,sp,tp⟩ := NonicFactors.split nz (by omega) red
    have st : s*t≠0 := e ▸ nz
    have d := congrArg natDegree e
    rw [natDegree_mul (left_ne_zero_of_mul st) (right_ne_zero_of_mul st)] at d
    have sg : s∣g := (show s∣v from ⟨t,e⟩).trans dv
    have ss := clean s sg
    have sq := no2 four s sg
    omega

/-- A critical clean degree-23 block, or a critical clean degree-25 block with no quadratic
divisor, needs a single even field cofactor and three irreducible septics. -/
theorem shape (z : Divisor) (k : ℕ) (clear : Clear z) (weight : wt z=23 ∨ wt z=25)
    (no2 : wt z=25 → ∀ s : P,s∣z.p → s.natDegree≠2) (crit : 2*k=wt z+1)
    (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ Irreducible v ∧ v.natDegree+21=wt z ∧
      Irreducible a ∧ a.natDegree=7 ∧ Irreducible b ∧ b.natDegree=7 ∧ Irreducible c ∧ c.natDegree=7 := by
  obtain ⟨deg,clean⟩ := NonicFactors.clean clear
  rcases separate_three z.nz clean (by omega) with ⟨h,c,eq,hn,even,ic,big,odd⟩|⟨v,a,b,c,eq,vg,vn,ia,ib,ic,ba,oa,bb,ob,bc,oc⟩
  · have ds := congrArg natDegree eq
    rw [natDegree_mul hn ic.ne_zero] at ds
    rw [eq] at pack
    by_cases low : c.natDegree≤21
    · have bound := CleanLocalCapacity.mixed hn even ic odd big low pack
      rw [←eq] at bound; omega
    have zero : h.natDegree=0 := by
      by_contra! positive
      have bigw : wt z=25 := by omega
      have nd := no2 bigw h (show h∣z.p from ⟨c,eq⟩)
      omega
    rw [eq_one_of_monic_natDegree_zero (monic₂ hn) zero,one_mul] at pack
    have bound := Width53.field (by omega : 4≤k) ic pack
    omega
  · have ds := congrArg natDegree eq
    rw [natDegree_mul vn (mul_ne_zero (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero),
      natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at ds
    have positive : 0<v.natDegree := by
      by_contra! zero
      have rewrite : z.p=a*b*c := by rw [eq,eq_one_of_monic_natDegree_zero (monic₂ vn) (by omega),one_mul]
      rw [rewrite] at pack
      have bound := TripleOddLocal.result k (a.natDegree/2) (b.natDegree/2) (c.natDegree/2) a b c
        (monic₂ ia.ne_zero) (monic₂ ib.ne_zero) (monic₂ ic.ne_zero) ia ib ic
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pack
      have newdeg := congrArg natDegree rewrite
      rw [natDegree_mul (mul_ne_zero ia.ne_zero ib.ne_zero) ic.ne_zero,natDegree_mul ia.ne_zero ib.ne_zero] at newdeg
      omega
    have cleanV := clean v vg
    have dv : v.natDegree=2 ∨ v.natDegree=4 := by omega
    have strong : v.natDegree+21=wt z := by
      rcases weight with h|h
      · omega
      · have no := no2 h v vg; omega
    exact ⟨v,a,b,c,eq,small_irreducible vn clean vg dv (fun _ => no2 (by omega)),strong,
      ia,by omega,ib,by omega,ic,by omega⟩


private theorem square_forbidden {k : ℕ} {v s t : P} (iv : Irreducible v) (is' : Irreducible s)
    (it : Irreducible t) (d : v.natDegree=2 ∨ v.natDegree=4) (ds : s.natDegree=7)
    (dt : t.natDegree=7) (crit : 2*k=v.natDegree+22) :
    ¬NonicResidual.Residue k (s^2*(v*t)) := by
  intro pack
  have even : CleanOddShapes.EvenFactors v := by
    intro q dv iq
    have eq : q=v := Polynomial.eq_of_monic_of_associated (monic₂ iq.ne_zero) (monic₂ iv.ne_zero)
      (iq.associated_of_dvd iv dv)
    rw [eq]
    omega
  have child := SquareResidueDescent.descend (monic₂ is'.ne_zero) ((monic₂ iv.ne_zero).mul (monic₂ it.ne_zero))
    (le_refl (k-s.natDegree)) pack
  have cap := CleanLocalCapacity.mixed iv.ne_zero even it (by omega) (by omega) (by omega) child
  rw [natDegree_mul iv.ne_zero it.ne_zero] at cap
  omega

theorem distinct_shape (z : Divisor) (k : ℕ) (clear : Clear z) (weight : wt z=23 ∨ wt z=25)
    (no2 : wt z=25 → ∀ s : P,s∣z.p → s.natDegree≠2) (crit : 2*k=wt z+1)
    (pack : NonicResidual.Residue k z.p) :
    ∃ v a b c : P,z.p=v*(a*b*c) ∧ Irreducible v ∧ v.natDegree+21=wt z ∧
      Irreducible a ∧ a.natDegree=7 ∧ Irreducible b ∧ b.natDegree=7 ∧ Irreducible c ∧ c.natDegree=7 ∧
      a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨v,a,b,c,eq,iv,d,ia,da,ib,db,ic,dc⟩ := shape z k clear weight no2 crit pack
  have even : v.natDegree=2 ∨ v.natDegree=4 := by omega
  have size : 2*k=v.natDegree+22 := by omega
  refine ⟨v,a,b,c,eq,iv,d,ia,da,ib,db,ic,dc,?_,?_,?_⟩
  · rintro rfl
    apply square_forbidden iv ia ic even da dc size
    rwa [show a^2*(v*c)=v*(a*a*c) by ring,←eq]
  · rintro rfl
    apply square_forbidden iv ia ib even da db size
    rwa [show a^2*(v*b)=v*(a*b*a) by ring,←eq]
  · rintro rfl
    apply square_forbidden iv ib ia even db da size
    rwa [show b^2*(v*a)=v*(a*b*b) by ring,←eq]

#print axioms distinct_shape

end
end ExceptionalSepticCofactor

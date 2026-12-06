/-
The three quartic places and the forced supports of marked septic divisors.
sofakingdom82 with Codex, December 2026.
-/
import PackingFourFactors
import PackingCensus44

namespace QuarticPlaces44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial

def word (i : Fin 3) : Word := bits 5 (#[19,25,31][i.val]!)
def place (i : Fin 3) : P := val (word i)

private theorem catalogue (i : Fin 32) :
    digit (bits 5 i) 4=0 ∨ (∃ j : Fin 3,bits 5 i=word j) ∨
    (∃ a : Fin 4,∃ b : Fin 16, digit (bits 2 a) 1≠0 ∧ digit (bits 4 b) 3≠0 ∧
      bits 5 i=prod (bits 2 a) (bits 4 b)) ∨
    (∃ a : Fin 8,∃ b : Fin 8, digit (bits 3 a) 2≠0 ∧ digit (bits 3 b) 2≠0 ∧
      bits 5 i=prod (bits 3 a) (bits 3 b)) := by
  revert i
  decide +kernel

private theorem composite_word (x y : Word) (m n : ℕ) (apos : 0 < m) (bpos : 0 < n)
    (hx : digit x m ≠ 0) (hy : digit y n ≠ 0) : ¬Irreducible (val (prod x y)) := by
  rw [val_prod]
  intro irr
  have dx := le_natDegree_of_ne_zero (p:=val x) (n:=m) (by rwa [coeff_val])
  have dy := le_natDegree_of_ne_zero (p:=val y) (n:=n) (by rwa [coeff_val])
  rcases irr.isUnit_or_isUnit rfl with unit|unit
  · have deg := natDegree_eq_zero_of_isUnit unit; omega
  · have deg := natDegree_eq_zero_of_isUnit unit; omega

theorem covers {p : P} (degree : p.natDegree=4) (irr : Irreducible p) :
    ∃ i : Fin 3, p=place i := by
  obtain ⟨i,eq⟩ := represent (p:=p) (s:=4) (memD.mpr (by omega))
  rcases catalogue i with low|⟨j,hit⟩|⟨a,b,ha,hb,h⟩|⟨a,b,ha,hb,h⟩
  · have ne : p.coeff 4≠0 := by rw [←degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
    rw [←eq,coeff_val] at ne
    exact (ne low).elim
  · exact ⟨j,eq.symm.trans (congrArg val hit)⟩
  · rw [←eq,h] at irr
    exact (composite_word _ _ 1 3 (by decide) (by decide) ha hb irr).elim
  · rw [←eq,h] at irr
    exact (composite_word _ _ 2 2 (by decide) (by decide) ha hb irr).elim

theorem degree (i : Fin 3) : (place i).natDegree=4 := by
  have top (j : Fin 3) : digit (word j) 4≠0 := by revert j; decide +kernel
  have large := le_natDegree_of_ne_zero (p:=place i) (n:=4) (by change (val (word i)).coeff 4≠0; rw [coeff_val]; exact top i)
  have small := memD.mp (bits_mem 4 (#[19,25,31][i.val]!))
  change (place i).natDegree≤4 at small
  omega

open NonicFactors (Clear)

private theorem distinct_indices {a b : P} {i j : Fin 3} (hi : a=place i) (hj : b=place j) (ne : a≠b) : i≠j :=
  fun eq => ne (hi.trans ((congrArg place eq).trans hj.symm))

private theorem three_indices : ∀ i j k t : Fin 3, i≠j → i≠k → j≠k → t=i ∨ t=j ∨ t=k := by decide

/-- The critical degree-19 modulus without the quadratic contains every quartic place. -/
theorem nineteen_all {z : Divisor} (cl : Clear z) (weight : wt z=19) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 10 z.p) {t : P} (dt : t.natDegree=4) (it : Irreducible t) : t∣z.p := by
  obtain ⟨a,b,c,s,eq,da,db,dc,_,ia,ib,ic,_⟩ := FinalFourProfiles.nineteen cl weight free pack
  have no (g : P) (dg : g.natDegree=4) := SquarefreeFrontier.no_square cl (Or.inr weight) (by omega) pack g (by omega)
  have ab : a≠b := by rintro rfl; exact no a da ⟨c*s,by rw [eq]; ring⟩
  have ac : a≠c := by rintro rfl; exact no a da ⟨b*s,by rw [eq]; ring⟩
  have bc : b≠c := by rintro rfl; exact no b db ⟨a*s,by rw [eq]; ring⟩
  obtain ⟨i,hi⟩ := covers da ia
  obtain ⟨j,hj⟩ := covers db ib
  obtain ⟨k,hk⟩ := covers dc ic
  obtain ⟨v,hv⟩ := covers dt it
  rcases three_indices i j k v (distinct_indices hi hj ab) (distinct_indices hi hk ac) (distinct_indices hj hk bc) with e|e|e
  · have same : t=a := hv.trans ((congrArg place e).trans hi.symm)
    exact ⟨b*c*s,by rw [eq,same]; ring⟩
  · have same : t=b := hv.trans ((congrArg place e).trans hj.symm)
    exact ⟨a*c*s,by rw [eq,same]; ring⟩
  · have same : t=c := hv.trans ((congrArg place e).trans hk.symm)
    exact ⟨a*b*s,by rw [eq,same]; ring⟩

/-- Outside a critical degree-17 modulus, at most one quartic place remains. -/
theorem seventeen_remaining {z : Divisor} (cl : Clear z) (weight : wt z=17) (has : Q.p∣z.p)
    (pack : NonicResidual.Residue 9 z.p) {u v : P} (du : u.natDegree=4) (iu : Irreducible u)
    (dv : v.natDegree=4) (iv : Irreducible v) (hu : ¬u∣z.p) (hv : ¬v∣z.p) : u=v := by
  obtain ⟨a,b,c,s,eq,_,db,dc,_,_,ib,ic,_⟩ := FinalFourProfiles.seventeen cl weight has pack
  have bc : b≠c := by
    rintro rfl
    exact SquarefreeFrontier.no_square cl (Or.inl weight) (by omega) pack b (by omega) ⟨a*s,by rw [eq]; ring⟩
  have bf : b∣z.p := ⟨a*c*s,by rw [eq]; ring⟩
  have cf : c∣z.p := ⟨a*b*s,by rw [eq]; ring⟩
  obtain ⟨i,hi⟩ := covers db ib
  obtain ⟨j,hj⟩ := covers dc ic
  obtain ⟨m,hm⟩ := covers du iu
  obtain ⟨n,hn⟩ := covers dv iv
  have bm : b≠u := fun h => hu (h ▸ bf)
  have cm : c≠u := fun h => hu (h ▸ cf)
  rcases three_indices i j m n (distinct_indices hi hj bc) (distinct_indices hi hm bm) (distinct_indices hj hm cm) with h|h|h
  · have vb : v=b := hn.trans ((congrArg place h).trans hi.symm)
    exact (hv (vb.symm ▸ bf)).elim
  · have vc : v=c := hn.trans ((congrArg place h).trans hj.symm)
    exact (hv (vc.symm ▸ cf)).elim
  · exact hm.trans ((congrArg place h.symm).trans hn.symm)

theorem nineteen_catalogue {z : Divisor} (cl : Clear z) (weight : wt z=19) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 10 z.p) (v : Fin 3) : place v∣z.p := by
  obtain ⟨a,b,c,s,eq,da,db,dc,_,ia,ib,ic,_⟩ := FinalFourProfiles.nineteen cl weight free pack
  have no (g : P) (dg : g.natDegree=4) := SquarefreeFrontier.no_square cl (Or.inr weight) (by omega) pack g (by omega)
  have ab : a≠b := by rintro rfl; exact no a da ⟨c*s,by rw [eq]; ring⟩
  have ac : a≠c := by rintro rfl; exact no a da ⟨b*s,by rw [eq]; ring⟩
  have bc : b≠c := by rintro rfl; exact no b db ⟨a*s,by rw [eq]; ring⟩
  obtain ⟨i,hi⟩ := covers da ia
  obtain ⟨j,hj⟩ := covers db ib
  obtain ⟨k,hk⟩ := covers dc ic
  rcases three_indices i j k v (distinct_indices hi hj ab) (distinct_indices hi hk ac) (distinct_indices hj hk bc) with e|e|e
  · have same : place v=a := (congrArg place e).trans hi.symm
    exact ⟨b*c*s,by rw [eq,same]; ring⟩
  · have same : place v=b := (congrArg place e).trans hj.symm
    exact ⟨a*c*s,by rw [eq,same]; ring⟩
  · have same : place v=c := (congrArg place e).trans hk.symm
    exact ⟨a*b*s,by rw [eq,same]; ring⟩

/-- Outside a critical degree-17 modulus, at most one quartic place remains. -/
theorem seventeen_catalogue {z : Divisor} (cl : Clear z) (weight : wt z=17) (has : Q.p∣z.p)
    (pack : NonicResidual.Residue 9 z.p) (m n : Fin 3) (hu : ¬place m∣z.p) (hv : ¬place n∣z.p) : m=n := by
  obtain ⟨a,b,c,s,eq,_,db,dc,_,_,ib,ic,_⟩ := FinalFourProfiles.seventeen cl weight has pack
  have bc : b≠c := by
    rintro rfl
    exact SquarefreeFrontier.no_square cl (Or.inl weight) (by omega) pack b (by omega) ⟨a*s,by rw [eq]; ring⟩
  have bf : b∣z.p := ⟨a*c*s,by rw [eq]; ring⟩
  have cf : c∣z.p := ⟨a*b*s,by rw [eq]; ring⟩
  obtain ⟨i,hi⟩ := covers db ib
  obtain ⟨j,hj⟩ := covers dc ic
  have bm : b≠place m := fun h => hu (h ▸ bf)
  have cm : c≠place m := fun h => hu (h ▸ cf)
  rcases three_indices i j m n (distinct_indices hi hj bc) (distinct_indices hi rfl bm) (distinct_indices hj rfl cm) with h|h|h
  · have vb : place n=b := (congrArg place h).trans hi.symm
    exact (hv (vb.symm ▸ bf)).elim
  · have vc : place n=c := (congrArg place h).trans hj.symm
    exact (hv (vc.symm ▸ cf)).elim
  · exact h.symm

#print axioms nineteen_all
#print axioms seventeen_remaining
end
end QuarticPlaces44

namespace LowSepticPlaces44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Packing37 ExactBlocks NonicFactors

def fourth (i : Fin 3) : Divisor := ⟨QuarticPlaces44.place i,0,fun h => by
  have d := QuarticPlaces44.degree i; rw [h,natDegree_zero] at d; omega⟩
@[simp] theorem wfourth (i : Fin 3) : wt (fourth i)=4 := by
  change (QuarticPlaces44.place i).natDegree+0=4
  rw [QuarticPlaces44.degree]

def Rational (z : Divisor) := ∃ i,factor (R i) z
def Cubic (z : Divisor) := ∃ i,factor (Cb i) z
def Quartic (z : Divisor) := ∃ i,factor (fourth i) z
def Quintic (z : Divisor) := ∃ i,factor (H i) z

private theorem split_two : ∀ k : Fin 8,
    (∃ i : Fin 3, ∃ q : Fin 4, prod (rational i) (bits 2 q)=bits 3 k) ∨ quadratic=bits 3 k := by decide +kernel

theorem two {a : Divisor} (weight : wt a=2) : Rational a ∨ factor Q a := by
  obtain ⟨k,eq⟩ := represent (p:=a.p) (s:=2) (memD.mpr (by unfold wt at weight; omega))
  rcases split_two k with ⟨i,q,h⟩|h
  · have e := (congrArg val h).trans eq
    rw [val_prod] at e
    have d := memD.mp (bits_mem 1 q)
    change (val (bits 2 q)).natDegree≤1 at d
    exact Or.inl ⟨i,of_product e (by rw [wR,weight]; omega)⟩
  · have e : Q.p=a.p := (congrArg val h).trans eq
    exact Or.inr ((same e (by rw [wQ,weight])) ▸ factor_self Q)

private theorem split_four : ∀ k : Fin 32,
    (∃ i : Fin 3,∃ q : Fin 16,prod (rational i) (bits 4 q)=bits 5 k) ∨
    (∃ q : Fin 8,prod quadratic (bits 3 q)=bits 5 k) ∨
    (∃ i : Fin 3,QuarticPlaces44.word i=bits 5 k) := by decide +kernel

theorem four {a : Divisor} (weight : wt a=4) : Rational a ∨ factor Q a ∨ Quartic a := by
  obtain ⟨k,eq⟩ := represent (p:=a.p) (s:=4) (memD.mpr (by unfold wt at weight; omega))
  rcases split_four k with ⟨i,q,h⟩|⟨q,h⟩|⟨i,h⟩
  · have e := (congrArg val h).trans eq
    rw [val_prod] at e
    have d := memD.mp (bits_mem 3 q)
    change (val (bits 4 q)).natDegree≤3 at d
    exact Or.inl ⟨i,of_product e (by rw [wR,weight]; omega)⟩
  · have e := (congrArg val h).trans eq
    rw [val_prod] at e
    have d := memD.mp (bits_mem 2 q)
    change (val (bits 3 q)).natDegree≤2 at d
    exact Or.inr (Or.inl (of_product e (by rw [wQ,weight]; omega)))
  · have e : (fourth i).p=a.p := (congrArg val h).trans eq
    have sameD := same e (by rw [wfourth,weight])
    exact Or.inr (Or.inr ⟨i,by rw [←sameD]; exact factor_self _⟩)

theorem complement {a b : Divisor} (div : factor a b) : ∃ r : Divisor, b=mulD a r ∧ factor r b := by
  obtain ⟨⟨q,eq⟩,exp⟩ := div
  have nz : q≠0 := by rintro rfl; exact b.nz (by simpa using eq)
  let r : Divisor := ⟨q,b.e-a.e,nz⟩
  have sameD : b=mulD a r := Divisor.ext eq (by change b.e=a.e+(b.e-a.e); omega)
  exact ⟨r,sameD,by rw [sameD]; exact NonicRegion.mul_right ..⟩

/-- Every marked septic hits a rational, quadratic, or cubic place. It also
hits a rational, quadratic, or quintic place unless a quartic divides it. -/
theorem seven {z : Divisor} (weight : wt z=7) (marked : ¬Clear z) :
    (Rational z ∨ factor Q z ∨ Cubic z) ∧ (Rational z ∨ factor Q z ∨ Quintic z ∨ Quartic z) := by
  classical
  unfold Clear at marked
  push_neg at marked
  obtain ⟨s,hit⟩ := marked
  rcases s with r|c
  · exact ⟨Or.inl ⟨r,hit⟩,Or.inl ⟨r,hit⟩⟩
  rcases c with i|i
  · change factor (Cb i) z at hit
    obtain ⟨b,e,hb⟩ := complement hit
    have w := congrArg wt e; rw [wt_mul,wC,weight] at w
    refine ⟨Or.inr (Or.inr ⟨i,hit⟩),?_⟩
    rcases four (a:=b) (by omega) with ⟨r,hr⟩|hq|⟨f,hf⟩
    · exact Or.inl ⟨r,factor_trans hr hb⟩
    · exact Or.inr (Or.inl (factor_trans hq hb))
    · exact Or.inr (Or.inr (Or.inr ⟨f,factor_trans hf hb⟩))
  · change factor (H i) z at hit
    obtain ⟨b,e,hb⟩ := complement hit
    have w := congrArg wt e; rw [wt_mul,wH,weight] at w
    refine ⟨?_,Or.inr (Or.inr (Or.inl ⟨i,hit⟩))⟩
    rcases two (a:=b) (by omega) with ⟨r,hr⟩|hq
    · exact Or.inl ⟨r,factor_trans hr hb⟩
    · exact Or.inr (Or.inl (factor_trans hq hb))

#print axioms seven
end
end LowSepticPlaces44

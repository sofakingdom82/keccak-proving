import OutsideQuartics51
import DodecicResidue51

namespace ThreeResidues51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 Polynomial NonicFactors LargeAssignment51
open OutsideQuartics51 (Missing)

private theorem no_triple (p : Model) {v : P} (vg : v∣p.b.val.p)
    (triple : LargeShapes51.Triple v (wt p.b.val)) : False := by
  obtain ⟨u,r,t,ev,iu,ir,it,ur,ut,rt,first,dr,dt⟩ := triple
  obtain ⟨i,hi⟩ := QuarticPlaces44.covers dr ir
  obtain ⟨j,hj⟩ := QuarticPlaces44.covers dt it
  have ij : i≠j := fun h => rt (hi.trans ((congrArg QuarticPlaces44.place h).trans hj.symm))
  have atR : r∣p.b.val.p := (show r∣v from ⟨u*t,by rw [ev]; ring⟩).trans vg
  have atT : t∣p.b.val.p := (show t∣v from ⟨u*r,by rw [ev]; ring⟩).trans vg
  have ir' : ¬Missing p i := fun h => h (hi ▸ atR)
  have it' : ¬Missing p j := fun h => h (hj ▸ atT)
  have external := OutsideQuartics51.outside p
  rcases first with ⟨w,_⟩|⟨w,du⟩
  · obtain ⟨l,m,lm,hl,hm⟩ := external.1 w
    have ex (s : Fin 3) (h : Missing p s) : s≠i ∧ s≠j := ⟨fun e => ir' (e ▸ h),fun e => it' (e ▸ h)⟩
    exact (show ∀ i j l m : Fin 3,i≠j → l≠m → l≠i ∧ l≠j → m≠i ∧ m≠j → False by decide) i j l m ij lm (ex l hl) (ex m hm)
  · obtain ⟨l,hl⟩ := external.2 w
    obtain ⟨s,hs⟩ := QuarticPlaces44.covers du iu
    have atU : u∣p.b.val.p := (show u∣v from ⟨r*t,ev⟩).trans vg
    have su : ¬Missing p s := fun h => h (hs ▸ atU)
    have si : s≠i := fun e => ur (hs.trans ((congrArg QuarticPlaces44.place e).trans hi.symm))
    have sj : s≠j := fun e => ut (hs.trans ((congrArg QuarticPlaces44.place e).trans hj.symm))
    rcases (show ∀ s i j l : Fin 3,s≠i → s≠j → i≠j → l=s ∨ l=i ∨ l=j by decide) s i j l si sj ij with e|e|e
    · exact su (e ▸ hl)
    · exact ir' (e ▸ hl)
    · exact it' (e ▸ hl)

def Degrees (w : ℕ) (u t : P) : Prop :=
    (w=31 ∧ u.natDegree=2 ∧ t.natDegree=8) ∨ (w=33 ∧ u.natDegree=4 ∧ t.natDegree=8) ∨
    (w=33 ∧ u.natDegree=6 ∧ t.natDegree=6)

/-- A packing at width 88 forces three distinct septic fields and precisely
one of a quadratic-octic, quartic-octic or sextic-sextic even pair. -/
theorem necessary (packing : OriginalTrack.Packing32.PolyRMFE 51 88) :
    ∃ (z : Divisor) (k : ℕ) (u t a b c : P),Clear z ∧ wt z+1=2*k ∧
      NonicResidual.Residue k z.p ∧ z.p=(u*t)*(a*b*c) ∧
      Irreducible u ∧ Irreducible t ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      u≠t ∧ a≠b ∧ a≠c ∧ b≠c ∧ a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 ∧ Degrees (wt z) u t := by
  obtain ⟨p⟩ := LargeAssignment51.present packing
  obtain ⟨k,wd,with2,no2,critical,pk⟩ : ∃ k : ℕ,(wt p.b.val=31 ∨ wt p.b.val=33) ∧
      (wt p.b.val=31 → ∃ q : P,q∣p.b.val.p ∧ q.natDegree=2) ∧
      (wt p.b.val=33 → ∀ q : P,q∣p.b.val.p → q.natDegree≠2) ∧
      wt p.b.val+1=2*k ∧ NonicResidual.Residue k p.b.val.p := by
    rcases p.key with ⟨w,_,q,pack⟩|⟨w,_,no,pack⟩
    · exact ⟨16,Or.inl w,fun _ => ⟨Q.p,q.1,LargeFactorShapes.quadratic_degree⟩,fun h => by omega,by omega,pack⟩
    · exact ⟨17,Or.inr w,fun h => by omega,fun _ => no,by omega,pack⟩
  obtain ⟨v,a,b,c,eq,ia,ib,ic,da,db,dc,ab,ac,bc,shape⟩ := SixShapes51.local_shape p.clean wd with2 no2 critical pk
  clear with2 no2
  rcases shape with ⟨w,iv,dv⟩|⟨u,t,ev,iu,it,ut,deg⟩|triple
  · have k17 : k=17 := by omega
    subst k
    exact (DodecicResidue51.excludes iv ia ib ic dv da db dc ab ac bc (eq ▸ pk)).elim
  · exact ⟨p.b.val,k,u,t,a,b,c,p.clean,critical,pk,ev ▸ eq,iu,it,ia,ib,ic,ut,ab,ac,bc,da,db,dc,deg⟩
  · exact (no_triple p (show v∣p.b.val.p from ⟨a*b*c,eq⟩) triple).elim

#print axioms necessary
end
end ThreeResidues51

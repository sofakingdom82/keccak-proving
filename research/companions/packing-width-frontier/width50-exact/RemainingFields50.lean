import LargeSignatures50
import DecicResidue
import PlaneCensus50

namespace RemainingFields50
noncomputable section
open Polynomial Module LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

def Five (w : ℕ) (f : P) := ∃ u t a b c n,f=(u*t)*(a*b*c) ∧
  Irreducible u ∧ Irreducible t ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
  u≠t ∧ a≠b ∧ a≠c ∧ b≠c ∧ u.natDegree=w-27 ∧
  ((t.natDegree=6 ∧ n=7) ∨ (t.natDegree=4 ∧ n=9)) ∧ LargeSignatures50.Odds a b c n

theorem five {z : Divisor} {k : ℕ} (clear : Clear z) (width : wt z=29 ∨ wt z=31)
    (with2 : wt z=29 → ∃ q : P,q∣z.p ∧ q.natDegree=2)
    (no2 : wt z=31 → ∀ q : P,q∣z.p → q.natDegree≠2)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) : Five (wt z) z.p := by
  obtain ⟨v,a,b,c,n,eq,ia,ib,ic,ab,ac,bc,odd,cof⟩ := LargeSignatures50.classify clear width with2 no2 critical pack
  rcases cof with ⟨w,rfl,iv,dv⟩|⟨u,t,form,iu,it,ne,du,ends⟩
  · have h : a.natDegree=7 ∧ b.natDegree=7 ∧ c.natDegree=7 := by unfold LargeSignatures50.Odds at odd; tauto
    have count : k=16 := by clear with2 no2; omega
    exact (DecicResidue.excludes iv ia ib ic dv h.1 h.2.1 h.2.2 ab ac bc (count ▸ eq ▸ pack)).elim
  · exact ⟨u,t,a,b,c,n,form ▸ eq,iu,it,ia,ib,ic,ne,ab,ac,bc,du,ends,odd⟩

/-- Four possible degree signatures remain for 50 channels at coefficient width 86. -/
theorem remaining (pack : OriginalTrack.Packing32.PolyRMFE 50 86) :
    (∃ z : Divisor,Five 29 z.p ∧ NonicResidual.Residue 15 z.p) ∨
    (∃ z : Divisor,Five 31 z.p ∧ NonicResidual.Residue 16 z.p) := by
  rcases PlaneCensus50.large_residue pack with ⟨z,cl,w,quad,p⟩|⟨z,cl,w,no,p⟩
  · exact Or.inl ⟨z,w ▸ five cl (Or.inl w) (fun _ => quad) (by omega) (by omega) p,p⟩
  · exact Or.inr ⟨z,w ▸ five cl (Or.inr w) (by omega) (fun _ => no) (by omega) p,p⟩

#print axioms remaining
end
end RemainingFields50

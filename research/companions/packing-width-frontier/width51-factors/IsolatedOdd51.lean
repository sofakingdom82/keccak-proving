import OddCaps51
import FieldSubsetCoordinates

namespace IsolatedOdd51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FieldColumnSubsets
open IsolatedSeptic (I)
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]

private def split (p : I→Prop) (j : Fin 3) (odd : ∀ t,p (.inr t) ↔ t=j) :
    Part K p ≃+* (((t : {t : Fin 2 // p (.inl t)})→K (.inl t.val)) × K (.inr j)) where
  toFun x := (fun t => x ⟨.inl t.val,t.property⟩,x ⟨.inr j,(odd j).mpr rfl⟩)
  invFun z
    | ⟨.inl t,h⟩ => z.1 ⟨t,h⟩
    | ⟨.inr t,h⟩ => (odd t).mp h |>.symm ▸ z.2
  left_inv x := by
    funext ⟨i,h⟩
    cases i with
    | inl t => rfl
    | inr t => obtain rfl := (odd t).mp h; rfl
  right_inv z := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- A critical column cannot vanish on exactly one of the three septic
fields, independently of which even fields vanish on that column. -/
theorem excludes {k : ℕ} (U : V k→ₗ[F] (∀ j,K j)) (B : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,B (U x*U y)=x*y) (size : finrank F (∀ j,K j)+1=2*k)
    (d : Fin 2→ℕ) (even : ∀ i,finrank F (K (.inl i))=2*d i)
    (g : Fin 3→ℕ) (degrees : ∀ j,finrank F (K (.inr j))=2*g j+1) (small : ∀ j,g j=3 ∨ g j=4 ∨ g j=5)
    (a : Fin k) (j : Fin 3) (zero : U (unit a) (.inr j)=0)
    (other : ∀ t,t≠j → U (unit a) (.inr t)≠0) : False := by
  classical
  let p := fun i => U (unit a) i=0
  have odd (t : Fin 3) : p (.inr t) ↔ t=j := by
    constructor
    · intro h; by_contra ne; exact other t ne h
    · rintro rfl; exact zero
  let J := {t : Fin 2 // p (.inl t)}
  let A := (t : J)→K (.inl t.val)
  let e := split (K:=K) p j odd
  let h := ∑ t : J,d t.val
  have degree : finrank F A=2*h := by
    change finrank F ((t : J)→K (.inl t.val))=_
    rw [finrank_pi_fintype]
    simp only [even,←Finset.mul_sum,h]
  have tot := (FieldSubsetCoordinates.linear e).finrank_eq
  change finrank F (Part K p)=finrank F (A×K (.inr j)) at tot
  rw [finrank_prod,degree,degrees] at tot
  have pack := ExceptionalResidues.via_equiv e (missing U B law size a p (fun _ => Iff.rfl) (h+g j) (by omega))
  choose root works using fun t : J => EvenDegreeScalar.field_root (K (.inl t.val)) (even t.val)
  have z : (root : A)*root+root+1=0 := funext works
  have dj := degrees j
  have sj := small j
  have lim := OddCaps51.mixed root z (show finrank F (K (.inr j))=7 ∨ finrank F (K (.inr j))=9 ∨ finrank F (K (.inr j))=11 by omega) pack
  rw [degree,degrees] at lim
  omega

#print axioms excludes
end
end IsolatedOdd51

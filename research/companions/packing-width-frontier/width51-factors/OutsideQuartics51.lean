import LargeMatching51

namespace OutsideQuartics51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial Module LinearMap ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders51 NonicFactors
open NineQuintics RelativeCuts LowSepticPlaces44 LargeAssignment51

private theorem shared (p : Model) {x y : BoundaryBlocks.Block p.c} {z : Divisor} (pos : 0<wt z)
    (hx : factor z x.val) (hy : factor z y.val) : x=y := by
  by_contra ne
  have apart := separate p.c Boundary51.boundary (by rw [finrank_fin_fun]) (by decide)
    x.property y.property (fun e => ne (Subtype.ext e))
  exact (Nat.ne_of_gt pos) (both_zero apart hx hy)

def Missing (p : Model) (j : Fin 3) := ¬QuarticPlaces44.place j∣p.b.val.p

/-- Two distinct cubic markers in the degree-31 row use two external quartic
factors. In the degree-33 row at least one cubic uses an external quartic. -/
theorem outside (p : Model) :
    (wt p.b.val=31 → ∃ j l : Fin 3,j≠l ∧ Missing p j ∧ Missing p l) ∧
    (wt p.b.val=33 → ∃ j : Fin 3,Missing p j) := by
  classical
  obtain ⟨unique,pick,inj,hit⟩ := LargeMatching51.matching p
  let C (j : Fin 2) := pick (.inr (.inl j))
  have ci : Function.Injective C := fun j l eq => Sum.inl.inj (Sum.inr.inj (inj eq))
  have hp (j : Fin 2) : C j∈p.a.pool ∧ factor (Cb j) (C j).val := hit _
  have distinct (j : Fin 2) : C j≠p.b := by
    intro eq; exact p.clean (.inr (.inl j)) (eq ▸ (hp j).2)
  have nonrat (j : Fin 2) : ¬Rational (C j).val := by
    rintro ⟨i,h⟩
    have bad := unique (C j) (hp j).1 (.inl i) (.inr (.inl j)) h (hp j).2
    cases bad
  have types (j : Fin 2) : wt (C j).val=5 ∨ wt (C j).val=7 := by
    have room := factor_wt (hp j).2; rw [wC] at room
    have opts := LargeAssignment51.others p (C j) (hp j).1 (distinct j)
    omega
  have fifth (j : Fin 2) (five : wt (C j).val=5) : factor Q (C j).val := by
    obtain ⟨r,eq,sub⟩ := complement (hp j).2
    have deg := congrArg wt eq; rw [wt_mul,wC,five] at deg
    rcases two (a:=r) (by omega) with ⟨i,rat⟩|q
    · exact (nonrat j ⟨i,factor_trans rat sub⟩).elim
    · exact factor_trans q sub
  have seventh (j : Fin 2) (seven : wt (C j).val=7) (noq : ¬factor Q (C j).val) :
      ∃ i : Fin 3,factor (fourth i) (C j).val := by
    obtain ⟨r,eq,sub⟩ := complement (hp j).2
    have deg := congrArg wt eq; rw [wt_mul,wC,seven] at deg
    rcases four (a:=r) (by omega) with ⟨i,rat⟩|q|⟨i,f⟩
    · exact (nonrat j ⟨i,factor_trans rat sub⟩).elim
    · exact (noq (factor_trans q sub)).elim
    · exact ⟨i,factor_trans f sub⟩
  have miss {j : Fin 2} {i : Fin 3} (atC : factor (fourth i) (C j).val) : Missing p i := by
    intro dv
    have atB : factor (fourth i) p.b.val := ⟨dv,Nat.zero_le _⟩
    exact distinct j (shared p (by rw [wfourth]; decide) atC atB)
  constructor
  · intro w
    rcases p.key with ⟨_,_,qb,_⟩|⟨other,_⟩
    · have absent (j : Fin 2) : ¬factor Q (C j).val := fun hit => distinct j (shared p (by rw [wQ]; decide) hit qb)
      have all (j : Fin 2) := seventh j ((types j).resolve_left fun h => absent j (fifth j h)) (absent j)
      obtain ⟨i,hi⟩ := all 0
      obtain ⟨l,hl⟩ := all 1
      refine ⟨i,l,?_,miss hi,miss hl⟩
      rintro rfl
      exact (by decide : (0:Fin 2)≠1) (ci (shared p (by rw [wfourth]; decide) hi hl))
    · omega
  · intro w
    rcases p.key with ⟨other,_⟩|⟨_,row,_⟩
    · omega
    have seven : ∃ j : Fin 2,wt (C j).val=7 := by
      by_contra! all
      have at0 := fifth 0 ((types 0).resolve_right (all 0))
      have at1 := fifth 1 ((types 1).resolve_right (all 1))
      exact (by decide : (0:Fin 2)≠1) (ci (shared p (by rw [wQ]; decide) at0 at1))
    obtain ⟨j,wj⟩ := seven
    have noQ := TenQuintics23.free_quadratic Boundary51.boundary (by decide) p.a.pool
      (show (classSet p.c p.a.pool 5).card=10 from congrFun row 1) (C j) (by omega)
    obtain ⟨i,hi⟩ := seventh j wj (fun h => noQ h.1)
    exact ⟨i,miss hi⟩

#print axioms outside
end
end OutsideQuartics51

import ProjectivePolynomialModel

namespace FourQuinticCubic
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts
abbrev Space := Fin 3→F

theorem exhaust (v : Space→ₗ[F] D 5) (s : Divisor) (one : wt s=1)
    (q : Fin 4→Space) (inj : Function.Injective q) (outside : ∀ i,v (q i)∉multiples 5 s)
    {x : Space} (missing : ∀ i,q i≠x) : v x∈multiples 5 s := by
  classical
  let S := multiples 5 s
  let T := S.mkQ.comp v
  let J := ker T
  have ds := S.finrank_quotient_add_finrank
  have w : finrank F S=5 := (DivisorAmbient.rank s (by omega : wt s≤5)).trans (by omega)
  rw [w,dimD] at ds
  have rr := T.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (range T)
  rw [finrank_fin_fun] at rr
  have dim : 2≤finrank F J := by change 2≤finrank F (ker T); omega
  have card : Fintype.card J=2^(finrank F J) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F J).equivFun.toEquiv
  have big : 4≤Fintype.card J := by rw [card]; exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) dim
  have out (i) : q i∉J := fun h => outside i ((Submodule.Quotient.mk_eq_zero _).mp (show T (q i)=0 from h))
  let f (i : Fin 4) : {x : Space // x∉J} := ⟨q i,out i⟩
  have inject : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  have size := Fintype.card_le_of_injective f inject
  have number : Fintype.card (Fin 4)=Fintype.card {x : Space // x∉J} := by
    rw [Fintype.card_subtype_compl] at size ⊢
    simp only [Space,Fintype.card_fun,Fintype.card_fin,ZMod.card] at size ⊢
    simp only [←Nat.card_eq_fintype_card] at big size ⊢
    change 4≤8-Nat.card J at size
    change 4=8-Nat.card J
    omega
  have sur := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inject,number⟩).2
  by_contra hx
  have bad : x∉J := fun h => hx ((Submodule.Quotient.mk_eq_zero _).mp (show T x=0 from h))
  obtain ⟨i,h⟩ := sur ⟨x,bad⟩
  exact missing i (congrArg Subtype.val h)

/-- Four distinct quintic forms outside two rational hyperplanes occupy their entire
complements inside a three-dimensional space. The cubic kernel has dimension at most one. -/
theorem bound (v : Space→ₗ[F] D 5) (inj : Function.Injective v) (q : Fin 4→Space)
    (distinct : Function.Injective q) (c r s : Divisor) (wc : wt c=3) (wr : wt r=1) (ws : wt s=1)
    (cr : Apart c r) (cs : Apart c s) (rs : Apart r s)
    (fresh : ∀ i,v (q i)∉multiples 5 c)
    (left : ∀ i,v (q i)∉multiples 5 r) (right : ∀ i,v (q i)∉multiples 5 s) :
    finrank F ((multiples 5 c).comap v)≤1 := by
  let C := (multiples 5 c).comap v
  have both : C.map v≤multiples 5 (mulD c (mulD r s)) := by
    rintro _ ⟨x,hx,rfl⟩
    have miss (i) : q i≠x := fun e => fresh i (e.symm ▸ hx)
    have hr := exhaust v r wr q distinct left miss
    have hs := exhaust v s ws q distinct right miss
    have pair : v x∈multiples 5 (mulD r s) := by
      rw [←DivisorAmbient.intersect rs (by omega : wt r+wt s≤5)]; exact ⟨hr,hs⟩
    rw [←DivisorAmbient.intersect (apart_product cr cs) (by rw [wt_mul]; omega : wt c+wt (mulD r s)≤5)]
    exact ⟨hx,pair⟩
  have cap := Submodule.finrank_mono both
  have same := (Submodule.equivMapOfInjective v inj C).finrank_eq
  have weight : wt (mulD c (mulD r s))=5 := by rw [wt_mul,wt_mul]; omega
  have total := DivisorAmbient.rank (n:=5) (mulD c (mulD r s)) (by omega)
  change finrank F C≤1
  omega

#print axioms bound
end
end FourQuinticCubic

import QuinticCubicPlane

namespace QuinticCubicRelations
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveQuinticBound
open ProjectiveRelationDrop
open FourQuinticCubic (Space)
variable {ι : Type} [Fintype ι] (b : ι→Divisor)

theorem exclude {n : ℕ} (apart : Pairwise fun i j => Apart (b i) (b j))
    (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n) (weight : (∑ i,wt (b i))=n+5+2)
    (v : Space→ₗ[F] Relations b n) (inj : Function.Injective v) (q : Fin 4→ι) (j : ι)
    (distinct : Function.Injective (b ∘ q)) (five : ∀ i,wt (b (q i))=5)
    (finite : ∀ i,(b (q i)).e=0) (prime : ∀ i,Irreducible (b (q i)).p) (three : wt (b j)=3)
    (qr : ∀ i,finrank F (range ((atBlock b (q i)).comp v))≤2)
    (jr : finrank F (range ((atBlock b j).comp v))≤1)
    (r s : Divisor) (wr : wt r=1) (ws : wt s=1) (cr : Apart (b j) r) (cs : Apart (b j) s)
    (rs : Apart r s) (left : ∀ i,Apart (b (q i)) r) (right : ∀ i,Apart (b (q i)) s) : False := by
  have neq : b (q 0)≠b (q 1) := fun e => (by decide : (0:Fin 4)≠1) (distinct e)
  obtain ⟨L,vanish⟩ := ProjectivePolynomialModel.model b apart positive small weight (q 0) (q 1) neq
    (finite 0) (finite 1) (five 0) (five 1) (prime 0) (prime 1)
  let u := L.symm.toLinearMap.comp v
  have kerEq (i) (low : wt (b i)≤5) :
      (multiples 5 (b i)).comap u=ker ((atBlock b i).comp v) := by
    ext x
    change u x∈multiples 5 (b i) ↔ (v x).val i=0
    simpa only [u,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] using
      (vanish i low (u x)).symm
  have dimension (i) : finrank F (range ((atBlock b i).comp v))+finrank F (ker ((atBlock b i).comp v))=3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (K:=F)
      (V:=Space) (V₂:=↥(Local n (b i))) ((atBlock b i).comp v)
    rw [show finrank F Space=3 from finrank_fin_fun F] at h
    exact h
  have lower (i) : 3-finrank F (range ((atBlock b i).comp v))≤finrank F (ker ((atBlock b i).comp v)) :=
    Nat.sub_le_iff_le_add.mpr (by rw [add_comm,dimension])
  have one (i) : 1≤finrank F ((multiples 5 (b (q i))).comap u) := by
    rw [kerEq _ (by rw [five])]
    exact (show 1≤3-finrank F (range ((atBlock b (q i)).comp v)) by have h := qr i; omega).trans (lower (q i))
  have away (i) : Apart (b (q i)) (b j) := by
    apply apart
    intro h
    have := five i
    rw [h,three] at this
    contradiction
  have bound := QuinticCubicPlane.bound u (L.symm.injective.comp inj) (b ∘ q) five distinct one
    (b j) r s three wr ws cr cs rs away left right
  rw [kerEq _ (by omega)] at bound
  have two : 2≤3-finrank F (range ((atBlock b j).comp v)) := by omega
  exact (by decide : ¬(2≤1)) (two.trans ((lower j).trans bound))

#print axioms exclude
end
end QuinticCubicRelations

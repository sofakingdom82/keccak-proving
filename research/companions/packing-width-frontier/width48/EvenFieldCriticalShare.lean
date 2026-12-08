import QuotientActiveColumns
import QuotientDecoderRank

namespace EvenFieldCriticalShare
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k s : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
/-- A column zero in the even field and invertible in the complementary algebra
forces an extra complementary channel beyond its capacity. -/
theorem misses (pos : 1≤s) (le : s≤k) (even : finrank F Q=2*s-2)
    (dimR : finrank F R=2*(k-s)+1) (small : ¬PackA s Q) (cap : ¬PackA (k-s+1) R)
    (a : Fin k) (zero : E (unit a)=0) (regular : Function.Injective (fun x : R => P (unit a)*x)) : False := by
  classical
  have rb := FactorRankBounds.bounds P E L D (fun x y => (add_comm ..).trans (law x y)) (n:=s-1)
    (by rwa [show s-1+1=s by omega])
  have qb := FactorRankBounds.bounds E P D L law cap
  have tight := ZeroComponents.ranks P E L D (fun x y => (add_comm ..).trans (law x y)) a zero regular
  have kp := QuotientDecoderRank.ranks E P D L law
  have strong : finrank F (ker ((range L).mkQ.comp D))<finrank F (range E) := by omega
  let p := fun i => E (unit i)≠0
  let S := space p
  have supp := QuotientActiveColumns.support E P D L law strong
  change finrank F S=finrank F (range E) at supp
  have existsLive : ∃ i,p i := by
    by_contra! h
    have bot : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact (Submodule.mem_bot F).mpr (funext fun i => hx i (h i))
    rw [bot,finrank_bot] at supp
    omega
  obtain ⟨i,hi⟩ := existsLive
  have upper := QuotientDecoderRank.upper E P D L law i hi
  have size : finrank F S=s := by omega
  have off (i) (hi : ¬p i) : E (unit i)=0 := not_not.mp hi
  have inc : ker P≤S := by
    intro x hx i silent
    have u := off i silent
    have h := congrFun (law x (unit i)) i
    simpa [show P x=0 from hx,u,unit] using h.symm
  let T := P.comp S.subtype
  let incl := ((ker P).inclusion inc).codRestrict (ker T) (fun x => x.property)
  have inj : Function.Injective incl := by intro x y h; exact Subtype.ext (congrArg (fun v : ker T => v.val.val) h)
  have dimIncl := finrank_le_finrank_of_injective inj
  have total := T.finrank_range_add_finrank_ker
  have dp := P.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dp
  have line : finrank F (S.map P)≤1 := by
    have eq : range T=S.map P := by rw [show T=P.comp S.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
    rw [←eq]; omega
  exact cap (OneSharedOutput.retain E P D L law p off size small line)

#print axioms misses
end
end EvenFieldCriticalShare

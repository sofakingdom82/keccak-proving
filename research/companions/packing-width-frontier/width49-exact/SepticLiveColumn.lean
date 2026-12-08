import TwoFieldCut
import IsolatedSeptic

namespace SepticLiveColumn
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit

private theorem force_pure {k a : ℕ} {Q R : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y) (cap : ¬PackA (a+1) Q)
    (dim : finrank F R+2*a+1=2*k) (i : Fin k) (zero : E (unit i)=0)
    (reg : Function.Injective (fun x : R => P (unit i)*x)) : a≤finrank F (ker P) := by
  have swapped x y := (add_comm ..).trans (law x y)
  have rank := FactorRankBounds.bounds P E L D swapped cap
  have thin := ZeroComponents.ranks P E L D swapped i zero reg
  have rest := P.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rest
  omega

variable {k a b : ℕ} {K H R : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] K) (T : V k→ₗ[F] H) (P : V k→ₗ[F] R)
    (D : K→ₗ[F] V k) (M : H→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+M (T x*T y)+L (P x*P y)=x*y)

include law in
/-- A column active on the entire odd product must be active on both even
fields. The one- and two-field cuts handle the possible missing even factors. -/
theorem both (dk : finrank F K=2*a) (dh : finrank F H=2*b)
    (dim : finrank F R+2*(a+b)+1=2*k) (room : a+b<k)
    (leftCap : ¬PackA (k-b) (K×R)) (rightCap : ¬PackA (k-a) (H×R)) (oddCap : ¬PackA (k-(a+b)) R)
    (i : Fin k) (regular : Function.Injective (fun x : R => P (unit i)*x)) : E (unit i)≠0 ∧ T (unit i)≠0 := by
  obtain ⟨u,hu⟩ := EvenDegreeScalar.field_root K dk
  obtain ⟨v,hv⟩ := EvenDegreeScalar.field_root H dh
  have kCap : ¬PackA (a+1) K := by intro p; have := QuadraticScalar.bound u hu p; omega
  have hCap : ¬PackA (b+1) H := by intro p; have := QuadraticScalar.bound v hv p; omega
  have khCap : ¬PackA (a+b+1) (K×H) := by
    intro p
    have sz := QuadraticScalar.bound (u,v) (Prod.ext hu hv) p
    rw [finrank_prod,dk,dh] at sz; omega
  have leftLaw (x y) : D (E x*E y)+(M.coprod L) ((T.prod P) x*(T.prod P) y)=x*y :=
    (add_assoc ..).symm.trans (law x y)
  have rightLaw (x y) : M (T x*T y)+(D.coprod L) ((E.prod P) x*(E.prod P) y)=x*y := by
    change M _+(D _+L _)=_
    rw [add_left_comm]; exact leftLaw x y
  by_cases e : E (unit i)=0
  · exfalso
    by_cases t : T (unit i)=0
    · have pure := force_pure (E.prod T) P (D.coprod M) L law khCap dim i (Prod.ext e t) regular
      exact oddCap (TwoFieldCut.cut E T P D M L law dk dh room kCap hCap khCap leftCap rightCap pure)
    · have pure := force_pure E (T.prod P) D (M.coprod L) leftLaw kCap (by rw [finrank_prod,dh]; omega) i e
        (fun _ _ eq => Prod.ext (mul_left_cancel₀ t (congrArg Prod.fst eq)) (regular (congrArg Prod.snd eq)))
      exact rightCap (RegularColumnCut.cut E (T.prod P) D (M.coprod L) leftLaw dk kCap (by omega)
        (fun _ h _ _ eq => mul_right_cancel₀ h eq) pure)
  · refine ⟨e,fun t => ?_⟩
    have pure := force_pure T (E.prod P) M (D.coprod L) rightLaw hCap (by rw [finrank_prod,dk]; omega) i t
      (fun _ _ eq => Prod.ext (mul_left_cancel₀ e (congrArg Prod.fst eq)) (regular (congrArg Prod.snd eq)))
    exact leftCap (RegularColumnCut.cut T (E.prod P) M (D.coprod L) rightLaw dh hCap (by omega)
      (fun _ h _ _ eq => mul_right_cancel₀ h eq) pure)

#print axioms both
end
end SepticLiveColumn

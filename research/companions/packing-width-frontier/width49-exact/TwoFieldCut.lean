import RegularColumnCut

namespace TwoFieldCut
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k a b : ℕ} {K H R : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] K) (T : V k→ₗ[F] H) (P : V k→ₗ[F] R)
    (D : K→ₗ[F] V k) (M : H→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+M (T x*T y)+L (P x*P y)=x*y)

include law in
private theorem excludes_axis (dK : finrank F K=2*a) (dH : finrank F H=2*b) (room : a+b<k)
    (capH : ¬PackA (b+1) H) (capKR : ¬PackA (k-b) (K×R)) (capHR : ¬PackA (k-a) (H×R))
    (pure : a+b≤finrank F (ker P)) (i : Fin k) (live : E (unit i)≠0) (zero : T (unit i)=0) : False := by
  have leftLaw (x y) : D (E x*E y)+(M.coprod L) ((T.prod P) x*(T.prod P) y)=x*y :=
    (add_assoc ..).symm.trans (law x y)
  have rightLaw (x y) : M (T x*T y)+(D.coprod L) ((E.prod P) x*(E.prod P) y)=x*y := by
    change M _+(D _+L _)=_
    rw [add_left_comm]; exact leftLaw x y
  have thin : finrank F (ker (E.prod P))<b := by
    by_contra! big
    exact capKR (RegularColumnCut.cut T (E.prod P) M (D.coprod L) rightLaw dH capH (by omega)
      (fun _ h _ _ eq => mul_right_cancel₀ h eq) big)
  have rb := FactorRankBounds.bounds E (T.prod P) D (M.coprod L) leftLaw (n:=k-a-1)
    (by rwa [show k-a-1+1=k-a by omega])
  have rd := D.finrank_range_add_finrank_ker
  let G := E.comp (ker P).subtype
  let f := ((ker P).subtype.comp (ker G).subtype).codRestrict (ker (E.prod P)) (fun x =>
    Prod.ext (show E x.val.val=0 from x.property) (show P x.val.val=0 from x.val.property))
  have inj : Function.Injective f := by intro x y eq; exact Subtype.ext (Subtype.ext (congrArg (fun w : ker (E.prod P) => w.val) eq))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have ranks := G.finrank_range_add_finrank_ker
  have hn : unit i≠0 := by intro h; have := congrFun h i; simp [unit] at this
  have line := RegularColumnCut.image_bound (range G) D (E (unit i))
    (fun _ _ eq => mul_right_cancel₀ live eq) (Submodule.span F {unit i}) (by
      rintro _ ⟨u,rfl⟩
      have hp : P u.val=0 := u.property
      have h := law u.val (unit i)
      simp only [hp,zero,mul_zero,zero_mul,map_zero,add_zero,SmallFieldGroup.supported_mul] at h
      change D (E u.val*E (unit i))∈_
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [finrank_span_singleton hn] at line
  omega

include law in
/-- If deleting either even field would leave too few channels, then a pure
subspace of dimension equal to the combined half-degree forces the full
complement to recover all remaining channels. -/
theorem cut (dK : finrank F K=2*a) (dH : finrank F H=2*b) (room : a+b<k)
    (capK : ¬PackA (a+1) K) (capH : ¬PackA (b+1) H) (capKH : ¬PackA (a+b+1) (K×H))
    (capKR : ¬PackA (k-b) (K×R)) (capHR : ¬PackA (k-a) (H×R))
    (pure : a+b≤finrank F (ker P)) : PackA (k-(a+b)) R := by
  have swapped (x y) : M (T x*T y)+D (E x*E y)+L (P x*P y)=x*y := by rw [add_comm (M _)]; exact law x y
  apply RegularColumnCut.cut (E.prod T) P (D.coprod M) L law _ capKH room _ pure
  · rw [finrank_prod,dK,dH]; omega
  · intro i nz
    have ne : E (unit i)≠0 ∧ T (unit i)≠0 := by
      by_cases left : E (unit i)=0
      · by_cases right : T (unit i)=0
        · exact (nz (Prod.ext left right)).elim
        · exact (excludes_axis T E P M D L swapped dH dK (by omega) capK capHR capKR
            (by rwa [add_comm b a]) i right left).elim
      · exact ⟨left,fun right => excludes_axis E T P D M L law dK dH room capH capKR capHR pure i left right⟩
    intro x y eq
    exact Prod.ext (mul_right_cancel₀ ne.1 (congrArg Prod.fst eq))
      (mul_right_cancel₀ ne.2 (congrArg Prod.snd eq))

#print axioms cut
end
end TwoFieldCut

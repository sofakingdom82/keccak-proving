import OneSharedLine

namespace RegularColumnCut
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit

/-- Multiplication injective on a subspace can lose at most the decoder's
kernel dimension. This works for a regular element in a product algebra. -/
theorem image_bound {Q W : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : Submodule F Q) (D : Q→ₗ[F] W) (z : Q) (reg : Function.Injective (fun q : Q => q*z))
    (S : Submodule F W) (into : ∀ t∈T,D (t*z)∈S) : finrank F T≤finrank F (ker D)+finrank F S := by
  let M := (LinearMap.mulRight F z).comp T.subtype
  let G := (D.comp M).codRestrict S (fun t => into t.val t.property)
  let f := (M.comp (ker G).subtype).codRestrict (ker D) (fun x => congrArg Subtype.val x.property)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (reg (congrArg Subtype.val h)))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have dim := G.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le (range G)
  omega

variable {k a : ℕ} {Q R : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
/-- A version of playfaculty's field cut for a factor that can have zero
divisors. The only cancellation required is by the nonzero encoder columns. -/
theorem cut (deg : finrank F Q=2*a) (small : ¬PackA (a+1) Q) (lt : a<k)
    (reg : ∀ i,E (unit i)≠0 → Function.Injective (fun z : Q => z*E (unit i)))
    (pure : a≤finrank F (ker P)) : PackA (k-a) R := by
  classical
  by_contra cap
  have rb := FactorRankBounds.bounds E P D L law (n:=k-a-1) (by rwa [show k-a-1+1=k-a by omega])
  have rd := D.finrank_range_add_finrank_ker
  let T := (ker P).map E
  have ei : Function.Injective (E.comp (ker P).subtype) := by
    intro x y h
    have eq := congrArg (fun q : Q => D (q*E 1)) h
    have hx : P x.val=0 := x.property
    have hy : P y.val=0 := y.property
    have h1 := law x.val 1
    have h2 := law y.val 1
    simp only [hx,hy,zero_mul,map_zero,add_zero,mul_one] at h1 h2
    exact Subtype.ext (h1.symm.trans (eq.trans h2))
  have dimT : finrank F T=finrank F (ker P) := by
    have eq := LinearMap.finrank_range_of_inj ei
    rwa [LinearMap.range_comp,Submodule.range_subtype] at eq
  let p := fun i => E (unit i)≠0
  let S := space p
  have off (i) (hi : ¬p i) : E (unit i)=0 := not_not.mp hi
  have diag (i) (x : ker P) : D (E x.val*E (unit i))=x.val i • unit i := by
    have h := law x.val (unit i)
    simpa only [show P x.val=0 from x.property,zero_mul,map_zero,add_zero,SmallFieldGroup.supported_mul] using h
  have detects (i : Fin k) (hi : p i) : unit i∈range D := by
    by_contra missing
    have kill (t) (ht : t∈T) : D (t*E (unit i))∈(⊥ : Submodule F (V k)) := by
      obtain ⟨u,hu,rfl⟩ := ht
      rw [Submodule.mem_bot,diag i ⟨u,hu⟩]
      have bits := (by decide : ∀ b : F,b=0 ∨ b=1) (u i)
      rcases bits with zero|one
      · change u i • unit i=0
        rw [zero,zero_smul]
      · exact (missing ⟨_,by simpa [one] using diag i ⟨u,hu⟩⟩).elim
    have le := image_bound T D _ (reg i hi) ⊥ kill
    rw [finrank_bot] at le
    omega
  have contain : S≤range D := SmallFieldGroup.space_le _ detects
  have er : range E ≤ S.map E := by
    rintro _ ⟨x,rfl⟩
    have sil : x-mask p x∈space (fun i => ¬p i) := by
      intro i h
      simp [mask_apply,show p i from not_not.mp h]
    have killed := CoordinatePartition.from_units (fun i => ¬p i) E off (x-mask p x) sil
    exact ⟨mask p x,(fun i h => by simp [mask_apply,h]),by rwa [map_sub,sub_eq_zero,eq_comm] at killed⟩
  have ed := (Submodule.finrank_mono er).trans (Submodule.finrank_map_le E S)
  obtain ⟨i,hi⟩ : ∃ i,p i := by
    by_contra! h
    have eq : S=⊥ := eq_bot_iff.mpr fun x hx => (Submodule.mem_bot F).mpr (funext fun i => hx i (h i))
    rw [eq,finrank_bot] at ed
    omega
  have hn : unit i≠0 := by intro h; have := congrFun h i; simp [unit] at this
  have line := image_bound T D _ (reg i hi) (Submodule.span F {unit i}) (by
    rintro _ ⟨u,hu,rfl⟩
    rw [diag i ⟨u,hu⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [finrank_span_singleton hn] at line
  have ds := Submodule.finrank_mono contain
  have size : finrank F S=a+1 := by omega
  have inc : ker P≤S := by
    intro x hx i silent
    have h := congrFun (diag i ⟨x,hx⟩) i
    simpa [off i silent,unit] using h.symm
  let H := P.comp S.subtype
  let incl := ((ker P).inclusion inc).codRestrict (ker H) (fun x => x.property)
  have inj : Function.Injective incl := by
    intro x y h
    exact Subtype.ext (congrArg (fun v : ker H => v.val.val) h)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have total := H.finrank_range_add_finrank_ker
  have narrow : finrank F (S.map P)≤1 := by
    have eq : range H=S.map P := by rw [show H=P.comp S.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
    rw [←eq]; omega
  have recovered := OneSharedOutput.retain E P D L law p off size small narrow
  rw [show k-(a+1)+1=k-a by omega] at recovered
  exact cap recovered

#print axioms cut
end
end RegularColumnCut

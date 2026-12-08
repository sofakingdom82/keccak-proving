import OneSharedOutput

namespace OneSharedOutput
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k s : ℕ} {Q R : Type} [CommRing Q] [Algebra F Q] [CommRing R] [Algebra F R] [FiniteDimensional F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem retain (p : Fin k→Prop) (off : ∀ i,¬p i → E (unit i)=0)
    (dim : finrank F (space p)=s) (cap : ¬PackA s Q) (line : finrank F ((space p).map P)≤1) :
    PackA (k-s+1) R := by
  classical
  let S := space p
  have some : ∃ a,p a ∧ P (unit a)≠0 := by
    by_contra! no
    apply cap
    apply from_subspace S (E.comp S.subtype) D _ dim.ge
    intro x y
    have z := CoordinatePartition.from_units p P no x.val x.property
    simpa [z] using law x.val y.val
  obtain ⟨a,pa,live⟩ := some
  let v := P (unit a)
  let T := S.map P
  let z : T := ⟨v,unit a,SmallFieldGroup.unit_mem pa,rfl⟩
  have nz : z≠0 := fun h => live (congrArg Subtype.val h)
  have pos : 0<finrank F T := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨z,nz⟩
  have one : finrank F T=1 := by change finrank F T≤1 at line; omega
  have narrow (x : S) : P x.val=0 ∨ P x.val=v := by
    let w : T := ⟨_,x.val,x.property,rfl⟩
    obtain ⟨c,eq⟩ := exists_smul_eq_of_finrank_eq_one one nz w
    have bits (b : F) : b=0 ∨ b=1 := by revert b; decide
    rcases bits c with rfl|rfl
    · exact Or.inl (congrArg Subtype.val (by simpa using eq.symm : w=0))
    · exact Or.inr (congrArg Subtype.val (by simpa using eq.symm : w=z))
  have marked : ∃ l,p l ∧ L (v*v) l≠0 := by
    by_contra! no
    apply cap
    apply from_subspace S (E.comp S.subtype) ((mask p).comp D) _ dim.ge
    intro x y
    have kill : mask p (L (v*v))=0 := by
      funext i; by_cases h : p i <;> simp [mask_apply,h,no i]
    have zero : mask p (L (P x.val*P y.val))=0 := by
      rcases narrow x with t|t <;> rcases narrow y with u|u <;> simp [t,u,kill]
    have eq := congrArg (mask p) (law x.val y.val)
    rwa [map_add,zero,add_zero,CoordinatePartition.same p _ _ x.property] at eq
  obtain ⟨l,pl,nl⟩ := marked
  have bits (b : F) : b=0 ∨ b=1 := by revert b; decide
  rw [←dim]
  exact recover E P D L law p a l pa pl off ((bits _).resolve_left nl)
#print axioms retain
end
end OneSharedOutput

import SurjectiveFieldShare

namespace HyperplaneFieldShare
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
abbrev silent (L : R→ₗ[F] V k) := (range L).dualAnnihilator

include law in
theorem read (f : silent L) (x y : V k) : f.val (D (E x*E y))=f.val (x*y) := by
  have kill : range L≤ker f.val := (range L).mem_dualAnnihilator f.val |>.mp f.property
  have eq := congrArg f.val (law x y)
  rwa [map_add,show f.val (L (P x*P y))=0 from kill ⟨_,rfl⟩,add_zero] at eq

include law in
private theorem faithful (f : silent L) (nz : f≠0) : f.val.comp D≠0 := by
  intro h
  apply nz
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have eq := read E P D L law f x 1
  have z := LinearMap.congr_fun h (E x*E 1)
  simpa using eq.symm.trans z

theorem line_eq {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {S : Submodule F X} (one : finrank F S=1) {a b : S} (na : a≠0) (nb : b≠0) : a=b := by
  obtain ⟨c,eq⟩ := exists_smul_eq_of_finrank_eq_one one na b
  have bits (x : F) : x=0 ∨ x=1 := by revert x; decide
  rcases bits c with rfl|rfl
  · exact (nb (by simpa using eq.symm)).elim
  · simpa using eq

/-- A functional vanishing on a live basis column induces a nonzero annihilator
of the encoder image by multiplication with that column. -/
def block (f : silent L) (i : Fin k) :=
  (f.val.comp D).comp (Algebra.lmul F Q (E (unit i)))

include law in
theorem blocked (f : silent L) (i : Fin k) (zero : f.val (unit i)=0) :
    block E D L f i∈(range E).dualAnnihilator := by
  apply (range E).mem_dualAnnihilator _ |>.mpr
  rintro _ ⟨y,rfl⟩
  change f.val (D (E (unit i)*E y))=0
  rw [read E P D L law,mul_comm,SmallFieldGroup.supported_mul,map_smul,zero,smul_zero]

include law in
theorem active (f : silent L) (nz : f≠0) (i : Fin k) (live : E (unit i)≠0) :
    block E D L f i≠0 := by
  intro z
  apply faithful E P D L law f nz
  apply LinearMap.ext
  intro a
  have h := LinearMap.congr_fun z (a/E (unit i))
  change f.val (D (E (unit i)*(a/E (unit i))))=0 at h
  rwa [mul_comm,div_mul_cancel₀ _ live] at h

include law in
theorem same_column (hyper : finrank F (range E)+1=finrank F Q) (f : silent L) (nz : f≠0)
    (i j : Fin k) (zi : f.val (unit i)=0) (zj : f.val (unit j)=0)
    (li : E (unit i)≠0) (lj : E (unit j)≠0) : E (unit i)=E (unit j) := by
  have dims := Subspace.finrank_add_finrank_dualAnnihilator_eq (range E)
  let u : (range E).dualAnnihilator := ⟨_,blocked E P D L law f i zi⟩
  let v : (range E).dualAnnihilator := ⟨_,blocked E P D L law f j zj⟩
  have eq : u=v := line_eq (by omega) (fun z => active E P D L law f nz i li (congrArg Subtype.val z))
    (fun z => active E P D L law f nz j lj (congrArg Subtype.val z))
  by_contra diff
  apply faithful E P D L law f nz
  apply LinearMap.ext
  intro a
  let w := a/(E (unit i)-E (unit j))
  have h := LinearMap.congr_fun (congrArg Subtype.val eq) w
  change f.val (D (E (unit i)*w))=f.val (D (E (unit j)*w)) at h
  have z : f.val (D ((E (unit i)-E (unit j))*w))=0 := by rw [sub_mul,map_sub,map_sub,h,sub_self]
  rwa [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)] at z

#print axioms same_column
end
end HyperplaneFieldShare

import PackingOddDegree23

namespace OneSharedOutput
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [CommRing Q] [Algebra F Q] [CommRing R] [Algebra F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
/-- A detected square on the active coordinates lets the complementary algebra retain one
additional channel alongside all coordinates where the first encoder vanishes. -/
theorem recover (p : Fin k→Prop) (a l : Fin k) (pa : p a) (pl : p l)
    (off : ∀ i,¬p i → E (unit i)=0) (detected : L (P (unit a)*P (unit a)) l=1) :
    PackA (k-finrank F (space p)+1) R := by
  classical
  let keep := fun i => ¬p i ∨ i=a
  let S := space keep
  let u := unit a
  let w := D (E u*E u)
  let fix := (LinearMap.id : V k→ₗ[F] V k)+(LinearMap.proj l).smulRight w
  have filter : Finset.univ.filter keep=insert a (Finset.univ.filter fun i => ¬p i) := by
    ext i; simp [keep,or_comm]
  have dim := CoordinatePartition.dims p
  have room : k-finrank F (space p)+1≤finrank F S := by
    change _≤finrank F (space keep)
    rw [ResidualCoordinates.dim keep,filter,Finset.card_insert_of_notMem (by simpa using pa),←ResidualCoordinates.dim]
    omega
  have enc (x : S) : E x.val=x.val a • E u := by
    let v := x.val-x.val a • u
    have vt : v∈space (fun i => ¬p i) := by
      intro i h
      have pi : p i := not_not.mp h
      by_cases eq : i=a
      · subst i; simp [v,u,unit]
      · have z := x.property i (show ¬keep i from not_or.mpr ⟨not_not.mpr pi,eq⟩)
        simp [v,u,unit,eq,Ne.symm eq,z]
    have killed := CoordinatePartition.from_units (fun i => ¬p i) E off v vt
    change E (x.val-x.val a • u)=0 at killed
    rwa [map_sub,map_smul,sub_eq_zero] at killed
  have unitSq : u*u=u := by
    funext i; by_cases eq : i=a
    · subst i; simp [u,unit]
    · simp [u,unit,eq,Ne.symm eq]
  have scale : w l+1=u l := by
    have h := congrFun (law u u) l
    change w l+L (P u*P u) l=(u*u) l at h
    rwa [unitSq,detected] at h
  apply from_subspace S (P.comp S.subtype) (fix.comp L) _ room
  intro x y
  let c := x.val a*y.val a
  have eq : c • w+L (P x.val*P y.val)=x.val*y.val := by
    simpa only [enc,smul_mul_assoc,mul_smul_comm,map_smul,smul_smul,c,w,mul_comm (y.val a) (x.val a)] using law x.val y.val
  have ul : (x.val*y.val) l=c*u l := by
    by_cases same : l=a
    · subst l; simp [c,u,unit]
    · have hx := x.property l (show ¬keep l from not_or.mpr ⟨not_not.mpr pl,same⟩)
      simp [u,unit,same,Ne.symm same,Pi.mul_apply,hx]
  have sample := congrFun eq l
  change c*w l+L (P x.val*P y.val) l=(x.val*y.val) l at sample
  rw [ul,←scale,mul_add,mul_one] at sample
  have bit := add_left_cancel sample
  change L (P x.val*P y.val)+L (P x.val*P y.val) l • w=_
  rw [bit,add_comm]; exact eq
#print axioms recover
end
end OneSharedOutput

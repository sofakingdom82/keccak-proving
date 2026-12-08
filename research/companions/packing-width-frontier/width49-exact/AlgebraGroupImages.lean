import ThreeGroupDimension
import FieldSubsetCoordinates

/- The group image argument for an arbitrary shared commutative algebra. -/
namespace AlgebraGroupImages
noncomputable section
open Module LinearMap OddAlgebraRelations CoordinatePartition LocalAlgebraSplit
abbrev I := Fin 3
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
variable {Q : Type} [CommRing Q] [Algebra F Q] [FiniteDimensional F Q]
variable {k : ℕ} (E : V k→ₗ[F] Q) (P : V k→ₗ[F] (∀ j,K j))
    (D : Q→ₗ[F] V k) (L : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
variable (pick : Fin k→I) (only : ∀ i j,j≠pick i → P (unit i) j=0)

def group (j : I) := space (fun i => pick i=j)
def image (j : I) := (group pick j).map E

include only in
theorem outside {j t : I} (ne : t≠j) {x : V k} (hx : x∈group pick j) : P x t=0 := by
  apply CoordinatePartition.from_units (fun i => pick i=j) ((LinearMap.proj t).comp P) _ x hx
  intro i hi
  exact only i t (hi ▸ ne)

include law only in
theorem cross {i j : I} (ne : i≠j) {v w : Q} (hv : v∈image E pick i) (hw : w∈image E pick j) : v*w∈ker D := by
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨y,hy,rfl⟩ := hw
  have nil : P x*P y=0 := by
    funext t
    by_cases eq : t=i
    · subst t; simp [Pi.mul_apply,outside P pick only ne hy]
    · simp [Pi.mul_apply,outside P pick only eq hx]
  have sep : x*y=0 := by
    funext t
    by_cases eq : pick t=i
    · simp [Pi.mul_apply,hy t (fun h => ne (eq.symm.trans h))]
    · simp [Pi.mul_apply,hx t eq]
  simpa [nil,sep] using law x y

include law only in
theorem price (j : I) (g : ℕ) (single : ¬PackA (g+1) (K j)) :
    finrank F (group pick j) ≤ g+finrank F (image E pick j) := by
  let S := group pick j
  let G := E.comp S.subtype
  let U := S ⊓ ker E
  let inc : ker G →ₗ[F] U := (S.subtype.comp (ker G).subtype).codRestrict U
    (fun x => ⟨x.val.property,x.property⟩)
  have inj : Function.Injective inc := by
    intro x y eq
    have h : x.val.val=y.val.val := congrArg (fun z : U => z.val) eq
    exact Subtype.ext (Subtype.ext h)
  have dimIncl := finrank_le_finrank_of_injective inj
  have dim := G.finrank_range_add_finrank_ker
  have h : range G=image E pick j := by
    rw [show G=E.comp S.subtype from rfl,range_comp,Submodule.range_subtype]; rfl
  rw [h] at dim
  change finrank F S≤g+finrank F (image E pick j)
  change _+_=finrank F S at dim
  by_contra! tooHigh
  apply single
  let M := L.comp (LinearMap.single F K j)
  let T := (LinearMap.proj j).comp P
  apply from_subspace U (T.comp U.subtype) M _ (by omega)
  intro x y
  have z : E x.val=0 := x.property.2
  have h := law x.val y.val
  rw [z,zero_mul,map_zero,zero_add] at h
  rw [←h]
  change L (Pi.single j (T x.val*T y.val))=L _
  congr 1
  funext t
  by_cases eq : t=j
  · subst t; simp [T]
  · simp [Pi.single_eq_of_ne eq,Pi.mul_apply,outside P pick only eq x.property.1]

theorem spans : range E ≤ image E pick 0 ⊔ image E pick 1 ⊔ image E pick 2 := by
  let S := image E pick 0 ⊔ image E pick 1 ⊔ image E pick 2
  have mem (i : Fin k) : E (unit i)∈S := by
    have belongs : E (unit i)∈image E pick (pick i) :=
      ⟨unit i,SmallFieldGroup.unit_mem (show pick i=pick i from rfl),rfl⟩
    generalize pick i=j at belongs
    fin_cases j
    · exact (le_sup_left.trans le_sup_left : image E pick 0≤S) belongs
    · exact (le_sup_right.trans le_sup_left : image E pick 1≤S) belongs
    · exact (le_sup_right : image E pick 2≤S) belongs
  rintro _ ⟨x,rfl⟩
  rw [←sum_unit x,map_sum]
  apply S.sum_mem; intro i _
  rw [map_smul]; exact S.smul_mem _ (mem i)

#print axioms price
#print axioms spans
end
end AlgebraGroupImages

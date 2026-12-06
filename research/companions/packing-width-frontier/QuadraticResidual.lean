import QuadraticScalar
namespace QuadraticResidual
noncomputable section
open LinearMap Module OddAlgebraRelations
variable {k : ℕ} {A R : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]

def norm {S : Type} [CommRing S] (x y : S) := x*x+x*y+y*y
def rotate {S : Type} [Add S] (w : S×S) := (w.2,w.1+w.2)

/-- The paired inputs that cancel on the quadratic part inject into the two
residual copies. Each coordinate's nonzero indicator is read from a norm. -/
theorem reduce (t : A) (root : t*t+t+1=0) (P : V k→ₗ[F] A) (E : V k→ₗ[F] R)
    (L : A→ₗ[F] V k) (D : R→ₗ[F] V k)
    (law : ∀ x y,L (P x*P y)+D (E x*E y)=x*y) :
    ∃ W : Submodule F (V k×V k),
      2*k≤finrank F A+finrank F W ∧
      (∀ w∈W,rotate w∈W) ∧
      Function.Injective ((E.prodMap E).comp W.subtype) ∧
      ∀ (w : W), D (norm (E w.val.1) (E w.val.2))=norm w.val.1 w.val.2 := by
  let M := P.coprod ((Algebra.lmul F A t).comp P)
  let W := ker M
  have two : (2:A)=0 := by
    calc (2:A) = algebraMap F A (1+1) := by rw [map_add,map_one]; ring
         _ = 0 := by rw [show (1:F)+1=0 by decide,map_zero]
  have equal (w : V k×V k) (hw : w∈W) : P w.1=t*P w.2 := by
    have z : P w.1+t*P w.2=0 := hw
    linear_combination z-(t*P w.2)*two
  have left (w : W) : norm (P w.val.1) (P w.val.2)=0 := by
    unfold norm; rw [equal w.val w.property]
    linear_combination (P w.val.2)^2*root
  have recovers (w : W) : D (norm (E w.val.1) (E w.val.2))=norm w.val.1 w.val.2 := by
    have first := law w.val.1 w.val.1
    have cross := law w.val.1 w.val.2
    have last := law w.val.2 w.val.2
    have h := congrArg L (left w)
    simp only [norm,map_add,map_zero] at h ⊢
    abel_nf at first cross last h ⊢
    linear_combination first+cross+last-h
  refine ⟨W,?_,?_,?_,recovers⟩
  · have size := M.finrank_range_add_finrank_ker
    rw [Module.finrank_prod,finrank_fin_fun] at size
    have le := Submodule.finrank_le (range M)
    change 2*k≤finrank F A+finrank F (ker M)
    omega
  · intro w hw
    change P w.2+t*P (w.1+w.2)=0
    rw [map_add,equal w hw]
    linear_combination P w.2*root
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hz
    have zero : (E w.val.1,E w.val.2)=(0,0) := hz
    have h := recovers w
    have ex : E w.val.1=0 := congrArg Prod.fst zero
    have ey : E w.val.2=0 := congrArg Prod.snd zero
    rw [ex,ey] at h
    simp only [norm,zero_mul,add_zero,map_zero] at h
    have anis (x y : F) (he : 0=x*x+x*y+y*y) : x=0 ∧ y=0 := by revert x y; decide
    have bits (i : Fin k) := anis _ _ (congrFun h i)
    exact (Submodule.mem_bot F).mpr (Subtype.ext (Prod.ext
      (funext fun i => (bits i).1) (funext fun i => (bits i).2)))

#print axioms reduce
end
end QuadraticResidual

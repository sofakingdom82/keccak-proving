import PackingFourFactors
namespace QuadraticScalar
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
/-- A root of T²+T+1 in the ambient binary algebra forces two dimensions
per channel. This argument allows arbitrary products and nilpotents. -/
theorem bound {k : ℕ} {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    (t : A) (quadratic : t*t+t+1=0) (pack : PackA k A) : 2*k≤finrank F A := by
  obtain ⟨E,D,law⟩ := pack
  let M := E.coprod ((Algebra.lmul F A t).comp E)
  have two : (2:A)=0 := by
    calc (2:A) = algebraMap F A (1+1) := by rw [map_add,map_one]; ring
         _ = 0 := by rw [show (1:F)+1=0 by decide,map_zero]
  have anisotropic (x y : F) (h : x*x+x*y+y*y=0) : x=0 ∧ y=0 := by revert x y; decide
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨x,y⟩ hz
    have z : E x+t*E y=0 := hz
    have equal : E x=t*E y := by linear_combination z-(t*E y)*two
    have norm : E x*E x+E x*E y+E y*E y=0 := by
      rw [equal]; linear_combination E y^2*quadratic
    have eq := congrArg D norm
    rw [map_add,map_add,law,law,law,map_zero] at eq
    have coords (i : Fin k) := anisotropic (x i) (y i) (congrFun eq i)
    exact (Submodule.mem_bot F).mpr (Prod.ext (funext fun i => (coords i).1) (funext fun i => (coords i).2))
  have dims := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,finrank_fin_fun] at dims
  omega
#print axioms bound
end
end QuadraticScalar

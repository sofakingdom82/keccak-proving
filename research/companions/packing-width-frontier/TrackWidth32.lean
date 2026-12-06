import PackingWidth

namespace TrackWidth32
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

/-- The project's two bundled linear maps, polynomial degree bound, and full coordinatewise recovery law. -/
theorem model (k d : ℕ) :
    (∃ (emb : (Fin k → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
       (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
       (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v) ↔ Pack k d := by
  constructor
  · rintro ⟨emb,proj,bound,law⟩
    exact ⟨emb,proj,⟨emb.map_add,fun u => (degree_lt_iff_coeff_zero _ _).mp (bound u),
      fun u v i => congrFun (law u v) i⟩,proj.map_add⟩
  · rintro ⟨emb,proj,⟨lin,bound,law⟩,dec⟩
    exact ⟨linearize emb lin,linearize proj dec,fun u => (degree_lt_iff_coeff_zero _ _).mpr (bound u),
      fun u v => funext (law u v)⟩

theorem exact32 (d : ℕ) :
    (∃ (emb : (Fin 32 → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
       (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin 32 → ZMod 2)),
       (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v) ↔ 52 ≤ d :=
  (model 32 d).trans (IndependentFrontier.exact32 d)

end TrackWidth32
#print axioms TrackWidth32.exact32

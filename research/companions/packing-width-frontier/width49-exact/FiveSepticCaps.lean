import IsolatedSeptic
import EvenOddTriple
import QuadraticOddTriple

namespace FiveSepticCaps
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
open IsolatedSeptic (I)
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
abbrev Odd (K : I→Type) := (j : Fin 3)→K (.inr j)

theorem single (seven : ∀ j,finrank F (K (.inr j))=7) (j : Fin 3) : ¬PackA 4 (K (.inr j)) := by
  rintro ⟨E,D,h⟩
  let i : Fin 4 := 0
  have live : E (unit i)≠0 := by
    intro z
    have eq := congrFun (h (unit i) (unit i)) i
    simp [z,unit] at eq
  let enc : V 4→ₗ[F] (Unit→K (.inr j)) := LinearMap.pi fun _ => E
  let dec := D.comp (LinearMap.proj () : (Unit→K (.inr j))→ₗ[F] K (.inr j))
  have dim : finrank F (Unit→K (.inr j))+1=2*4 := by rw [finrank_pi_fintype]; simp [seven]
  have bad := FieldProductColumns.bound enc dec (fun x y => h x y) dim i (fun _ => live)
  simp at bad

theorem triple (seven : ∀ j,finrank F (K (.inr j))=7) : ¬PackA 11 (Odd K) :=
  ThreeOddFields.exclude (K:=fun j => K (.inr j)) (fun _ => 3) seven (single seven) (by decide) (by decide)

private def pos (q : Fin 2) : Fin 4→I := Fin.cases (.inl q) (.inr ·)
private def four (q : Fin 2) : ((i : Fin 4)→K (pos q i)) ≃+* (K (.inl q)×Odd K) where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem four_cap (seven : ∀ j,finrank F (K (.inr j))=7) (q : Fin 2) {d : ℕ}
    (dim : finrank F (K (.inl q))=2*d) (small : d=1 ∨ d=2) : ¬PackA (d+11) (K (.inl q)×Odd K) := by
  intro packed
  let G (i : Fin 4) := K (pos q i)
  have pack := ExceptionalResidues.via_equiv (four (K:=K) q).symm packed
  have cap (j : Fin 3) : ¬PackA (3+(d+1)) (G 0×G j.succ) := by
    intro p
    change PackA (3+(d+1)) (K (.inl q)×K (.inr j)) at p
    obtain ⟨w,hw⟩ := EvenDegreeScalar.field_root (K (.inl q)) dim
    have bd := PrimeNormDescent.bound (A:=K (.inl q)) (K:=K (.inr j)) w hw (by rw [seven]; decide) (by rw [seven]) p
    rw [dim,seven] at bd; omega
  rcases small with rfl|rfl
  · exact QuadraticOddTriple.exclude (K:=G) (fun _ => 3) (by decide) (by decide) dim seven (single seven) cap pack
  · exact EvenOddTriple.exclude (K:=G) (s:=3) (fun _ => 3) (by decide) (by decide) (by decide) dim seven (single seven) cap pack

#print axioms four_cap
end
end FiveSepticCaps

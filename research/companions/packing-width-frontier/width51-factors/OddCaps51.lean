import FiveSepticCaps
import OcticFourFields

namespace OddCaps51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
open IsolatedSeptic (I)
open FiveSepticCaps (Odd)
variable {J A : Type} [Field J] [Algebra F J] [FiniteDimensional F J]
    [CommRing A] [Algebra F A] [FiniteDimensional F A]

theorem mixed {k : ℕ} (t : A) (root : t*t+t+1=0) (degree : finrank F J=7 ∨ finrank F J=9 ∨ finrank F J=11)
    (pack : PackA k (A×J)) : 2*k≤finrank F A+finrank F J := by
  apply PrimeNormDescent.by_frame t root (by rcases degree with h|h|h <;> rw [h]) _ pack
  intro W full
  rcases degree with d|d|d
  · exact PrimeNormDescent.frame W (m:=2) d (by decide) (by rw [d]; decide) full
  · exact CompositeNormDescent.small W (Or.inl d) full
  · exact PrimeNormDescent.frame W (m:=4) d (by decide) (by rw [d]; decide) full

theorem single {g : ℕ} (degree : finrank F J=2*g+1) (big : 3≤g) : ¬PackA (g+1) J := by
  rintro ⟨E,D,h⟩
  let i : Fin (g+1) := 0
  have live : E (unit i)≠0 := by
    intro z
    have eq := congrFun (h (unit i) (unit i)) i
    simp [z,unit] at eq
  let enc : V (g+1)→ₗ[F] (Unit→J) := LinearMap.pi fun _ => E
  let dec := D.comp (LinearMap.proj () : (Unit→J)→ₗ[F] J)
  have dim : finrank F (Unit→J)+1=2*(g+1) := by rw [finrank_pi_fintype]; simp [degree]; omega
  have bad := FieldProductColumns.bound enc dec (fun x y => h x y) dim i (fun _ => live)
  simp at bad; omega

variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
variable (g : Fin 3→ℕ) (degrees : ∀ j,finrank F (K (.inr j))=2*g j+1)
    (small : ∀ j,g j=3 ∨ g j=4 ∨ g j=5)

include degrees small in
theorem triple : ¬PackA ((∑ j,g j)+2) (Odd K) := by
  have big : ∀ j,3≤g j := by intro j; have := small j; omega
  apply ThreeOddFields.exclude (K:=fun i => K (.inr i)) g degrees (fun j => single (degrees j) (big j)) _ rfl
  rw [Fin.sum_univ_three]; have := big 0; have := big 1; have := big 2; omega

private def pos (q : Fin 2) : Fin 4→I := Fin.cases (.inl q) (.inr ·)
private def four (q : Fin 2) : ((i : Fin 4)→K (pos q i)) ≃+* (K (.inl q)×Odd K) where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl


include degrees small in
theorem four_cap (q : Fin 2) {d : ℕ} (dim : finrank F (K (.inl q))=2*d) (rangeD : 1≤d ∧ d≤4) :
    ¬PackA ((∑ j,g j)+d+2) (K (.inl q)×Odd K) := by
  intro packed
  let G (i : Fin 4) := K (pos q i)
  have pack := ExceptionalResidues.via_equiv (four (K:=K) q).symm packed
  have big (j : Fin 3) : 3≤g j := by have := small j; omega
  have one (j : Fin 3) : ¬PackA (g j+1) (G j.succ) := single (degrees j) (big j)
  have pair (j : Fin 3) : ¬PackA (g j+(d+1)) (G 0×G j.succ) := by
    intro p
    change PackA (g j+(d+1)) (K (.inl q)×K (.inr j)) at p
    obtain ⟨w,hw⟩ := EvenDegreeScalar.field_root (K (.inl q)) dim
    have deg := degrees j
    have opts := small j
    have cap := mixed w hw (show finrank F (K (.inr j))=7 ∨ finrank F (K (.inr j))=9 ∨ finrank F (K (.inr j))=11 by omega) p
    omega
  have wide : 7<(∑ j,g j)+2 := by
    rw [Fin.sum_univ_three]; have := big 0; have := big 1; have := big 2; omega
  by_cases eight : d=4
  · have lim := OcticFourFields.bound (K:=G) g big (by change finrank F (K (.inl q))=8; omega) degrees pack
    omega
  by_cases quad : d=1
  · subst d
    exact QuadraticOddTriple.exclude (K:=G) g (by omega) (by rw [Fin.sum_univ_three]; have := big 0; have := big 1; have := big 2; omega) dim degrees one pair pack
  exact EvenOddTriple.exclude (K:=G) (s:=d+1) g (by omega) (by omega) wide (dim.trans (by omega)) degrees one pair pack

#print axioms four_cap
end
end OddCaps51

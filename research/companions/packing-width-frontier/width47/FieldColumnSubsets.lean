import PackingOddDegree23

namespace FieldColumnSubsets
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {ι : Type} [Fintype ι] {K : ι→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)]
    [∀ j,FiniteDimensional F (K j)] {k : ℕ}
abbrev Part (K : ι→Type) (p : ι→Prop) := (j : {i // p i})→K j.val

def takePart (p : ι→Prop) : ((i : ι)→K i)→ₗ[F] Part K p :=
  LinearMap.pi fun j => LinearMap.proj j.val

def putPart (p : ι→Prop) : Part K p→ₗ[F] ((i : ι)→K i) := by
  classical
  exact LinearMap.pi fun i => if h : p i then LinearMap.proj (⟨i,h⟩ : {j // p j}) else 0

/-- In a critical packing, the fields on which a column vanishes must themselves pack
strictly more than half their joint degree when that degree is odd. -/
theorem missing (E : V k→ₗ[F] (∀ j,K j)) (D : (∀ j,K j)→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)=x*y) (size : finrank F (∀ i,K i)+1=2*k)
    (a : Fin k) (p : ι→Prop) [DecidablePred p]
    (column : ∀ j,p j ↔ E (unit a) j=0) (n : ℕ) (small : 2*n<finrank F (Part K p)) :
    PackA (n+1) (Part K p) := by
  classical
  let q := fun j => ¬p j
  let U := (takePart (K:=K) q).comp E
  let V' := (takePart (K:=K) p).comp E
  let B := D.comp (putPart (K:=K) q)
  let C := D.comp (putPart (K:=K) p)
  have recover (x y) : B (U x*U y)+C (V' x*V' y)=x*y := by
    change D _+D _=_
    rw [←map_add,←law]; congr 1
    funext j
    by_cases h : p j <;> simp [U,V',takePart,putPart,q,h,Pi.mul_apply]
  have cancel : Function.Injective (fun z : Part K q => U (unit a)*z) := by
    intro x y e
    funext j
    exact mul_left_cancel₀ (fun z => j.property ((column j.val).mpr z)) (congrFun e j)
  have zero : V' (unit a)=0 := by funext j; exact (column j.val).mp j.property
  have dims : finrank F (Part K q)+finrank F (Part K p)=finrank F (∀ i,K i) := by
    simp only [Part,finrank_pi_fintype]
    rw [←Finset.subtype_univ q,←Finset.subtype_univ p]
    rw [Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=q) (fun i => finrank F (K i)),
      Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=p) (fun i => finrank F (K i)),add_comm]
    exact Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=p) (f:=fun i => finrank F (K i))
  exact ZeroComponents.pack_zero_part U V' B C recover a zero cancel (by omega) small

#print axioms missing
end
end FieldColumnSubsets

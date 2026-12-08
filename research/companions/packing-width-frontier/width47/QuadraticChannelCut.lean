import PackingOddDegree23

namespace QuadraticChannelCut
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R]

private theorem binary_line (T : Submodule F Q) (dim : finrank F T=1) :
    ∃ u : Q,u≠0 ∧ u∈T ∧ ∀ v∈T,v=0 ∨ v=u := by
  obtain ⟨a,na⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank F T)
  have nz : a.val≠0 := fun z => na (Subtype.ext z)
  have eq : Submodule.span F {a.val}=T := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (fun y hy => (Set.mem_singleton_iff.mp hy) ▸ a.property)) (by rw [finrank_span_singleton nz,dim])
  refine ⟨a.val,nz,a.property,?_⟩
  intro v hv
  obtain ⟨b,h⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ hv)
  have bits (c : F) : c=0 ∨ c=1 := by revert c; decide
  rcases bits b with rfl|rfl
  · exact Or.inl (by simpa using h.symm)
  · exact Or.inr (by simpa using h.symm)

/-- One nonzero input encoded entirely on a quadratic field makes that factor
removable at a cost of one channel, regardless of the complementary algebra. -/
theorem cut (degree : finrank F Q=2) (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R)
    (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k) (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)
    (x : V k) (live : x≠0) (off : P x=0) : PackA (k-1) R := by
  classical
  have any : ∃ i,x i≠0 := by by_contra! no; exact live (funext no)
  obtain ⟨i,hi⟩ := any
  have bits (b : F) : b=0 ∨ b=1 := by revert b; decide
  have one := (bits (x i)).resolve_left hi
  let f := (LinearMap.proj i).comp D
  let q := E x
  have reads (y : V k) : f (q*E y)=y i := by
    have value := congrFun (law x y) i
    rw [off,zero_mul,map_zero,add_zero] at value
    change D (E x*E y) i=x i*y i at value
    rwa [one,one_mul] at value
  have unitq : f (q*q)=1 := (reads x).trans one
  have nzq : q≠0 := by intro z; rw [z,zero_mul,map_zero] at unitq; exact zero_ne_one unitq
  have surj : Function.Surjective f := by
    intro b
    rcases bits b with rfl|rfl
    · exact ⟨0,f.map_zero⟩
    · exact ⟨q*q,unitq⟩
  have ranks := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr surj,finrank_top,finrank_self,degree] at ranks
  obtain ⟨u,nu,hu,only⟩ := binary_line (ker f) (by omega)
  let v := u/q
  have qv : q*v=u := by dsimp [v]; field_simp
  have nv : v≠0 := div_ne_zero nu nzq
  have vq : v≠q := by
    intro same
    have h : f (q*q)=0 := (congrArg f (show q*q=u from (congrArg (fun a => q*a) same).symm.trans qv)).trans hu
    exact zero_ne_one (h.symm.trans unitq)
  have mark : f (v*v)=1 := by
    apply (bits _).resolve_left
    intro zero
    rcases only _ zero with impossible|same
    · exact (mul_ne_zero nv nv) impossible
    · exact vq (mul_right_cancel₀ nv (same.trans qv.symm))
  let bit : V k→ₗ[F] F := LinearMap.proj i
  let S := ker bit
  let fix := (LinearMap.id : V k→ₗ[F] V k)-bit.smulRight (D (v*v))
  have restores (y : V k) (hy : y i=0) : fix y=y := by
    change y-y i • D (v*v)=y; rw [hy,zero_smul,sub_zero]
  have vanish : fix (D (v*v))=0 := by
    change D (v*v)-f (v*v) • D (v*v)=0; rw [mark,one_smul,sub_self]
  have small (y : S) : E y.val=0 ∨ E y.val=v := by
    have z : q*E y.val∈ker f := (reads y.val).trans y.property
    rcases only _ z with left|right
    · exact Or.inl ((mul_eq_zero.mp left).resolve_left nzq)
    · exact Or.inr (mul_left_cancel₀ nzq (right.trans qv.symm))
  have onto : Function.Surjective bit := fun b => ⟨fun _ => b,rfl⟩
  have dimS := bit.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto,finrank_top,finrank_self,finrank_fin_fun] at dimS
  apply from_subspace S (P.comp S.subtype) (fix.comp L) _ (by change k-1≤finrank F (ker bit); omega)
  intro y z
  have discard : fix (D (E y.val*E z.val))=0 := by
    rcases small y with ya|ya <;> rcases small z with za|za <;> simp only [ya,za,zero_mul,mul_zero,map_zero,vanish]
  have val := congrArg fix (law y.val z.val)
  rw [map_add,discard,zero_add] at val
  exact val.trans (restores (y.val*z.val) (by change y.val i*z.val i=0; rw [show y.val i=0 from y.property,zero_mul]))

#print axioms cut
end
end QuadraticChannelCut

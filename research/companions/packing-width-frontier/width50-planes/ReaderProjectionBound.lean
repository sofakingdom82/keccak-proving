import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ReaderProjectionBound
noncomputable section
open Module LinearMap
variable {F K A : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [CommRing A] [Algebra F A] [FiniteDimensional F A]
variable {k : Nat}
abbrev Inputs (F : Type) (k : Nat) := Fin k → F

/-- A nonzero field functional pairs sufficiently large subspaces nontrivially.
This is the multiplication pairing used in the width-frontier companion. -/
private theorem orthogonal (f : K→ₗ[F] F) (nf : f≠0) (U V : Submodule F K)
    (zero : ∀ u∈U,∀ v∈V,f (u*v)=0) : finrank F U+finrank F V≤finrank F K := by
  let B : K→ₗ[F] Module.Dual F K := {
    toFun := fun u => f.comp (Algebra.lmul F K u)
    map_add' := by intro u v; ext y; change f ((u+v)*y)=_; rw [add_mul,map_add]; rfl
    map_smul' := by intro s u; ext y; change f ((s • u)*y)=_; rw [smul_mul_assoc,map_smul]; rfl }
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    apply (Submodule.mem_bot F).mpr
    by_contra nz
    apply nf
    ext y
    have eq := LinearMap.congr_fun (show B u=0 from hu) (y/u)
    change f (u*(y/u))=0 at eq
    rwa [show u*(y/u)=y by field_simp] at eq
  have into : range (B.comp U.subtype)≤V.dualAnnihilator := by
    rintro _ ⟨u,rfl⟩
    exact (V.mem_dualAnnihilator _).mpr (zero _ u.property)
  have le := Submodule.finrank_mono into
  have restrictionInj : Function.Injective (B.comp U.subtype) := inj.comp Subtype.val_injective
  rw [finrank_range_of_inj restrictionInj] at le
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  omega

/-- Passing to the kernel of a linear observation loses at most its output dimension. -/
private theorem restriction {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (E : Inputs F k→ₗ[F] K) (G : Inputs F k→ₗ[F] W) :
    finrank F (range E) ≤ finrank F (range (E.comp (ker G).subtype))+finrank F W := by
  let T := E.comp (ker G).subtype
  let s := ((ker G).subtype.comp (ker T).subtype).codRestrict (ker E) (fun x => x.property)
  have si : Function.Injective s := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ker E => z.val) eq))
  have le := Submodule.finrank_le (range s)
  rw [finrank_range_of_inj si] at le
  have eqE := finrank_range_add_finrank_ker E
  have eqG := finrank_range_add_finrank_ker G
  have eqT := finrank_range_add_finrank_ker T
  have cap := Submodule.finrank_le (range G)
  change finrank F (range E)≤finrank F (range T)+finrank F W
  omega

/-- If a decoder functional vanishes on the small factor and its diagonal
bilinear output involves at most two inputs, a nonzero output bounds the
rank of the field projection. -/
theorem two_coordinates (E : Inputs F k→ₗ[F] K) (f : K→ₗ[F] F) (nf : f≠0)
    (i j : Fin k) (away : ∀ x : Inputs F k,x i=0 → x j=0 → ∀ y,f (E x*E y)=0) :
    2*finrank F (range E)≤finrank F K+2 := by
  let G := (LinearMap.proj i : Inputs F k→ₗ[F] F).prod (LinearMap.proj j)
  let T := E.comp (ker G).subtype
  have dim := restriction E G
  have bound := orthogonal f nf (range T) (range E) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have eq : G x.val=0 := x.property
    exact away x.val (congrArg Prod.fst eq) (congrArg Prod.snd eq) y)
  rw [finrank_prod,finrank_self] at dim
  change finrank F (range E)≤finrank F (range T)+(1+1) at dim
  omega

def reader (D : A→ₗ[F] Inputs F k) (i : Fin k) := (LinearMap.proj i).comp D

variable (C : Inputs F k→ₗ[F] A) (E : Inputs F k→ₗ[F] K)
    (D : A→ₗ[F] Inputs F k) (L : K→ₗ[F] Inputs F k)
    (law : ∀ x y,D (C x*C y)+L (E x*E y)=x*y)
    (large : finrank F K+2<2*finrank F (range E))

include law large in
theorem distinct : Function.Injective (reader D) ∧ ∀ i,reader D i≠0 := by
  let u (i : Fin k) : Inputs F k := Pi.single i 1
  have one (i : Fin k) : u i i=1 := by simp [u]
  have off {i j : Fin k} (ne : i≠j) : u i j=0 := by simp [u,ne.symm]
  constructor
  · intro i j same
    by_contra ne
    let f := reader L i-reader L j
    have killed (z : A) : D z i=D z j := LinearMap.congr_fun same z
    have paired (x y : Inputs F k) : f (E x*E y)=x i*y i-x j*y j := by
      have a := congrFun (law x y) i
      have b := congrFun (law x y) j
      change D _ i+L _ i=x i*y i at a
      change D _ j+L _ j=x j*y j at b
      change L _ i-L _ j=_
      rw [killed] at a
      exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination a-b)
    have live : f≠0 := by
      intro z
      have v := paired (u i) (u i)
      simp [z,one,off ne] at v
    have cap := two_coordinates E f live i j (fun x a b y => by rw [paired,a,b]; ring)
    omega
  · intro i z
    let f := reader L i
    have zero (v : A) : D v i=0 := LinearMap.congr_fun z v
    have paired (x y : Inputs F k) : f (E x*E y)=x i*y i := by
      have eq := congrFun (law x y) i
      change D _ i+L _ i=x i*y i at eq
      change L _ i=_
      simpa only [zero,zero_add] using eq
    have live : f≠0 := by
      intro h; have eq := paired (u i) (u i); simp [h,one] at eq
    have cap := two_coordinates E f live i i (fun x a _ y => by rw [paired,a,zero_mul])
    omega

include law in
/-- If the field projection is large, the other factor must supply a different
nonzero scalar functional for every output coordinate. -/
theorem bound [Fintype F] : 2*finrank F (range E)≤finrank F K+2 ∨
    k+1≤(Fintype.card F)^finrank F A := by
  classical
  by_cases h : 2*finrank F (range E)≤finrank F K+2
  · exact Or.inl h
  apply Or.inr
  obtain ⟨inj,nz⟩ := distinct C E D L law (by omega)
  let index : Option (Fin k)→Module.Dual F A := fun o => o.elim 0 (reader D)
  have injective : Function.Injective index := by
    intro x y eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact (nz j eq.symm).elim
    | some i =>
      cases y with
      | none => exact (nz i eq).elim
      | some j => exact congrArg some (inj eq)
  let basis := (Module.finBasis F (Module.Dual F A)).equivFun
  have count := Fintype.card_le_of_injective (fun t => basis (index t)) (basis.injective.comp injective)
  simpa only [Fintype.card_option,Fintype.card_fin,Fintype.card_fun,Subspace.dual_finrank_eq] using count

/-- Eliminating the small factor's decoder yields a linear code in the dual
input space. Every nonzero codeword has weight at least twice the rank of
the field projection minus the field degree. -/
theorem distance {F K A : Type} [Field F] [DecidableEq F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [CommRing A] [Algebra F A] [FiniteDimensional F A] {k : Nat}
    (C : (Fin k→F)→ₗ[F] A) (E : (Fin k→F)→ₗ[F] K) (D : A→ₗ[F] (Fin k→F)) (L : K→ₗ[F] (Fin k→F))
    (law : ∀ x y,D (C x*C y)+L (E x*E y)=x*y) :
    ∃ U : Submodule F (Module.Dual F (Fin k→F)),
      k≤finrank F U+finrank F A ∧ ∀ f∈U,f≠0 →
        2*finrank F (range E)≤finrank F K+(Finset.univ.filter fun i => f (Pi.single i 1)≠0).card := by
  classical
  let U := (range D).dualAnnihilator
  refine ⟨U,?_,?_⟩
  · have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (range D)
    have budget := finrank_range_add_finrank_ker D
    rw [finrank_fin_fun] at dim
    change k≤finrank F (range D).dualAnnihilator+finrank F A
    omega
  · intro f hf nf
    have kills (v : A) : f (D v)=0 := ((range D).mem_dualAnnihilator f).mp hf _ ⟨v,rfl⟩
    let h := f.comp L
    have paired (x y : Fin k→F) : h (E x*E y)=f (x*y) := by
      have both := congrArg f (law x y)
      simpa only [map_add,kills,zero_add,h,LinearMap.comp_apply] using both
    have live : h≠0 := by
      intro z
      apply nf
      apply LinearMap.ext
      intro x
      have eq := paired x 1
      simpa only [z,LinearMap.zero_apply,mul_one] using eq.symm
    let S := Finset.univ.filter fun i => f (Pi.single i 1)≠0
    let G : (Fin k→F)→ₗ[F] (↥S→F) := LinearMap.pi fun i => LinearMap.proj i.val
    let T := E.comp (ker G).subtype
    have span_formula (x : Fin k→F) : x=∑ i,x i • Pi.single i 1 := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
    have cap := orthogonal h live (range T) (range E) (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      change h (E x.val*E y)=0
      rw [paired,span_formula (x.val*y),map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      by_cases q : i∈S
      · have z := congrFun (show G x.val=0 from x.property) ⟨i,q⟩
        change x.val i=0 at z
        simp [Pi.mul_apply,z]
      · have z : f (Pi.single i 1)=0 := by simpa [S] using q
        rw [z,smul_zero])
    have price := restriction E G
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at price
    change finrank F (range E)≤finrank F (range T)+S.card at price
    change 2*finrank F (range E)≤finrank F K+S.card
    omega

/-- Four recovered bits on a quadratic algebra times a quintic field
force a nonzero message to vanish in the quintic field. -/
theorem septic {K A : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [CommRing A] [Algebra (ZMod 2) A] [FiniteDimensional (ZMod 2) A]
    (C : Inputs (ZMod 2) 4→ₗ[ZMod 2] A) (E : Inputs (ZMod 2) 4→ₗ[ZMod 2] K)
    (D : A→ₗ[ZMod 2] Inputs (ZMod 2) 4) (L : K→ₗ[ZMod 2] Inputs (ZMod 2) 4)
    (law : ∀ x y,D (C x*C y)+L (E x*E y)=x*y) (quad : finrank (ZMod 2) A=2)
    (quint : finrank (ZMod 2) K=5) : ¬Function.Injective E := by
  intro inj
  rcases bound C E D L law with low|many
  · rw [finrank_range_of_inj inj,finrank_fin_fun,quint] at low
    omega
  · rw [ZMod.card,quad] at many
    omega

/-- An injective projection of a binary product packing into a field of degree
d forces a short output or a sufficiently large complementary algebra. -/
theorem result {a d k : Nat} {A K : Type} [CommRing A] [Algebra (ZMod 2) A] [FiniteDimensional (ZMod 2) A]
    [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (U : (Fin k→ZMod 2)→A×K) (B : A×K→(Fin k→ZMod 2))
    (eu : ∀ x y,U (x+y)=U x+U y) (db : ∀ x y,B (x+y)=B x+B y)
    (law : ∀ x y i,B (U x*U y) i=x i*y i) (da : finrank (ZMod 2) A=a)
    (dk : finrank (ZMod 2) K=d) (inj : Function.Injective (fun x => (U x).2)) :
    2*k≤d+2 ∨ k+1≤2^a := by
  let e := (AddMonoidHom.mk' U eu).toZModLinearMap 2
  let b := (AddMonoidHom.mk' B db).toZModLinearMap 2
  let c := (LinearMap.fst (ZMod 2) A K).comp e
  let t := (LinearMap.snd (ZMod 2) A K).comp e
  let left := b.comp (LinearMap.inl (ZMod 2) A K)
  let right := b.comp (LinearMap.inr (ZMod 2) A K)
  have recovers (x y) : left (c x*c y)+right (t x*t y)=x*y := by
    change b ((U x).1*(U y).1,0)+b (0,(U x).2*(U y).2)=_
    rw [←map_add]
    calc
      _ = b (U x*U y) := congrArg b (Prod.ext (by simp) (by simp))
      _ = _ := funext (law x y)
  have rank : finrank (ZMod 2) (range t)=k := (finrank_range_of_inj (show Function.Injective t from inj)).trans (finrank_fin_fun ..)
  simpa only [rank,da,dk,ZMod.card] using bound c t left right recovers

#print axioms result
#print axioms distance
#print axioms bound
#print axioms septic
end
end ReaderProjectionBound

/-
Removing a square divisor from a binary polynomial product modulus costs at
most the degree of its square root in independent coordinate products.
At the two remaining 44-channel profiles this forces the exceptional modulus
to be squarefree and to have at least three irreducible factors.
The 44-channel optimum remains open.
sofakingdom82 with Codex, December 2026.
-/
import PackingResidues17

namespace SquareResidueDescent
noncomputable section
open Module LinearMap Polynomial LocalAlgebraSplit
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar

theorem scale_remainder (g h p : P) (hg : g.Monic) (hh : h.Monic) :
    (g^2*(p %ₘ h)) %ₘ (g^2*h)=(g^2*p) %ₘ (g^2*h) := by
  let m := g^2*h
  have eq : g^2*(p %ₘ h)+m*(p /ₘ h)=g^2*p := by
    calc _ = g^2*((p %ₘ h)+h*(p /ₘ h)) := by dsimp [m]; ring
         _ = _ := by rw [modByMonic_add_div]
  have inRing : AdjoinRoot.mk m (g^2*(p %ₘ h))=AdjoinRoot.mk m (g^2*p) := by
    rw [←eq,map_add,map_mul (AdjoinRoot.mk m) m,AdjoinRoot.mk_self,zero_mul,add_zero]
  have idem := congrArg (AdjoinRoot.modByMonicHom ((hg.pow 2).mul hh)) inRing
  simpa only [m,AdjoinRoot.modByMonicHom_mk] using idem

/-- Cutting both inputs by g removes g² from the modulus at a cost of at most
deg g input coordinates. This also applies when g and h share factors. -/
theorem descend {g h : P} {k r : ℕ} (hg : g.Monic) (hh : h.Monic)
    (enough : r≤k-g.natDegree) (pack : NonicResidual.Residue k (g^2*h)) :
    NonicResidual.Residue r h := by
  obtain ⟨E,D,law⟩ := pack
  letI : FiniteDimensional F (AdjoinRoot g) := hg.finite_adjoinRoot
  let red := (AdjoinRoot.mkₐ g).toLinearMap.comp E
  let S := ker red
  have cost := red.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at cost
  have cap := Submodule.finrank_le (range red)
  have deg : finrank F (AdjoinRoot g)=g.natDegree := finrank_quotient_span_eq_natDegree
  have room : r≤finrank F S := by change r≤finrank F (ker red); omega
  let quotient := (divByMonicHom g).comp (E.comp S.subtype)
  have restore (x : S) : g*quotient x=E x.val := by
    have cut : AdjoinRoot.mk g (E x.val)=0 := x.property
    have rem := congrArg (AdjoinRoot.modByMonicHom hg) cut
    rw [AdjoinRoot.modByMonicHom_mk,map_zero] at rem
    have eq := modByMonic_add_div (E x.val) g
    rw [rem,zero_add] at eq
    exact eq
  let child := (AdjoinRoot.mkₐ h).toLinearMap.comp quotient
  let read := D.comp ((modByMonicHom (g^2*h)).comp ((Algebra.lmul F P (g^2)).comp (AdjoinRoot.modByMonicHom hh)))
  have works (x y : S) : read (child x*child y)=x.val*y.val := by
    change D ((g^2*AdjoinRoot.modByMonicHom hh (AdjoinRoot.mk h (quotient x)*AdjoinRoot.mk h (quotient y))) %ₘ (g^2*h))=_
    rw [←map_mul,AdjoinRoot.modByMonicHom_mk,scale_remainder g h _ hg hh]
    rw [show g^2*(quotient x*quotient y)=(g*quotient x)*(g*quotient y) by ring,restore,restore,law]
  obtain ⟨enc,dec,recovers⟩ := from_subspace S child read works room
  refine ⟨(AdjoinRoot.modByMonicHom hh).comp enc,dec.comp (AdjoinRoot.mkₐ h).toLinearMap,?_⟩
  intro x y
  change dec (AdjoinRoot.mk h ((AdjoinRoot.modByMonicHom hh (enc x)*AdjoinRoot.modByMonicHom hh (enc y)) %ₘ h))=_
  rw [QuadraticSeptic.mk_remainder _ _ hh,map_mul,AdjoinRoot.mk_leftInverse hh,AdjoinRoot.mk_leftInverse hh,recovers]

#print axioms descend
end
end SquareResidueDescent

namespace SquarefreeFrontier
noncomputable section
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors

theorem before_seventeen {d : Divisor} {r : ℕ} (cl : Clear d)
    (small : wt d<17) (maximal : wt d+1=2*r) (pack : NonicResidual.Residue r d.p) : False := by
  obtain ⟨weight,no⟩ := clean cl
  have specific := no d.p (dvd_refl _)
  have choices : (wt d=7 ∧ r=4) ∨ (wt d=9 ∧ r=5) ∨ (wt d=11 ∧ r=6) ∨
      (wt d=13 ∧ r=7) ∨ (wt d=15 ∧ r=8) := by omega
  rcases choices with ⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩
  · exact Width53.no_seven w cl pack
  · exact Width53.no_nine w cl pack
  · exact UndecicCapacity.no_eleven w cl pack
  · exact ExceptionalResidues.thirteen w cl pack
  · by_cases has : Q.p∣d.p
    · exact FifteenQuadraticResidue.exclude w cl has pack
    · exact ExceptionalResidues.fifteen w cl has pack

/-- A clean critical residue of degree 17 or 19 cannot have a repeated
polynomial factor. The square cut covers all multiplicities at once. -/
theorem no_square {z : Divisor} {k : ℕ} (cl : Clear z) (weight : wt z=17 ∨ wt z=19)
    (maximal : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) (g : P) (pos : 0<g.natDegree) :
    ¬g^2∣z.p := by
  rintro ⟨h,eq⟩
  have zero := z.nz
  rw [eq] at zero
  have hz := right_ne_zero_of_mul zero
  have gz : g≠0 := by rintro rfl; rw [natDegree_zero] at pos; omega
  have hf : h∣z.p := ⟨g^2,eq.trans (mul_comm ..)⟩
  have gf : g∣z.p := ⟨g*h,by rw [eq,pow_two,mul_assoc]⟩
  obtain ⟨w,no⟩ := clean cl
  have ng := no g gf
  have sum := congrArg natDegree eq
  rw [natDegree_mul (pow_ne_zero _ gz) hz,natDegree_pow] at sum
  let d : Divisor := ⟨h,0,hz⟩
  have dw : wt d=h.natDegree := Nat.add_zero _
  have inside : factor d z := ⟨hf,Nat.zero_le _⟩
  have clearD : Clear d := fun s f => cl s (factor_trans f inside)
  rw [eq] at pack
  exact before_seventeen clearD (by omega) (by omega : wt d+1=2*(k-g.natDegree))
    (SquareResidueDescent.descend (monic₂ gz) (monic₂ hz) le_rfl pack)

#print axioms no_square
end
end SquarefreeFrontier

namespace ThreeFactorsAt44
noncomputable section
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Packing37 NonicFactors LargeFactorShapes

/-- At both pending 44-channel residues, removing an odd irreducible
    leaves at least two nonconstant factors. The companion square cut
    separately excludes repeated factors. -/
theorem split {z : Divisor} {k : ℕ} (cl : Clear z) (weight : wt z=17 ∨ wt z=19)
    (critical : wt z+1=2*k) (pack : NonicResidual.Residue k z.p) :
    ∃ u v c : P, z.p=u*v*c ∧ 0<u.natDegree ∧ u.natDegree≤v.natDegree ∧
      Irreducible c ∧ c.natDegree%2=1 ∧ 7≤c.natDegree := by
  obtain ⟨deg,no⟩ := clean cl
  obtain ⟨c,cf,ic,odd⟩ := OddResidualFactor.odd_prime z.p.natDegree z.p rfl (by omega)
  have nc := no c cf
  obtain ⟨a,eq⟩ := cf
  have eq' : z.p=a*c := eq.trans (mul_comm ..)
  have nz := z.nz
  rw [eq'] at nz
  have az := left_ne_zero_of_mul nz
  have sum := congrArg natDegree eq'
  rw [natDegree_mul az ic.ne_zero] at sum
  have lower : 7≤c.natDegree := by omega
  rw [eq'] at pack
  have pos : 0<a.natDegree := by
    by_contra! small
    have one := eq_one_of_monic_natDegree_zero (monic₂ az) (by omega : a.natDegree=0)
    rw [one,one_mul] at pack
    have bound := Width53.field (by omega : 4≤k) ic pack
    omega
  have splitA : ¬Irreducible a := by
    intro ia
    have cop : IsCoprime a c := by
      by_cases le : a.natDegree<c.natDegree
      · exact UndecicCapacity.cop_of_lt az ic le
      · exact (UndecicCapacity.cop_of_lt ic.ne_zero ia (by omega)).symm
    exact PrimaryFactorBounds.two_fields ia ic (by omega) cop
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega)
      (by unfold PrimaryFactorBounds.capacity; split_ifs <;> omega) pack
  obtain ⟨u,v,uv,_,_,_,_,pu,order,_⟩ := ordered az pos splitA
  exact ⟨u,v,c,by rw [eq',uv],pu,order,ic,odd,lower⟩

#print axioms split
end
end ThreeFactorsAt44

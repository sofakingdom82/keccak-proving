import RelationBlockKernel

namespace ProjectivePolynomialModel
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
variable {ι : Type} [Fintype ι] (b : ι→Divisor)

theorem two_finite {m : ℕ} (i j : ι) (distinct : b i≠b j)
    (fi : (b i).e=0) (fj : (b j).e=0) (wi : wt (b i)=m) (wj : wt (b j)=m)
    (pi : Irreducible (b i).p) (pj : Irreducible (b j).p) (t : D m) (nz : (t:P)≠0) :
    ∃ s,Apart (b s) (lift (t:P) m nz) := by
  let a := lift (t:P) m nz
  have size : wt a=m := wt_lift nz t.property
  have eq (l : ι) (finite : (b l).e=0) (w : wt (b l)=m) (dv : (b l).p∣(t:P)) : b l=a :=
    factor_eq (show factor (b l) a from ⟨dv,by rw [finite]; exact Nat.zero_le _⟩) (w.trans size.symm)
  by_cases di : (b i).p∣(t:P)
  · have dj : ¬(b j).p∣(t:P) := fun d => distinct ((eq i fi wi di).trans (eq j fj wj d).symm)
    exact ⟨j,pj.coprime_iff_not_dvd.mpr dj,Or.inl fj⟩
  · exact ⟨i,pi.coprime_iff_not_dvd.mpr di,Or.inl fi⟩

theorem model {m n : ℕ} (apart : Pairwise fun i j => Apart (b i) (b j))
    (positive : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n) (weight : (∑ i,wt (b i))=n+m+2)
    (i j : ι) (different : b i≠b j) (fi : (b i).e=0) (fj : (b j).e=0)
    (wi : wt (b i)=m) (wj : wt (b j)=m) (pi : Irreducible (b i).p) (pj : Irreducible (b j).p) :
    ∃ L : D m ≃ₗ[F] Relations b n,∀ l,wt (b l)≤m → ∀ t : D m,(L t).val l=0 ↔ t∈multiples m (b l) := by
  obtain ⟨L,vanish⟩ := RelationParameters.exists_model b apart positive small weight
    (two_finite b i j different fi fj wi wj pi pj)
  refine ⟨L,?_⟩
  intro l low t
  change t∈ker ((ProjectiveQuinticBound.atBlock b l).comp L.toLinearMap) ↔ _
  rw [RelationBlockKernel.ker_eq b apart small L vanish weight l low]

#print axioms model
end
end ProjectivePolynomialModel

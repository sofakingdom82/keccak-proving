import SupportedPlane50

namespace LocalPlaneModel50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BoundaryReaders BlockCapacity NineQuintics RelativeCuts BoundaryBlocks ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
open PolynomialRelations
variable {ι : Type} [Fintype ι] (b : ι→Divisor) (apart : Pairwise fun i j => Apart (b i) (b j))

include apart in
/-- A relation that vanishes at a block heavier than the parameter degree is zero. -/
theorem detected {m n : ℕ} (pos : ∀ i,0<wt (b i)) (small : ∀ i,wt (b i)≤n)
    (weight : (∑ i,wt (b i))=n+m+2) (j : ι) (heavy : m<wt (b j)) :
    Function.Injective (ProjectiveQuinticBound.atBlock (n:=n) b j) := by
  intro x y eq
  apply sub_eq_zero.mp
  apply LiftedZeroBlock.erase b apart n pos small (x-y) j _ (by omega)
  change ProjectiveQuinticBound.atBlock b j (x-y)=0
  rw [map_sub,eq,sub_self]

/-- The same polynomial generators that count the small-place incidences
also give the actual local parity checks on the encoder at every block. -/
theorem parameters {k n m : ℕ} {c : Full k n} (hyp : Hyp k n) (lim : k≤61)
    (J : Finset (BoundaryBlocks.Block c)) (weight : (∑ i∈J,wt i.val)=n+m+2)
    (room : n+1-k+3≤∑ i∈J,(wt i.val-fee c i.val)) (many : m<J.card) :
    let bs := fun i : ↥J => i.val.val
    let small := fun i : ↥J => i.val.property.1.2.1
    ∃ (H : Relations bs (n+m)) (v : FourQuinticCubic.Space →ₗ[F] D m),H≠0 ∧ Function.Injective v ∧
      (∀ i : ↥J,wt (bs i)≤m → 3-(wt (bs i)-fee c (bs i))≤finrank F ((multiples m (bs i)).comap v)) ∧
      (∀ i t x,(H.val i).val (multiply n (v t) (c.enc x))=0) ∧
      (∀ i,m<wt (bs i) → Function.Injective (fun t => (parameterize bs small H (v t)).val i)) := by
  classical
  let b (i : ↥J) := i.val.val
  have sep : Pairwise fun x y => Apart (b x) (b y) := fun x y ne =>
    separate c hyp (by rw [finrank_fin_fun]) lim x.val.property y.val.property
      (fun eq => ne (Subtype.ext (Subtype.ext eq)))
  let small (i : ↥J) := i.val.property.1.2.1
  have pos (i : ↥J) : 0<wt (b i) := i.val.property.1.1
  let A (i : ↥J) := localCheck c (b i)
  let C := (range c.enc).dualAnnihilator
  have allowed (i : ↥J) : A i≤Local n (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have ambient (i : ↥J) : A i≤C := Submodule.dualAnnihilator_anti le_sup_left
  have dim : finrank F C+3≤∑ i : ↥J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : ↥J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J]; exact room
  obtain ⟨e,inj,supp⟩ := SupportedPlane50.supported b n A C allowed ambient dim
  have size := (Finset.sum_coe_sort J (fun i : Block c => wt i.val)).trans weight
  change (∑ i : ↥J,wt (b i))=n+m+2 at size
  have dh := ProjectiveRelationDrop.dim b sep (n+m) (fun i => by have := small i; change wt (b i)≤n at this; omega) (by omega)
  haveI : Nontrivial (Relations b (n+m)) := Module.nontrivial_of_finrank_pos (R:=F) (by omega)
  obtain ⟨H,live⟩ := exists_ne (0 : Relations b (n+m))
  let T := parameterize b small H
  have ti : Function.Injective T := RelationParameters.injective b sep pos small size (fun t nz =>
    ManyBlockPlane.avoid b sep _ (by rwa [wt_lift nz t.property,Fintype.card_coe])) H live
  have dn := ProjectiveRelationDrop.dim b sep n small (by omega)
  have dims : finrank F (D m)=finrank F (Relations b n) := by rw [dimD]; omega
  let L := LinearEquiv.ofBijective T ⟨ti,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp ti⟩
  let v := L.symm.toLinearMap.comp e
  have back (t) : T (v t)=e t := L.apply_symm_apply (e t)
  refine ⟨H,v,live,L.symm.injective.comp inj,?_,?_,?_⟩
  · intro i low
    let f := (ProjectiveQuinticBound.atBlock b i).comp e
    have same : (multiples m (b i)).comap v=ker f := by
      have ke := RelationBlockKernel.ker_eq b sep small L (fun j t hw ht => PolynomialRelations.vanishes b small H t j hw ht) size i low
      ext x
      change v x∈multiples m (b i) ↔ (e x).val i=0
      rw [←ke]
      change (T (v x)).val i=0 ↔ _
      rw [back]
    rw [same]
    have rank := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin 3→F) (V₂:=↥(Local n (b i))) f
    rw [finrank_fin_fun] at rank
    have contained : range f≤range (Submodule.inclusion (allowed i)) := by
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,supp i x⟩,rfl⟩
    have cap := Submodule.finrank_mono contained
    rw [finrank_range_of_inj (Submodule.inclusion_injective (allowed i))] at cap
    have cost : finrank F (A i)=wt (b i)-fee c (b i) := local_rank c _ (small i)
    change 3-(wt (b i)-fee c (b i))≤finrank F (ker f)
    omega
  · intro i t x
    have h := ambient i (supp i t)
    have hz := ((range c.enc).mem_dualAnnihilator _).mp h _ ⟨x,rfl⟩
    rw [←back t] at hz
    exact hz
  · intro i heavy t u eq
    apply inj
    apply detected b sep pos small size i heavy
    change (e t).val i=(e u).val i
    rwa [←back t,←back u]

#print axioms parameters
end
end LocalPlaneModel50

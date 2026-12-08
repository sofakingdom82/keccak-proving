import PackingFrontierApplications
import Boundary47

namespace QuinticLift47
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts CountProfiles ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable {c : Code (V 47) 47 79}
def Bad (p : Profile 12) := total p weight=86 ∧ 36≤total p (fun i => i.val+1) ∧ 6≤p 1
instance (p : Profile 12) : Decidable (Bad p) := by unfold Bad; infer_instance

theorem exclude (I : Finset (Block c)) (profile : Profile 12) (fit : Fits profile (counts I))
    (bad : Bad profile) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I profile fit
  let b (i : J) := i.val.val
  have apart : Pairwise fun i j => Apart (b i) (b j) := by
    intro i j ne
    exact separate c Boundary47.boundary (by rw [finrank_fin_fun]) (by decide)
      i.val.property j.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  have weight : ∑ i : J,wt (b i)=86 := by
    change (∑ i : J,wt i.val.val)=86
    rw [Finset.sum_coe_sort J (fun t : Block c => wt t.val),weight_sum jr]
    exact bad.1
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have inLocal (i : J) : A i≤Local 79 (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have amb (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have room : finrank F H+3≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J,deficit_sum jr]
    exact bad.2.1
  obtain ⟨v,inj,ranks⟩ := SmallRelationPlane.exists_plane b 79 A H inLocal amb room
  let T := classSet c J 5
  let infinity := T.filter fun q => q.val.e≠0
  let finite := T\infinity
  have six : 6≤T.card := (jr.numbers (1:Fin 12)).symm ▸ bad.2.2
  have one : infinity.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have xp := (Finset.mem_filter.mp hx).2
    have yp := (Finset.mem_filter.mp hy).2
    have both := separate c Boundary47.boundary (by rw [finrank_fin_fun]) (by decide)
      x.property y.property (fun eq => ne (Subtype.ext eq))
    exact both.2.elim xp yp
  have many : 5≤finite.card := by
    rw [show finite=T\infinity from rfl,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change 5≤T.card-infinity.card
    omega
  let idx : ↥finite ↪ ↥J := ⟨fun j => ⟨j.val,(Finset.mem_filter.mp (Finset.mem_sdiff.mp j.property).1).1⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
  have five (i : ↥finite) : wt (b (idx i))=5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2
  have fin (i : ↥finite) : (b (idx i)).e=0 := by
    by_contra no
    exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.property).1,no⟩)
  have budget := ProjectiveLiftBudget.budget b apart 2 79 (fun i => i.val.property.1.1)
    (fun i => i.val.property.1.2.1) (by omega) idx fin (fun i => by rw [weight,five]) v inj
  have lower (i : ↥finite) : 1≤2^(finrank F (ker ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)))-1 := by
    have d : finrank F (A (idx i))=wt (b (idx i))-fee c (b (idx i)) :=
      local_rank c _ (idx i).val.property.1.2.1
    have h := (idx i).val.property.1.2.2
    change 2*fee c (b (idx i))=wt (b (idx i))+1 at h
    have w := five i
    have cap := ranks (idx i)
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=Fin 3→F) (V₂:=↥(Local 79 (b (idx i)))) ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)
    rw [finrank_fin_fun] at eq
    have high : 1≤finrank F (ker ((ProjectiveQuinticBound.atBlock b (idx i)).comp v)) := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) high
    omega
  have le := (Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => lower i)).trans budget
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_coe] at le
  omega

#print axioms exclude
end
end QuinticLift47

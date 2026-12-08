import ManyBlockPlane

namespace EighthDegreeIncidence
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles NineQuintics RelativeCuts DivisorAmbient
open FourQuinticCubic (Space)

/-- A point witnessing two cubics cannot witness a quintic or a different
pair of cubics. A point witnessing one quintic cannot witness a second. -/
theorem count {B T : Type} [DecidableEq B] [DecidableEq T]
    (C Q : Finset B) (N : Finset T) (hit : B→T→Prop) [DecidableRel hit]
    (pairs : ∀ s∈C.powersetCard 2, ∃ t∈N,∀ b∈s,hit b t)
    (quints : ∀ q∈Q,∃ t∈N,hit q t)
    (budget : ∀ t∈N,3*(C.filter (hit · t)).card+5*(Q.filter (hit · t)).card≤8) :
    C.card.choose 2+Q.card≤N.card := by
  classical
  let A := C.powersetCard 2
  choose f hf using (fun s : ↥A => pairs s.val s.property)
  choose g hg using (fun q : ↥Q => quints q.val q.property)
  have cover (s : ↥A) : C.filter (hit · (f s))=s.val := by
    obtain ⟨subset,size⟩ := Finset.mem_powersetCard.mp s.property
    have cap := budget (f s) (hf s).1
    exact (Finset.eq_of_subset_of_card_le
      (fun b h => Finset.mem_filter.mpr ⟨subset h,(hf s).2 b h⟩) (by omega)).symm
  have single (q : ↥Q) : Q.filter (hit · (g q))={q.val} := by
    have cap := budget (g q) (hg q).1
    have incl : {q.val}⊆Q.filter (hit · (g q)) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨q.property,(hg q).2⟩)
    exact (Finset.eq_of_subset_of_card_le incl (by rw [Finset.card_singleton]; omega)).symm
  have diff (s : ↥A) (q : ↥Q) : f s≠g q := by
    intro eq
    have cap := budget (f s) (hf s).1
    rw [cover,eq,single,Finset.card_singleton,(Finset.mem_powersetCard.mp s.property).2] at cap
    omega
  let h : ↥A ⊕ ↥Q → ↥N := Sum.elim (fun s => ⟨f s,(hf s).1⟩) (fun q => ⟨g q,(hg q).1⟩)
  have inj : Function.Injective h := by
    rintro (s|q) (u|w) eq
    · have same : f s=f u := congrArg Subtype.val eq
      exact congrArg Sum.inl (Subtype.ext (by rw [←cover s,same,cover u]))
    · exact (diff s w (congrArg Subtype.val eq)).elim
    · exact (diff u q (congrArg Subtype.val eq.symm)).elim
    · have same : g q=g w := congrArg Subtype.val eq
      have sets : ({q.val} : Finset B)={w.val} := by rw [←single q,same,single w]
      exact congrArg Sum.inr (Subtype.ext (Finset.singleton_inj.mp sets))
  simpa [A,Fintype.card_sum,Finset.card_powersetCard] using Fintype.card_le_of_injective h inj

theorem bound {k n : ℕ} {c : Full k n} (hyp : Hyp k n) (lim : k≤61)
    (J : Finset (BoundaryBlocks.Block c)) (v : Space→ₗ[F] D 8) (inj : Function.Injective v)
    (dim : ∀ i : ↥J,wt i.val.val≤8 →
      3-(wt i.val.val-fee c i.val.val)≤finrank F ((multiples 8 i.val.val).comap v)) :
    (classSet c J 3).card.choose 2+(classSet c J 5).card≤7 := by
  classical
  let C := classSet c J 3
  let Qs := classSet c J 5
  let N := (Finset.univ : Finset Space).erase 0
  let V (b : BoundaryBlocks.Block c) := (multiples 8 b.val).comap v
  let hit (b : BoundaryBlocks.Block c) (t : Space) := t∈V b
  have rankC (b : BoundaryBlocks.Block c) (hb : b∈C) : 2≤finrank F (V b) := by
    obtain ⟨mem,w⟩ := Finset.mem_filter.mp hb
    have d := dim ⟨b,mem⟩ (by change wt b.val≤8; omega)
    have feeEq := b.property.1.2.2
    change 3-(wt b.val-fee c b.val)≤finrank F (V b) at d
    omega
  have rankQ (b : BoundaryBlocks.Block c) (hb : b∈Qs) : 1≤finrank F (V b) := by
    obtain ⟨mem,w⟩ := Finset.mem_filter.mp hb
    have d := dim ⟨b,mem⟩ (by change wt b.val≤8; omega)
    have feeEq := b.property.1.2.2
    change 3-(wt b.val-fee c b.val)≤finrank F (V b) at d
    omega
  have cardN : N.card=7 := by simp [N,FourQuinticCubic.Space,F,ZMod.card]
  rw [←cardN]
  apply count C Qs N hit
  · intro s hs
    obtain ⟨subset,size⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp size
    have ra := rankC a (subset (by simp))
    have rb := rankC b (subset (by simp))
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (V a) (V b)
    have upper := Submodule.finrank_le (V a⊔V b)
    change finrank F (V a⊔V b : Submodule F Space)≤finrank F (Fin 3→F) at upper
    rw [finrank_fin_fun] at upper
    obtain ⟨t,ht,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank F (V a⊓V b : Submodule F Space)))
    refine ⟨t,Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact ht.1
    · rw [Finset.mem_singleton.mp h]; exact ht.2
  · intro b hb
    obtain ⟨t,ht,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (rankQ b hb))
    exact ⟨t,Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩,ht⟩
  · intro t ht
    let U := C.filter (hit · t)
    let W := Qs.filter (hit · t)
    have cubic {b} (hb : b∈U) : wt b.val=3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have quintic {b} (hb : b∈W) : wt b.val=5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have dis : Disjoint U W := Finset.disjoint_left.mpr (fun _ h l => by have := cubic h; have := quintic l; omega)
    have apart : Pairwise fun a b : BoundaryBlocks.Block c => Apart a.val b.val := fun a b ne =>
      separate c hyp (by rw [finrank_fin_fun]) lim a.property b.property (fun eq => ne (Subtype.ext eq))
    have nz : (v t).val≠0 := fun eq => (Finset.mem_erase.mp ht).1 (inj ((Subtype.ext eq).trans v.map_zero.symm))
    let z := lift (v t).val 8 nz
    have size : wt z=8 := wt_lift nz (v t).property
    let I := U∪W
    have divides (b : BoundaryBlocks.Block c) (hb : b∈I) : factor b.val z := by
      rcases Finset.mem_union.mp hb with h|h
      · exact (DivisorAmbient.membership b.val (by rw [cubic h]; decide) (v t) nz).mp (Finset.mem_filter.mp h).2
      · exact (DivisorAmbient.membership b.val (by rw [quintic h]; decide) (v t) nz).mp (Finset.mem_filter.mp h).2
    have cap := ProjectiveRelations.total_factor (fun b : ↥I => b.val.val)
      (fun a b ne => apart (fun e => ne (Subtype.ext e))) Finset.univ z (fun b _ => divides b.val b.property)
    change (∑ b : ↥I,wt b.val.val)≤wt z at cap
    rw [Finset.sum_coe_sort I (fun b : BoundaryBlocks.Block c => wt b.val)] at cap
    change (∑ b∈U∪W,wt b.val)≤wt z at cap
    rw [Finset.sum_union dis,Finset.sum_congr rfl (fun b h => cubic h),Finset.sum_congr rfl (fun b h => quintic h),size] at cap
    simp only [Finset.sum_const,smul_eq_mul] at cap
    change 3*U.card+5*W.card≤8
    omega

#print axioms bound
end
end EighthDegreeIncidence

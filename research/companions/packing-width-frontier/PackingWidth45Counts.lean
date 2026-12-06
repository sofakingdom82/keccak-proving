/-
Weighted binary zero counts, reader assignments and profile certification at width 76.
sofakingdom82 with Codex, December 2026.
-/

import PackingWidth44

namespace WeightedZeroCount
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
variable {ι H : Type} [Fintype ι] [AddCommGroup H] [Module F H] [FiniteDimensional F H]
variable {A : ι→Type} [∀ i,AddCommGroup (A i)] [∀ i,Module F (A i)] [∀ i,FiniteDimensional F (A i)]

/-- Average the weight of zero coordinates over a subspace of binary relations. -/
theorem count (r : ℕ) (L : (∀ i,A i)→ₗ[F] H) (w : ι→ℕ) (m : ℕ)
    (surplus : finrank F H+r≤∑ i,finrank F (A i))
    (cap : ∀ x,L x=0 → x≠0 → (∑ t,@ite ℕ (x t=0) (Classical.propDecidable _) (w t) 0)≤m) :
    (∑ t, (2^(r-finrank F (A t))-1)*w t)≤(2^r-1)*m := by
  classical
  let T := ker L
  have rank := L.finrank_range_add_finrank_ker
  have image : finrank F (range L)≤finrank F H := Submodule.finrank_le _
  rw [Module.finrank_pi_fintype] at rank
  have room : r≤finrank F T := by change r≤finrank F (ker L); omega
  let emb := Fin.castLEEmb room
  let lift := (Module.finBasis F T).equivFun.symm.toLinearMap.comp (BoundaryReaders.embed emb)
  have inj : Function.Injective lift := by
    intro x y eq
    have z : BoundaryReaders.embed emb x=BoundaryReaders.embed emb y := (Module.finBasis F T).equivFun.symm.injective eq
    funext i; simpa only [BoundaryReaders.embed_hit] using congrFun z (emb i)
  let pick (i : ι) := (LinearMap.proj i).comp (T.subtype.comp lift)
  let B := {x : Fin r→F // x≠0}
  let all := (Finset.univ : Finset B)
  let zeroes (i : ι) := all.filter fun x => pick i x.val=0
  have lower (i : ι) : 2^(r-finrank F (A i))-1≤(zeroes i).card := by
    let J := ker (pick i)
    let N := {x : J // x≠0}
    letI : Fintype J := Fintype.ofEquiv _ (Module.finBasis F J).equivFun.toEquiv.symm
    letI : Fintype N := inferInstanceAs (Fintype {x : J // x≠0})
    have cut := (pick i).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at cut
    change finrank F (range (pick i))+finrank F (ker (pick i))=r at cut
    have bound := Submodule.finrank_le (range (pick i))
    have dim : r-finrank F (A i)≤finrank F J := by change _≤finrank F (ker (pick i)); omega
    have card : Fintype.card J=2^(finrank F J) := by
      simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F J).equivFun.toEquiv
    let cast (x : N) : ↥(zeroes i) := ⟨⟨x.val.val,fun h => x.property (Subtype.ext h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val.property⟩⟩
    have injective : Function.Injective cast := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : ↥(zeroes i) => v.val.val) h))
    have le := Fintype.card_le_of_injective cast injective
    change Fintype.card {x : J // ¬x=0}≤_ at le
    rw [Fintype.card_subtype_compl,card,Fintype.card_coe] at le
    simp only [Fintype.card_unique] at le
    exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) dim) 1).trans le
  have cb : Fintype.card B=2^r-1 := by
    change Fintype.card {x : Fin r→F // ¬x=0}=_
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_unique]
  calc
    _ ≤ ∑ i,(zeroes i).card*w i := Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (lower i))
    _ = ∑ i,∑ x∈all,if pick i x.val=0 then w i else 0 := by
      apply Finset.sum_congr rfl; intro i _
      rw [←Finset.sum_filter]; simp [zeroes]
    _ = ∑ x∈all,∑ i,if pick i x.val=0 then w i else 0 := Finset.sum_comm
    _ ≤ ∑ _x∈all,m := by
      apply Finset.sum_le_sum
      intro x _
      have nz : (lift x.val).val≠0 := fun h => x.property (inj ((Subtype.ext h).trans (map_zero lift).symm))
      exact cap (lift x.val).val (lift x.val).property nz
    _ = _ := by simp [all,cb]
#print axioms count
end
end WeightedZeroCount

namespace WeightedPlaceZeros
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
open NineQuintics DivisorAmbient
open MirrorChecks (localCheck sumIn sumIn_val check_sum ambient_dim local_rank)
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {k m n : ℕ} (c : Code U m n)

theorem zero_budget (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61)
    (I : Finset (Block c)) (x : ∀ i : I,localCheck c i.val.val) (zero : (∑ i,(x i).val)=0) (nz : x≠0) :
    (∑ i : I,@ite ℕ (x i=0) (Classical.propDecidable _) (wt i.val.val) 0)≤(∑ i : I,wt i.val.val)-(n+2) := by
  classical
  let active : Finset I := Finset.univ.filter fun i => x i≠0
  let f (i : I) : Module.Dual F (D n) := (x i).val
  have lim : n+2≤∑ i∈active,wt i.val.val := by
    by_contra! short
    have apart : Pairwise fun i j : I => Apart i.val.val j.val.val := by
      intro i j neq
      have ne : i.val.val≠j.val.val := fun h => neq (Subtype.ext (Subtype.ext h))
      exact separate c hyp dim limit i.val.property j.val.property ne
    have kills (i : I) : multiples n i.val.val≤ker (f i) := by
      intro y hy
      exact ((range c.enc⊔multiples n i.val.val : Submodule F (D n)).mem_dualAnnihilator _).mp
        (x i).property y ((le_sup_right : multiples n i.val.val≤range c.enc⊔multiples n i.val.val) hy)
    have sum (y : D n) : (∑ i∈active,f i y)=0 := by
      have restrict : (∑ i∈active,f i y)=∑ i,f i y := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        have eq : x j=0 := by by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simp [f,eq])
      rw [restrict]
      have h := LinearMap.congr_fun zero y
      simpa only [f,LinearMap.sum_apply,LinearMap.zero_apply] using h
    apply nz
    funext i
    by_contra ne
    have hit : i∈active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    have van := FullInterpolation.independent (fun j : I => j.val.val) apart
      (fun j => j.val.property.1.1) (fun j => j.val.property.1.2.1) active (by omega) f (fun j _ => kills j) sum i hit
    exact ne (Subtype.ext van)
  have split := Finset.sum_filter_add_sum_filter_not (s:=(Finset.univ : Finset I)) (p:=fun t => x t=0) (f:=fun t => wt t.val.val)
  change _+(∑ i∈active,wt i.val.val)=_ at split
  let absent := (Finset.univ : Finset I).filter fun i => x i=0
  have eq : (∑ i : I,@ite ℕ (x i=0) (Classical.propDecidable _) (wt i.val.val) 0)=∑ i∈absent,wt i.val.val := by
    dsimp only [absent]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases z : x i=0 <;> simp [z]
  rw [eq]
  apply Nat.le_sub_of_add_le
  exact (Nat.add_le_add_left lim _).trans (le_of_eq split)

theorem count (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61) (I : Finset (Block c)) (r : ℕ)
    (many : n+1-k+r≤∑ i∈I,(wt i.val-fee c i.val)) :
    (∑ i∈I,(2^(r-(wt i.val-fee c i.val))-1)*wt i.val)≤(2^r-1)*((∑ i∈I,wt i.val)-(n+2)) := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have room : finrank F H+r≤∑ i : I,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+r≤∑ i : I,finrank F (localCheck c i.val.val)
    rwa [ambient_dim c dim,check_sum c I]
  have result := WeightedZeroCount.count (ι:=I) (H:=↥H) (A:=fun i => ↥(A i)) r
    (sumIn A H incl) (fun i : I => wt i.val.val) ((∑ i : I,wt i.val.val)-(n+2)) room (by
      intro x z nz
      have sum := (sumIn_val A H incl x).symm.trans (congrArg Subtype.val z)
      exact zero_budget c hyp dim limit I x sum nz)
  rw [←Finset.sum_coe_sort I (fun i : Block c => (2^(r-(wt i.val-fee c i.val))-1)*wt i.val),
      ←Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
  have dims (i : I) : finrank F (A i)=wt i.val.val-fee c i.val.val :=
    local_rank c i.val.val i.val.property.1.2.1
  simpa only [dims] using result

theorem boundary45 : Hyp 45 75 where
  line := by decide
  minimal d p := by have h := Width74.bound d 45 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<44
    · exact Boundary44.boundary.earlier k d early p
    · obtain rfl : k=44 := by omega
      have hh := (Width74.exact44 d).1 p
      omega

theorem test45 {c : Code (V 45) 45 75} (I : Finset (Block c))
    (h : Fits (![4,4,6,1,0,0,0,0,0,0] : Profile 10) (counts I)) : False := by
  let p : Profile 10 := ![4,4,6,1,0,0,0,0,0,0]
  obtain ⟨J,_,jr⟩ := realize I p h
  have size : 31+3≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; decide +kernel
  have bound := count c boundary45 (by rw [finrank_fin_fun]) (by decide) J 3 size
  have total := jr.sum (fun t => (2^(3-(wt t.val-fee c t.val))-1)*wt t.val)
    (fun i => (2^(3-(i.val+1))-1)*weight i) (by
      intro i b _ wb
      have eq := b.property.1.2.2
      have diff : wt b.val-fee c b.val=i.val+1 := by unfold weight at wb; omega
      rw [diff,wb])
  rw [total,weight_sum jr] at bound
  exact (by decide +kernel : ¬ (CountProfiles.total p (fun i => (2^(3-(i.val+1))-1)*weight i)
      ≤(2^3-1)*(CountProfiles.total p weight-(75+2)))) bound

#print axioms test45
end
end WeightedPlaceZeros

namespace MirrorAt45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (PackingReduction.V 45) 45 75}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 45 75) (I : Finset (Block c)) (r : ℕ) (p q : Profile 10)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 31+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤76+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤76+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 75+1-45+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := FullInterpolation.count c hyp (by rw [finrank_fin_fun]) (by decide) r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  omega


end
end MirrorAt45

namespace CensusCuts45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}

def Pass (w h : ℕ) := (w≤75 → 45≤76-w+h ∧ 225≤3*(76-w)+8+5*h ∧
    (0<w → 90≤76-w+13+2*h) ∧ (45≤33+h → 90≤76-w+12+2*h)) ∧ (75<w → 45≤h)

instance (w h : ℕ) : Decidable (Pass w h) := by unfold Pass; infer_instance

theorem test (c : Code U m 75) (dim : finrank F U=45) (I : Finset (BoundaryBlocks.Block c)) :
    let w := ∑ b∈I,wt b.val
    let h := ∑ b∈I,fee c b.val
    Pass w h := by
  classical
  have hyp := WeightedPlaceZeros.boundary45
  have range : 45≤61 := by decide
  dsimp only
  obtain ⟨p,weight,_,div⟩ := product c hyp dim range I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) 75 nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  constructor
  · intro low
    have wp : wt p≤75 := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤75-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (75-wt p+1) at child
    have a := input_width child
    have b := slim_rate _ _ child
    have below := Submodule.finrank_le (space c p)
    have drop (positive : 0<wt p) : finrank F (space c p)<45 := by
      by_contra! ge
      have eq : finrank F (space c p)=45 := by omega
      rw [eq] at child
      have minWidth := hyp.minimal _ child
      omega
    refine ⟨by omega,by omega,?_,?_⟩
    · intro pos
      have best := hyp.earlier _ _ (drop (by omega)) child
      omega
    · intro hfee
      by_cases small : finrank F (space c p)≤33
      · have best := Tight55.previous small child
        omega
      · by_cases positive : 0<wt p
        · have best := hyp.earlier _ _ (drop positive) child
          omega
        · omega
  · intro high
    have van : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      apply c.enc_inj
      rw [map_zero]
      apply Subtype.ext
      by_contra nz
      have lim := factor_wt (force x hx nz)
      rw [wt_lift _ (c.enc x).property] at lim
      omega
    rw [van,finrank_bot] at ds
    rw [van] at cs
    omega

theorem sampled {c : Code U m 75} (dim : finrank F U=45) (I : Finset (Block c))
    (p : Profile 10) (fit : Fits p (counts I)) : Pass (total p weight) (total p cost) := by
  obtain ⟨J,_,h⟩ := realize I p fit
  simpa only [weight_sum h,cost_sum h] using test c dim J

#print axioms sampled
end
end CensusCuts45

namespace CertifyProfiles45
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction CountProfiles BoundaryBlocks Module
abbrev Row := Profile 10

def loads (x : Row) := total x (![1,2,3,4,5,6,7,8,9,10] : Row)
def ignoreBox (lo hi : Row) := 11<lo 0+lo 1 ∨ loads hi<34
instance (lo hi : Row) : Decidable (ignoreBox lo hi) := by unfold ignoreBox; infer_instance

def put (x : Row) (j : Fin 10) (v : ℕ) : Row := fun i => if i=j then v else x i

structure Witness where
  p : Row
  r : ℕ
  q : Row
deriving Inhabited

def Valid (b : Witness) := if b.r=0 then ¬CensusCuts45.Pass (total b.p weight) (total b.p cost) else
    Fits b.q b.p ∧ 31+b.r≤total b.p (fun i => i.val+1) ∧
    2^b.r≤total b.q (fun i => 2^(b.r-(i.val+1))-1) ∧
    ∀ i j,0<b.q i → 0<b.q j → (i=j → 2≤b.q i) → total b.p weight≤76+weight i+weight j
instance (b : Witness) : Decidable (Valid b) := by unfold Valid; split <;> infer_instance

theorem excludes {c : Code (V 45) 45 75} (I : Finset (Block c)) (b : Witness)
    (good : Valid b) (fit : Fits b.p (counts I)) : False := by
  unfold Valid at good
  split at good
  · exact good (CensusCuts45.sampled (by rw [finrank_fin_fun]) I b.p fit)
  · exact MirrorAt45.mirror WeightedPlaceZeros.boundary45 I b.r b.p b.q fit good.1 good.2.1 good.2.2.1 good.2.2.2

inductive Tree (N M : ℕ) where
  | skip
  | bad (i : Fin N)
  | row (i : Fin M)
  | branch (key : Fin 10) (value : ℕ) (left right : Tree N M)

def Tree.valid {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row) : Tree N M → Row → Row → Bool
  | .skip,lo,hi => decide (ignoreBox lo hi)
  | .bad i,lo,_ => decide (Fits (bad i).p lo)
  | .row i,lo,hi => decide (Fits (rows i) lo ∧ Fits hi (rows i))
  | .branch j v l r,lo,hi => l.valid bad rows lo (put hi j (v-1)) && r.valid bad rows (put lo j v) hi

theorem Tree.sound {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row)
    (t : Tree N M) (x : Row) (slots : x 0+x 1≤11) (readers : 34≤loads x)
    (safe : ∀ i,¬Fits (bad i).p x) :
    ∀ lo hi,t.valid bad rows lo hi=true → Fits lo x → Fits x hi → ∃ i,x=rows i := by
  induction t with
  | skip =>
    intro lo hi valid lower upper
    have h : ignoreBox lo hi := of_decide_eq_true valid
    rcases h with h|h
    · have a := lower 0; have b := lower 1; omega
    · have le : loads x≤loads hi := by
        unfold loads total
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (upper i)
      omega
  | bad i =>
    intro lo hi valid lower _
    have h : Fits (bad i).p lo := of_decide_eq_true valid
    exact (safe i (fun j => (h j).trans (lower j))).elim
  | row i =>
    intro lo hi valid lower upper
    have h : Fits (rows i) lo ∧ Fits hi (rows i) := of_decide_eq_true valid
    exact ⟨i,funext fun j => Nat.le_antisymm ((upper j).trans (h.2 j)) ((h.1 j).trans (lower j))⟩
  | branch j v l r left right =>
    intro lo hi valid lower upper
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases test : x j<v
    · apply left _ _ vl lower
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using upper i
    · apply right _ _ vr _ upper
      intro i
      by_cases eq : i=j
      · subst i; simp only [put,ite_true]; omega
      · simpa [put,eq] using lower i

end CertifyProfiles45

namespace AssignedReaders45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {c : Full 45 75}

structure Assignment (c : Full 45 75) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin 45)
  covers : 45=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using BoundaryReaders.locate c WeightedPlaceZeros.boundary45 (by decide) id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Profile 10) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Profile 10) (i : Fin 10) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin 10→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Profile 10) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=10) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Profile 10) :
    (∑ b∈I,allowance p (wt b.val))=total (counts I) p := by
  classical
  unfold allowance total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ b∈I, if wt b.val=weight i then p i else 0)=(classSet c I (weight i)).card*p i
  rw [←Finset.sum_filter]
  simp [classSet]

theorem budget (a : Assignment c) {ι : Type} [Fintype ι] (site : ι→Divisor)
    (pos : ∀ j,0<wt (site j)) (p : Profile 10)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    45≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := BoundarySlots.slots WeightedPlaceZeros.boundary45 (by decide) marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change 45≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin 10,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := (BoundaryBlocks.small c WeightedPlaceZeros.boundary45 (by rw [finrank_fin_fun]) b.property.1).2
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega

theorem positive_count (a : Assignment c) {b : BoundaryBlocks.Block c} (hb : b∈a.pool) (i : Fin 10)
    (w : wt b.val=weight i) : 0<counts a.pool i := by
  exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,w⟩⟩

end
end AssignedReaders45

namespace SmallCharges45
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders45 LowSepticPlaces44
open NonicFactors (Clear)
variable {c : Full 45 75}

abbrev SmallSite := Fin 3 ⊕ (Unit ⊕ Fin 2)
abbrev BigSite := Fin 3 ⊕ (Unit ⊕ Fin 6)
def small : SmallSite→Divisor := Sum.elim R (Sum.elim (fun _ => Q) Cb)
def big (extra : Divisor) : BigSite→Divisor := Sum.elim R (Sum.elim (fun _ => extra) H)
def Hit {ι : Type} (site : ι→Divisor) (b : Divisor) := ∃ i,factor (site i) b

private theorem charge {k p : ℕ} (cap : k≤p+1) (S : Prop) (need : p<k → S) : k≤p+mark S := by
  classical
  by_cases yes : S
  · simpa [mark,yes] using cap
  · simp [mark,yes]; by_contra! h; exact yes (need h)

theorem seven_marked (a : Assignment c) (id : c.bits=LinearMap.id) {b : BoundaryBlocks.Block c}
    (w : wt b.val=7) (full : 3<(a.readers b).card) : ¬Clear b.val := by
  intro cl
  exact Width53.no_seven w cl (BoundaryReaders.residue c id b cl (a.readers b) (a.uses b) 4 (by omega))

def low_price : Profile 10 := ![1,3,3,5,0,0,0,0,0,0]
theorem small_total (a : Assignment c) (id : c.bits=LinearMap.id)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9) :
    45≤total (counts a.pool) low_price+6 := by
  have estimate := budget a small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) low_price (by
    intro b hb
    have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    rcases shape b hb with w|w|w|w|w
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,show 3=weight (0:Fin 10) by decide,at_weight]
      change _≤1+mark _
      apply charge (by omega)
      intro _
      rcases rational_or_cubic b.val w with ⟨r,hr⟩|⟨i,hi⟩
      · exact ⟨Sum.inl r,hr⟩
      · exact ⟨Sum.inr (Sum.inr i),by change factor (Cb i) b.val; rw [hi]; exact factor_self _⟩
    · rw [w,show 5=weight (1:Fin 10) by decide,at_weight]
      change _≤3+mark _; omega
    · rw [w,show 7=weight (2:Fin 10) by decide,at_weight]
      change _≤3+mark _
      apply charge (by omega)
      intro full
      rcases (seven w (seven_marked a id w full)).1 with ⟨i,h⟩|h|⟨i,h⟩
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr (Sum.inl ()),h⟩
      · exact ⟨Sum.inr (Sum.inr i),h⟩
    · rw [w,show 9=weight (3:Fin 10) by decide,at_weight]
      change _≤5+mark _; omega)
  simpa only [SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate


end
end SmallCharges45

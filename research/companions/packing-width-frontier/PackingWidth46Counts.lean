/-
Reader and relation bounds at width 78.
sofakingdom82 with Codex, December 2026.
-/

import OriginalWidth45
import PackingOddDegree23
import PackingProjectiveRelations

namespace Boundary46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Packing37 BoundaryBlocks

theorem boundary : Hyp 46 77 where
  line := by decide
  minimal d p := by
    have h := Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) d 46 (by decide) p
    omega
  earlier k d low p := by
    by_cases early : k<45
    · exact WeightedPlaceZeros.boundary45.earlier k d early p
    · have eq : k=45 := by omega
      subst k
      have bound := (ConditionalEndpoint45.optimal CleanLocalCapacity.exclude d).1 p
      omega
#print axioms boundary
end
end Boundary46

namespace AssignedReaders46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {c : Full 46 77}

structure Assignment (c : Full 46 77) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin 46)
  covers : 46=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using BoundaryReaders.locate c Boundary46.boundary (by decide) id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Profile 11) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Profile 11) (i : Fin 11) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin 11→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Profile 11) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=11) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Profile 11) :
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
    (pos : ∀ j,0<wt (site j)) (p : Profile 11)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    46≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := BoundarySlots.slots Boundary46.boundary (by decide) marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change 46≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin 11,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := (BoundaryBlocks.small c Boundary46.boundary (by rw [finrank_fin_fun]) b.property.1).2
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega

theorem positive_count (a : Assignment c) {b : BoundaryBlocks.Block c} (hb : b∈a.pool) (i : Fin 11)
    (w : wt b.val=weight i) : 0<counts a.pool i := by
  exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,w⟩⟩

end
end AssignedReaders46

namespace MirrorAt46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (PackingReduction.V 46) 46 77}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 46 77) (I : Finset (Block c)) (r : ℕ) (p q : Profile 11)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 32+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤78+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤78+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 77+1-46+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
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
end MirrorAt46

namespace CensusCuts46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}

def Pass (w h : ℕ) := (w≤77 → 46≤78-w+h ∧ 230≤3*(78-w)+8+5*h ∧
    (0<w → 92≤78-w+13+2*h) ∧ (46≤33+h → 92≤78-w+12+2*h)) ∧ (77<w → 46≤h)

instance (w h : ℕ) : Decidable (Pass w h) := by unfold Pass; infer_instance

theorem test (c : Code U m 77) (dim : finrank F U=46) (I : Finset (BoundaryBlocks.Block c)) :
    let w := ∑ b∈I,wt b.val
    let h := ∑ b∈I,fee c b.val
    Pass w h := by
  classical
  have hyp := Boundary46.boundary
  have range : 46≤61 := by decide
  dsimp only
  obtain ⟨p,weight,_,div⟩ := product c hyp dim range I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) 77 nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  constructor
  · intro low
    have wp : wt p≤77 := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤77-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (77-wt p+1) at child
    have a := input_width child
    have b := slim_rate _ _ child
    have below := Submodule.finrank_le (space c p)
    have drop (positive : 0<wt p) : finrank F (space c p)<46 := by
      by_contra! ge
      have eq : finrank F (space c p)=46 := by omega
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

theorem sampled {c : Code U m 77} (dim : finrank F U=46) (I : Finset (Block c))
    (p : Profile 11) (fit : Fits p (counts I)) : Pass (total p weight) (total p cost) := by
  obtain ⟨J,_,h⟩ := realize I p fit
  simpa only [weight_sum h,cost_sum h] using test c dim J

#print axioms sampled
end
end CensusCuts46

namespace CertifyProfiles46
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction CountProfiles BoundaryBlocks Module
abbrev Row := Profile 11

def loads (x : Row) := total x (![1,2,3,4,5,6,7,8,9,10,12] : Row)
def ignoreBox (lo hi : Row) := 11<lo 0+lo 1 ∨ loads hi<35
instance (lo hi : Row) : Decidable (ignoreBox lo hi) := by unfold ignoreBox; infer_instance

def put (x : Row) (j : Fin 11) (v : ℕ) : Row := fun i => if i=j then v else x i

structure Witness where
  p : Row
  r : ℕ
  q : Row
deriving Inhabited

def Valid (b : Witness) := if b.r=0 then ¬CensusCuts46.Pass (total b.p weight) (total b.p cost) else
    Fits b.q b.p ∧ 32+b.r≤total b.p (fun i => i.val+1) ∧
    2^b.r≤total b.q (fun i => 2^(b.r-(i.val+1))-1) ∧
    ∀ i j,0<b.q i → 0<b.q j → (i=j → 2≤b.q i) → total b.p weight≤78+weight i+weight j
instance (b : Witness) : Decidable (Valid b) := by unfold Valid; split <;> infer_instance

theorem excludes {c : Code (V 46) 46 77} (I : Finset (Block c)) (b : Witness)
    (good : Valid b) (fit : Fits b.p (counts I)) : False := by
  unfold Valid at good
  split at good
  · exact good (CensusCuts46.sampled (by rw [finrank_fin_fun]) I b.p fit)
  · exact MirrorAt46.mirror Boundary46.boundary I b.r b.p b.q fit good.1 good.2.1 good.2.2.1 good.2.2.2

inductive Tree (N M : ℕ) where
  | skip
  | bad (i : Fin N)
  | row (i : Fin M)
  | branch (key : Fin 11) (value : ℕ) (left right : Tree N M)

def Tree.valid {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row) : Tree N M → Row → Row → Bool
  | .skip,lo,hi => decide (ignoreBox lo hi)
  | .bad i,lo,_ => decide (Fits (bad i).p lo)
  | .row i,lo,hi => decide (Fits (rows i) lo ∧ Fits hi (rows i))
  | .branch j v l r,lo,hi => l.valid bad rows lo (put hi j (v-1)) && r.valid bad rows (put lo j v) hi

theorem Tree.sound {N M : ℕ} (bad : Fin N → Witness) (rows : Fin M → Row)
    (t : Tree N M) (x : Row) (slots : x 0+x 1≤11) (readers : 35≤loads x)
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

end CertifyProfiles46

namespace ReaderCharges46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 ExactBlocks
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open NonicFactors (Clear)
open AssignedReaders46
variable {c : Full 46 77}

/-- A clean weight-23 block may cost one extra reader only while fewer than ten
weight-five blocks are known. All small-place bonuses share eleven places. -/
def price (ten : Bool) (i : Fin 11) : ℕ := i.val+1+if !ten && i.val==10 then 1 else 0

theorem bound (a : Assignment c) (id : c.bits=LinearMap.id) (ten : Bool)
    (ten_count : ten=true → (classSet c a.pool 5).card=10) :
    46≤total (counts a.pool) (price ten)+11 := by
  classical
  have paid := budget a place place_positive (price ten) (by
    intro b hb
    have readCap := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee_eq := b.property.1.2.2
    rcases weights b with w|⟨i,w⟩
    · have marked := BoundarySlots.lowSlot b.val (Or.inl w)
      rw [w,at_one,show mark (∃ j,factor (place j) b.val)=1 by simp [mark,marked]]
      omega
    · rw [w,at_weight]
      have spec : wt b.val=2*i.val+3 := by unfold weight at w; omega
      rcases Classical.em (Clear b.val) with clear|marked
      · by_cases small : wt b.val≤21
        · have cap : (a.readers b).card<fee c b.val := by
            by_contra! many
            exact CleanLocalCapacity.exclude b.val _ clear small (by omega)
              (BoundaryReaders.residue c id b clear _ (a.uses b) _ many)
          unfold price; omega
        · have large : wt b.val=23 := by have idx := i.isLt; omega
          by_cases use : ten=true
          · have cap := TenQuintics23.cap Boundary46.boundary (by decide) id a.pool (ten_count use)
              b large clear (a.readers b) (a.uses b)
            simp [price,use]; omega
          · have last : i.val=10 := by omega
            simp [price,Bool.eq_false_of_not_eq_true use,last]; omega
      · have hit : ∃ j,factor (place j) b.val := by unfold Clear at marked; push_neg at marked; exact marked
        rw [show mark (∃ j,factor (place j) b.val)=1 by simp [mark,hit]]
        unfold price; omega)
  simpa only [Slot,Fintype.card_sum,Fintype.card_fin] using paid

theorem ten_quintics (a : Assignment c) (id : c.bits=LinearMap.id)
    (eq : counts a.pool=(![0,10,1,0,0,0,0,0,0,0,1] : Profile 11)) : False := by
  have ten : (classSet c a.pool 5).card=10 := congrFun eq (1:Fin 11)
  have h := bound a id true (fun _ => ten)
  rw [eq] at h
  exact (by decide +kernel : ¬(46≤total (![0,10,1,0,0,0,0,0,0,0,1] : Profile 11) (price true)+11)) h

#print axioms ten_quintics
end
end ReaderCharges46

namespace SmallCharges46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders46 LowSepticPlaces44
open NonicFactors (Clear)
variable {c : Full 46 77}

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

def low_price : Profile 11 := ![1,3,3,5,6,0,0,0,0,0,0]
theorem small_total (a : Assignment c) (id : c.bits=LinearMap.id)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11) :
    46≤total (counts a.pool) low_price+6 := by
  have estimate := budget a small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) low_price (by
    intro b hb
    have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
    have fee := b.property.1.2.2
    rcases shape b hb with w|w|w|w|w|w
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,show 3=weight (0:Fin 11) by decide,at_weight]
      change _≤1+mark _
      apply charge (by omega)
      intro _
      rcases rational_or_cubic b.val w with ⟨r,hr⟩|⟨i,hi⟩
      · exact ⟨Sum.inl r,hr⟩
      · exact ⟨Sum.inr (Sum.inr i),by change factor (Cb i) b.val; rw [hi]; exact factor_self _⟩
    · rw [w,show 5=weight (1:Fin 11) by decide,at_weight]
      change _≤3+mark _; omega
    · rw [w,show 7=weight (2:Fin 11) by decide,at_weight]
      change _≤3+mark _
      apply charge (by omega)
      intro full
      rcases (seven w (seven_marked a id w full)).1 with ⟨i,h⟩|h|⟨i,h⟩
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr (Sum.inl ()),h⟩
      · exact ⟨Sum.inr (Sum.inr i),h⟩
    · rw [w,show 9=weight (3:Fin 11) by decide,at_weight]
      change _≤5+mark _; omega
    · rw [w,show 11=weight (4:Fin 11) by decide,at_weight]
      change _≤6+mark _; omega)
  simpa only [SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate


end
end SmallCharges46

namespace WeightedProfile46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (V 46) 46 77}

def Bad (p : Profile 11) (r : ℕ) := 32+r≤total p (fun i => i.val+1) ∧
  ¬(total p (fun i => (2^(r-(i.val+1))-1)*weight i)≤(2^r-1)*(total p weight-79))
instance (p : Profile 11) (r : ℕ) : Decidable (Bad p r) := by unfold Bad; infer_instance

theorem exclude (I : Finset (Block c)) (p : Profile 11) (fit : Fits p (counts I)) (r : ℕ) (bad : Bad p r) : False := by
  obtain ⟨J,_,jr⟩ := realize I p fit
  have size : 32+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact bad.1
  have bound := WeightedPlaceZeros.count c Boundary46.boundary (by rw [finrank_fin_fun]) (by decide) J r size
  have total := jr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)*wt t.val)
    (fun i => (2^(r-(i.val+1))-1)*weight i) (by
      intro i b _ wb
      have eq := b.property.1.2.2
      have diff : wt b.val-fee c b.val=i.val+1 := by unfold weight at wb; omega
      rw [diff,wb])
  rw [total,weight_sum jr] at bound
  exact bad.2 bound

#print axioms exclude
end
end WeightedProfile46

namespace SevenQuinticSeptic
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts CountProfiles ProjectiveCheckLift
open MirrorChecks (localCheck ambient_dim check_sum local_rank)
abbrev profile : Profile 11 := ![0,7,7,0,0,0,0,0,0,0,0]
variable {c : Code (V 46) 46 77}

theorem exclude (I : Finset (Block c)) (fit : Fits profile (counts I)) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I profile fit
  let b (i : J) := i.val.val
  have apart : Pairwise fun i j => Apart (b i) (b j) := by
    intro i j ne
    exact separate c Boundary46.boundary (by rw [finrank_fin_fun]) (by decide)
      i.val.property j.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  have weight : ∑ i : J,wt (b i)=84 := by
    change (∑ i : J,wt i.val.val)=84
    rw [Finset.sum_coe_sort J (fun t : Block c => wt t.val),weight_sum jr]
    decide +kernel
  let A (i : J) := localCheck c (b i)
  let H := (range c.enc).dualAnnihilator
  have inLocal (i : J) : A i≤Local 77 (b i) := Submodule.dualAnnihilator_anti le_sup_right
  have amb (i : J) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  have room : finrank F H+3≤∑ i : J,finrank F (A i) := by
    change finrank F (range c.enc).dualAnnihilator+3≤∑ i : J,finrank F (localCheck c i.val.val)
    rw [ambient_dim c (by rw [finrank_fin_fun]),check_sum c J,deficit_sum jr]
    decide +kernel
  obtain ⟨v,inj,ranks⟩ := SmallRelationPlane.exists_plane b 77 A H inLocal amb room
  let T := classSet c J 5
  let infinity := T.filter fun q => q.val.e≠0
  let finite := T\infinity
  have seven : T.card=7 := jr.numbers (1:Fin 11)
  have one : infinity.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have xp := (Finset.mem_filter.mp hx).2
    have yp := (Finset.mem_filter.mp hy).2
    have both := separate c Boundary46.boundary (by rw [finrank_fin_fun]) (by decide)
      x.property y.property (fun eq => ne (Subtype.ext eq))
    exact both.2.elim xp yp
  have many : 6≤finite.card := by
    rw [show finite=T\infinity from rfl,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),seven]
    change 6≤7-infinity.card
    omega
  let idx : ↥finite ↪ ↥J := ⟨fun j => ⟨j.val,(Finset.mem_filter.mp (Finset.mem_sdiff.mp j.property).1).1⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥J => z.val) h)⟩
  have five (i : ↥finite) : wt (b (idx i))=5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2
  have fin (i : ↥finite) : (b (idx i)).e=0 := by
    by_contra no
    exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.property).1,no⟩)
  have cap := ProjectiveQuinticBound.at_most_four b apart (fun i => i.val.property.1.1)
    (fun i => i.val.property.1.2.1) weight idx fin five v inj (fun i => by
      have d : finrank F (A (idx i))=wt (b (idx i))-fee c (b (idx i)) :=
        local_rank c _ (idx i).val.property.1.2.1
      have h := (idx i).val.property.1.2.2
      change 2*fee c (b (idx i))=wt (b (idx i))+1 at h
      have f := five i
      have r := ranks (idx i)
      omega)
  rw [Fintype.card_coe] at cap
  omega

#print axioms exclude
end
end SevenQuinticSeptic

namespace Rate46
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles

theorem propagate (absent : ¬Pack 46 78) (d : ℕ) : ∀ k,46≤k → Pack k d → 7*k≤4*d+9 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+10 := by omega
    by_cases low : k≤49
    · have endpoint : k=46 ∧ d=78 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent p
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := input_width p; omega : d≠0)
    obtain ⟨c⟩ := code_of_pack p
    have six : ∃ i,6≤width (c.read i) n n := by
      by_contra! small
      have cap := PriorMixed.RankFive.capacity c (fun i => by have h := small i; omega)
      rw [finrank_fin_fun] at cap
      omega
    obtain ⟨r,s,hr,limit,loss,child⟩ := step c (by omega) six
    have weak := slim_rate _ _ child
    have general := StrictSeven.bound _ s (by omega) child
    have mid := StrictThirtyEight.bound _ s (by omega : 38≤s) child
    have within : 39≤s := by omega
    have base := Width64.bound _ s within child
    have further := Width66.bound _ s (by omega : 40≤s) child
    have last := Width68.bound _ s (by omega : 41≤s) child
    have recent := Width70.bound _ s (by omega : 42≤s) child
    have prior := Width72.bound _ s (by omega : 43≤s) child
    have previous := Width74.bound _ s (by omega : 44≤s) child
    have prev45 := Rate45.propagate (ConditionalEndpoint45.absent CleanLocalCapacity.exclude) _ s (by omega : 45≤s) child
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

#print axioms propagate
end
end Rate46

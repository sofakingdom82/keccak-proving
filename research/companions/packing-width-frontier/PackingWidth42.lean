/-
The exact input width for 42 binary product channels is 71. The projection
kernels for small blocks form disjoint sets of nonzero binary relations. Their
cardinalities eliminate the remaining block profiles at width 70.
sofakingdom82 with Codex assistance, December 2026.
-/
import PackingMixedFields

namespace FifteenSlots
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
open BoundarySlots (mark mark_sum lowSlot slots)
open BoundaryCuts (classSet)
variable {k n : ℕ} {c : Full k n}

theorem free_quadratic (hyp : Hyp k n) (limit : k≤61) (I : Finset (BoundaryBlocks.Block c))
    (ten : (classSet c I 5).card=10) (b : BoundaryBlocks.Block c) (degree : wt b.val=15) : ¬Q.p∣b.val.p := by
  classical
  intro divides
  have degQ : 2≤Q.p.natDegree := by
    apply le_natDegree_of_ne_zero
    change (val quadratic).coeff 2≠0
    rw [coeff_val]
    decide
  have w := wQ
  unfold wt at w
  have hit : factor Q b.val := ⟨divides,by omega⟩
  let B := classSet c I 5
  have outside : b∉B := fun h => by have wc : wt b.val=5 := (Finset.mem_filter.mp h).2; omega
  let high : Fin 3 ⊕ (Unit ⊕ Fin 6) → Divisor := Sum.elim R (Sum.elim (fun _ => Q) H)
  have bound := slots hyp limit (insert b B) high (by
    rintro (j|j)
    · change 0<wt (R j); simp
    · rcases j with j|j
      · change 0<wt Q; simp
      · change 0<wt (H j); simp) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|rest
    · exact ⟨.inr (.inl ()),hit⟩
    have five : wt x.val=5 := (Finset.mem_filter.mp rest).2
    rcases high_cover x.val five with ⟨j,h⟩|⟨_,q,_⟩|⟨j,h⟩
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr (.inl ()),q⟩
    · exact ⟨.inr (.inr j),h ▸ factor_self _⟩)
  rw [Finset.card_insert_of_notMem outside] at bound
  change B.card=10 at ten
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at bound
  omega

theorem per_block (hyp : Hyp k n) (upper : k≤42) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (z : ℕ) (rate : z=7 ∨ z=8)
    (free : z=7 → wt b.val=15 → ¬Q.p∣b.val.p) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+z*mark (wt b.val=15) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 ∨ wt b.val=13 ∨ wt b.val=15 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h|h|h|h
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inl h); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inl h)); exact (clear s f).elim
    · obtain ⟨s,f⟩ := lowSlot b.val (Or.inr (Or.inr h)); exact (clear s f).elim
    · have cap : J.card≤3 := by
        by_contra! high
        exact Width53.no_seven h clear (BoundaryReaders.residue c id b clear J use 4 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤4 := by
        by_contra! high
        exact Width53.no_nine h clear (BoundaryReaders.residue c id b clear J use 5 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤5 := by
        by_contra! high
        exact UndecicCapacity.no_eleven h clear (BoundaryReaders.residue c id b clear J use 6 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤6 := by
        by_contra! high
        exact ExceptionalResidues.thirteen h clear (BoundaryReaders.residue c id b clear J use 7 (by omega))
      simpa [mark,clear,h] using cap
    · have cap : J.card≤z := by
        rcases rate with rfl|rfl
        · by_contra! high
          exact ExceptionalResidues.fifteen h clear (free rfl h) (BoundaryReaders.residue c id b clear J use 8 (by omega))
        · omega
      simpa [mark,clear,h] using cap
  · rcases shape with h|h|h|h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem account (hyp : Hyp k n) (upper : k≤42) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+
      (if (classSet c I 5).card=10 then 7 else 8)*(classSet c I 15).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let z := if (classSet c I 5).card=10 then 7 else 8
  have rate : z=7 ∨ z=8 := by unfold z; split <;> omega
  have free (b : BoundaryBlocks.Block c) (eq : z=7) (degree : wt b.val=15) : ¬Q.p∣b.val.p := by
    have ten : (classSet c I 5).card=10 := by unfold z at eq; split at eq <;> omega
    exact free_quadratic hyp (by omega) I ten b degree
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+z*mark (wt b.val=15)) := by
    apply Finset.sum_le_sum
    intro b hb
    exact per_block hyp upper id b z rate (free b) (bits b) (fun i hi => (Finset.mem_filter.mp hi).2 ▸ use i)
  let healthy := I.filter fun b => ¬Clear b.val
  have used := slots hyp (by omega) healthy place place_positive (by
    intro b hb
    have h : ¬ Clear b.val := (Finset.mem_filter.mp hb).2
    unfold Clear at h
    push_neg at h
    exact h)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at bound
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+z*(classSet c I 15).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  refine ⟨I,?_⟩
  change k≤11+_+_+_+_+_+_+z*_
  omega

end
end FifteenSlots

namespace MirrorCardinality
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
variable {ι α H : Type} [Fintype ι] [Fintype α] [AddCommGroup H] [Module F H] [FiniteDimensional F H]
variable {A : ι→Type} [∀ i,AddCommGroup (A i)] [∀ i,Module F (A i)] [∀ i,FiniteDimensional F (A i)]

theorem count (r : ℕ) (L : (∀ i,A i)→ₗ[F] H) (idx : α→ι)
    (surplus : finrank F H+r≤∑ i,finrank F (A i))
    (disjoint : ∀ s t,s≠t → ∀ x,L x=0 → x (idx s)=0 → x (idx t)=0 → x=0) :
    1+(∑ t, (2^(r-finrank F (A (idx t)))-1))≤2^r := by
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
  let pick (t : α) := (LinearMap.proj (idx t)).comp (T.subtype.comp lift)
  let J (t : α) := ker (pick t)
  let N (t : α) := {x : J t // x≠0}
  letI (t : α) : Fintype (J t) := Fintype.ofEquiv _ (Module.finBasis F (J t)).equivFun.toEquiv.symm
  letI (t : α) : Fintype (N t) := inferInstanceAs (Fintype {x : J t // x≠0})
  have bd (t : α) : 2^(r-finrank F (A (idx t)))-1≤Fintype.card (N t) := by
    have cut := (pick t).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at cut
    change finrank F (range (pick t))+finrank F (ker (pick t))=r at cut
    have cap := Submodule.finrank_le (range (pick t))
    have exp : r-finrank F (A (idx t))≤finrank F (J t) := by change _≤finrank F (ker (pick t)); omega
    have card : Fintype.card (J t)=2^(finrank F (J t)) := by
      simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F (J t)).equivFun.toEquiv
    change _≤Fintype.card {x : J t // ¬x=0}
    rw [Fintype.card_subtype_compl,card]
    simp only [Fintype.card_unique]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) exp) 1
  let f : (Σ t,N t)→(Fin r→F) := fun u => u.2.val.val
  have nz (u) : f u≠0 := fun eq => u.2.property (Subtype.ext eq)
  have fi : Function.Injective f := by
    rintro ⟨s,x⟩ ⟨t,y⟩ eq
    by_cases st : s=t
    · subst t
      exact congrArg (Sigma.mk s) (Subtype.ext (Subtype.ext eq))
    · have hx : (lift x.val.val).val (idx s)=0 := x.val.property
      have hy : (lift y.val.val).val (idx t)=0 := y.val.property
      change x.val.val=y.val.val at eq
      rw [eq] at hx
      have z := disjoint s t st (lift y.val.val).val (lift y.val.val).property hx hy
      have zero : lift y.val.val=0 := Subtype.ext z
      exact (y.property (Subtype.ext (inj (zero.trans (map_zero lift).symm)))).elim
  let all : Option (Σ t,N t)→(Fin r→F) := fun u => u.elim 0 f
  have ai : Function.Injective all := by
    rintro (_|x) (_|y) eq
    · rfl
    · exact (nz y eq.symm).elim
    · exact (nz x eq).elim
    · exact congrArg some (fi eq)
  have bound := Fintype.card_le_of_injective all ai
  simp only [Fintype.card_option,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,ZMod.card] at bound
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun (i : α) _ => bd i)
  omega

end
end MirrorCardinality

namespace WeightedMirror
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks MirrorChecks
variable {k m n : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] (c : Code U m n)

section Abstract
variable {ι α V : Type} [Fintype ι] [Fintype α] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem count_spaces (r : ℕ) (idx : α→ι) (A : ι→Submodule F V) (H : Submodule F V)
    (incl : ∀ i,A i≤H) (h : α→ℕ) (sizes : ∀ t,finrank F (A (idx t))=h t)
    (big : finrank F H+r≤∑ i,finrank F (A i))
    (dis : ∀ s t,s≠t → ∀ x : ∀ i,A i,(∑ i,(x i).val)=0 → x (idx s)=0 → x (idx t)=0 → x=0) :
    1+(∑ t,(2^(r-h t)-1))≤2^r := by
  classical
  let L := sumIn A H incl
  have same : (∑ t,(2^(r-h t)-1))=∑ t,(2^(r-finrank F (A (idx t)))-1) := by
    apply Finset.sum_congr rfl
    intro t _; rw [sizes t]
  rw [same]
  apply MirrorCardinality.count (ι:=ι) (α:=α) (A:=fun i => ↥(A i)) (H:=↥H) r L idx big
  intro s t ne x zero hs ht
  apply dis s t ne x _ hs ht
  exact (sumIn_val A H incl x).symm.trans (congrArg Subtype.val zero)
end Abstract

theorem count (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61) (r : ℕ)
    (I T : Finset (Block c)) (sub : T⊆I) (many : n+1-k+r≤∑ i∈I,(wt i.val-fee c i.val))
    (pair : ∀ i∈T,∀ j∈T,i≠j → (∑ t∈I,wt t.val)≤n+wt i.val+wt j.val) :
    1+(∑ t∈T,(2^(r-(wt t.val-fee c t.val))-1))≤2^r := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  let idx (i : T) : I := ⟨i.val,sub i.property⟩
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  rw [←Finset.sum_coe_sort T (fun t : Block c => 2^(r-(wt t.val-fee c t.val))-1)]
  apply count_spaces r idx A H incl (fun t : T => wt t.val.val-fee c t.val.val)
  · intro t; exact local_rank c t.val.val t.val.property.1.2.1
  · change finrank F (range c.enc).dualAnnihilator+r≤∑ i : I,finrank F (localCheck c i.val.val)
    rwa [ambient_dim c dim,check_sum c I]
  · intro s t ne x z hs ht
    have diff : idx s≠idx t := fun eq => ne (Subtype.ext (congrArg (fun v : I => v.val) eq))
    apply independent_two c hyp dim limit I x (idx s) (idx t) diff hs ht z
    rw [Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
    exact pair s.val s.property t.val t.property (fun e => ne (Subtype.ext e))

end
end WeightedMirror

namespace CountProfiles
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts
variable {k n m : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {c : Code U m n}

local instance : DecidableEq (Block c) := Classical.decEq _

variable {s : ℕ}
abbrev Profile (s : ℕ) := Fin s→ℕ
def weight (i : Fin s) := 2*i.val+3
def cost (i : Fin s) := i.val+2
def total (p : Profile s) (f : Fin s→ℕ) := ∑ i,p i*f i
def counts (I : Finset (Block c)) : Profile s := fun i => (classSet c I (weight i)).card
def Fits (p q : Profile s) := ∀ i,p i≤q i
instance (p q : Profile s) : Decidable (Fits p q) := by unfold Fits; infer_instance

structure Realizes (J : Finset (Block c)) (p : Profile s) : Prop where
  numbers : ∀ i,(classSet c J (weight i)).card=p i
  covered : ∀ j∈J,∃ i,0<p i ∧ wt j.val=weight i
  sum : ∀ (z : Block c→ℕ) (f : Fin s→ℕ),
    (∀ i,∀ j∈J,wt j.val=weight i → z j=f i) → (∑ j∈J,z j)=total p f

theorem realize (I : Finset (Block c)) (p : Profile s) (fit : Fits p (counts I)) :
    ∃ J⊆I,Realizes J p := by
  classical
  choose pieces subset number using fun i => Finset.exists_subset_card_eq (fit i)
  have hit {i j} (hj : j∈pieces i) : j∈I ∧ wt j.val=weight i := Finset.mem_filter.mp (subset i hj)
  have unique {i j : Fin s} (h : weight i=weight j) : i=j := by
    apply Fin.ext; unfold weight at h; omega
  let J := Finset.univ.biUnion pieces
  have part (i) : pieces i⊆J := fun _ hi => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  have source {j} (h : j∈J) : ∃ i,j∈pieces i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i,hi⟩
  have dis : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint pieces := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun _ a b => ne (unique ((hit a).2.symm.trans (hit b).2)))
  refine ⟨J,(fun j hj => by obtain ⟨i,hi⟩ := source hj; exact (hit hi).1),?_⟩
  constructor
  · intro i
    have eq : classSet c J (weight i)=pieces i := by
      ext j
      constructor
      · intro h
        obtain ⟨hj,wi⟩ := Finset.mem_filter.mp h
        obtain ⟨a,ha⟩ := source hj
        exact unique ((hit ha).2.symm.trans wi) ▸ ha
      · intro h; exact Finset.mem_filter.mpr ⟨part i h,(hit h).2⟩
    rw [eq,number]
  · intro j hj
    obtain ⟨i,hi⟩ := source hj
    exact ⟨i,(number i) ▸ Finset.card_pos.mpr ⟨j,hi⟩,(hit hi).2⟩
  · intro z f agree
    change (∑ j∈Finset.univ.biUnion pieces,z j)=_
    rw [Finset.sum_biUnion dis]
    apply Finset.sum_congr rfl
    intro i _
    have matchValues (j) (h : j∈pieces i) : z j=f i := agree i j (part i h) (hit h).2
    rw [Finset.sum_congr rfl matchValues]
    simp [number]

theorem weight_sum {J : Finset (Block c)} {p : Profile s} (h : Realizes J p) :
    (∑ j∈J,wt j.val)=total p weight := h.sum _ _ (fun _ _ _ h => h)

theorem cost_sum {J : Finset (Block c)} {p : Profile s} (h : Realizes J p) :
    (∑ j∈J,fee c j.val)=total p cost := by
  apply h.sum
  intro i j _ w
  have f := j.property.1.2.2
  unfold weight at w; unfold cost; omega

theorem deficit_sum {J : Finset (Block c)} {p : Profile s} (h : Realizes J p) :
    (∑ j∈J,(wt j.val-fee c j.val))=total p (fun i => i.val+1) := by
  apply h.sum
  intro i j _ w
  have f := j.property.1.2.2
  unfold weight at w; omega

theorem card {J : Finset (Block c)} {p : Profile s} (h : Realizes J p) :
    J.card=total p (fun _ => 1) := by
  simpa using h.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)

theorem rest {J I : Finset (Block c)} {p : Profile s} (sub : J⊆I) (h : Realizes J p) (i : Fin s) :
    (classSet c (I\J) (weight i)).card=(counts I i)-p i := by
  classical
  have eq : classSet c (I\J) (weight i)=classSet c I (weight i)\classSet c J (weight i) := by
    ext j; simp [classSet]; tauto
  have incl : classSet c J (weight i)⊆classSet c I (weight i) := Finset.filter_subset_filter _ sub
  rw [eq,Finset.card_sdiff_of_subset incl,h.numbers]
  rfl

end
end CountProfiles

namespace Census42
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts CountProfiles

structure Row where
  b : ℕ
  q : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
deriving Inhabited

def Row.values (r : Row) : Profile 7 := ![r.b,r.q,r.s,r.t,r.u,r.v,r.w]
def Row.weight (r : Row) := 3*r.b+5*r.q+7*r.s+9*r.t+11*r.u+13*r.v+15*r.w
def Row.price (r : Row) := 2*r.b+3*r.q+4*r.s+5*r.t+6*r.u+7*r.v+8*r.w
def fits (r : Row) (b q s t u v w : ℕ) := r.b≤b ∧ r.q≤q ∧ r.s≤s ∧ r.t≤t ∧ r.u≤u ∧ r.v≤v ∧ r.w≤w
instance (r b q s t u v w) : Decidable (fits r b q s t u v w) := by unfold fits; infer_instance

def passes (r : Row) := (r.weight≤69 → 42≤70-r.weight+r.price ∧ 210≤3*(70-r.weight)+8+5*r.price) ∧
    (69<r.weight → 42≤r.price)
instance (r) : Decidable (passes r) := by unfold passes; infer_instance
def obstacles : Array Row := #[
  ⟨0,0,10,0,0,0,0⟩,⟨0,0,0,6,0,0,0⟩,⟨0,0,0,0,4,0,0⟩,⟨0,0,0,0,0,3,0⟩,
  ⟨0,0,0,0,0,0,2⟩,⟨0,0,0,0,0,1,1⟩,⟨0,0,0,0,3,0,0⟩,⟨0,0,1,0,0,2,0⟩,
  ⟨0,0,0,3,1,0,0⟩,⟨0,0,0,2,0,0,1⟩,⟨0,0,0,1,1,1,0⟩,⟨0,0,1,0,1,0,1⟩,
  ⟨0,0,0,3,0,1,0⟩,⟨0,0,3,0,2,0,0⟩,⟨0,0,1,4,0,0,0⟩,⟨0,0,5,0,0,1,0⟩,
  ⟨0,0,4,0,0,0,1⟩,⟨0,0,4,1,1,0,0⟩,⟨0,0,5,2,0,0,0⟩,⟨0,0,0,0,2,1,0⟩,
  ⟨0,0,1,1,2,0,0⟩,⟨0,0,1,2,0,1,0⟩,⟨0,0,2,0,1,1,0⟩,⟨0,0,6,0,1,0,0⟩,
  ⟨0,0,0,0,2,0,1⟩,⟨0,0,0,1,0,2,0⟩,⟨0,0,0,5,0,0,0⟩,⟨0,0,2,1,0,0,1⟩,
  ⟨0,0,2,2,1,0,0⟩,⟨0,0,3,1,0,1,0⟩,⟨0,0,3,3,0,0,0⟩,⟨0,0,7,1,0,0,0⟩,
  ⟨0,0,9,0,0,0,0⟩,⟨0,0,0,2,2,0,0⟩,⟨0,0,0,0,1,2,0⟩,⟨0,0,0,1,1,0,1⟩,
  ⟨0,4,7,0,0,0,0⟩,⟨0,5,5,1,0,0,0⟩,⟨0,6,3,2,0,0,0⟩,⟨0,6,4,0,1,0,0⟩,
  ⟨0,7,1,3,0,0,0⟩,⟨0,7,2,1,1,0,0⟩,⟨0,7,3,0,0,1,0⟩,⟨0,7,5,0,0,0,0⟩,
  ⟨0,8,0,2,1,0,0⟩,⟨0,8,1,0,2,0,0⟩,⟨0,8,1,1,0,1,0⟩,⟨0,8,3,1,0,0,0⟩,
  ⟨0,9,0,0,1,1,0⟩,⟨0,9,1,2,0,0,0⟩,⟨0,9,2,0,1,0,0⟩,⟨0,7,0,4,0,0,0⟩,
  ⟨0,8,0,1,2,0,0⟩,⟨0,8,0,2,0,1,0⟩,⟨0,8,2,0,0,0,1⟩,⟨0,9,0,0,0,2,0⟩,
  ⟨0,9,0,1,0,0,1⟩,⟨1,2,8,0,0,0,0⟩,⟨1,3,6,1,0,0,0⟩,⟨1,4,4,2,0,0,0⟩,
  ⟨1,4,5,0,1,0,0⟩,⟨1,5,2,3,0,0,0⟩,⟨1,5,3,1,1,0,0⟩,⟨1,5,4,0,0,1,0⟩,
  ⟨1,5,6,0,0,0,0⟩,⟨1,6,1,2,1,0,0⟩,⟨1,6,2,0,2,0,0⟩,⟨1,6,2,1,0,1,0⟩,
  ⟨1,6,4,1,0,0,0⟩,⟨1,7,1,0,1,1,0⟩,⟨1,7,2,2,0,0,0⟩,⟨1,7,3,0,1,0,0⟩,
  ⟨1,8,0,3,0,0,0⟩,⟨1,8,1,1,1,0,0⟩,⟨1,8,2,0,0,1,0⟩,⟨1,9,1,0,0,0,1⟩,
  ⟨3,5,0,4,0,0,0⟩,⟨3,6,0,1,2,0,0⟩,⟨3,6,0,2,0,1,0⟩,⟨0,7,3,0,0,0,1⟩,
  ⟨0,8,1,1,0,0,1⟩,⟨0,9,0,0,1,0,1⟩,⟨0,10,0,1,1,0,0⟩,⟨0,10,1,0,0,1,0⟩,
  ⟨1,6,3,0,0,0,1⟩,⟨1,7,1,1,0,0,1⟩,⟨1,8,0,0,0,2,0⟩,⟨1,8,0,0,1,0,1⟩,
  ⟨1,9,0,0,2,0,0⟩,⟨1,9,0,1,0,1,0⟩,⟨2,3,7,0,0,0,0⟩,⟨2,4,5,1,0,0,0⟩,
  ⟨2,5,3,2,0,0,0⟩,⟨2,5,4,0,1,0,0⟩,⟨2,6,1,3,0,0,0⟩,⟨2,6,2,1,1,0,0⟩,
  ⟨2,6,3,0,0,1,0⟩,⟨2,7,0,2,1,0,0⟩,⟨2,7,1,0,2,0,0⟩,⟨2,7,1,1,0,1,0⟩,
  ⟨2,7,2,0,0,0,1⟩,⟨2,8,0,1,0,0,1⟩,⟨3,1,8,0,0,0,0⟩,⟨3,2,6,1,0,0,0⟩,
  ⟨3,3,4,2,0,0,0⟩,⟨3,3,5,0,1,0,0⟩,⟨3,4,2,3,0,0,0⟩,⟨3,4,3,1,1,0,0⟩,
  ⟨3,4,4,0,0,1,0⟩,⟨3,5,1,2,1,0,0⟩,⟨3,5,2,0,2,0,0⟩,⟨3,5,2,1,0,1,0⟩,
  ⟨3,5,3,0,0,0,1⟩,⟨3,6,1,0,1,1,0⟩,⟨3,6,1,1,0,0,1⟩,⟨3,7,0,0,1,0,1⟩]
def geometry : Array Row := #[
  ⟨0,10,0,3,0,0,0⟩,⟨0,10,4,0,0,0,0⟩,⟨1,9,4,0,0,0,0⟩,⟨1,10,2,1,0,0,0⟩,
  ⟨3,8,4,0,0,0,0⟩,⟨4,4,6,0,0,0,0⟩,⟨4,5,4,1,0,0,0⟩,⟨4,6,2,2,0,0,0⟩,
  ⟨4,6,3,0,1,0,0⟩,⟨4,6,5,0,0,0,0⟩,⟨4,7,3,1,0,0,0⟩,⟨5,6,2,0,0,0,1⟩]
def row (i : Fin 116) := obstacles[i.val]!
def last (i : Fin 12) := geometry[i.val]!

theorem invalid : ∀ i,¬passes (row i) := by decide +kernel
end Census42

namespace Census42
private def Below (a b : Row) := fits a b.b b.q b.s b.t b.u b.v b.w
private instance (a b : Row) : Decidable (Below a b) := by unfold Below; infer_instance
private def readers (x : Row) := x.b+2*x.q+3*x.s+4*x.t+5*x.u+6*x.v+7*x.w
private def Guard (l h : Row) := 11<l.b+l.q ∨ readers h+(if l.q=10 ∧ h.q=10 then 0 else h.w)<31
private instance (l h : Row) : Decidable (Guard l h) := by unfold Guard; infer_instance
private inductive Axis | b | q | s | t | u | v | w
private def get (x : Row) : Axis→ℕ
  | .b => x.b
  | .q => x.q
  | .s => x.s
  | .t => x.t
  | .u => x.u
  | .v => x.v
  | .w => x.w
private def put (x : Row) (v : ℕ) : Axis→Row
  | .b => {x with b:=v}
  | .q => {x with q:=v}
  | .s => {x with s:=v}
  | .t => {x with t:=v}
  | .u => {x with u:=v}
  | .v => {x with v:=v}
  | .w => {x with w:=v}

private theorem below_trans {a b c : Row} (ab : Below a b) (bc : Below b c) : Below a c := by
  unfold Below fits at *
  exact ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.1.trans bc.2.2.1,
    ab.2.2.2.1.trans bc.2.2.2.1,ab.2.2.2.2.1.trans bc.2.2.2.2.1,ab.2.2.2.2.2.1.trans bc.2.2.2.2.2.1,ab.2.2.2.2.2.2.trans bc.2.2.2.2.2.2⟩

private theorem trim_hi (x h : Row) (j : Axis) (c : ℕ) (le : Below x h) (cut : get x j<c) : Below x (put h (c-1) j) := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem trim_lo (l x : Row) (j : Axis) (c : ℕ) (le : Below l x) (cut : c≤get x j) : Below (put l c j) x := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem skipped (x l h : Row) (lo : Below l x) (hi : Below x h) (g : Guard l h)
    (slots : x.b+x.q≤11) (many : 31≤readers x+(if x.q=10 then 0 else x.w)) : False := by
  unfold Guard readers at g
  unfold Below fits at lo hi
  unfold readers at many
  split_ifs at g many <;> omega

private inductive Tree
  | skip
  | g (i : Fin 12)
  | o (i : Fin 116)
  | branch (j : Axis) (cut : ℕ) (low high : Tree)

private def Tree.valid : Tree→Row→Row→Bool
  | .skip,l,h => decide (Guard l h)
  | .g i,l,_ => decide (Below (last i) l)
  | .o i,l,_ => decide (Below (row i) l)
  | .branch j c a b,l,h => a.valid l (put h (c-1) j) && b.valid (put l c j) h

private theorem Tree.sound (tree : Tree) (x : Row) (slots : x.b+x.q≤11)
    (many : 31≤readers x+(if x.q=10 then 0 else x.w)) :
    ∀ l h,tree.valid l h=true → Below l x → Below x h → (∃ i,Below (last i) x) ∨ ∃ i,Below (row i) x := by
  induction tree with
  | skip =>
    intro l h ok lo hi
    exact (skipped x l h lo hi (of_decide_eq_true ok) slots many).elim
  | g i =>
    intro l h ok lo _
    exact Or.inl ⟨i,below_trans (of_decide_eq_true ok) lo⟩
  | o i =>
    intro l h ok lo _
    exact Or.inr ⟨i,below_trans (of_decide_eq_true ok) lo⟩
  | branch j c a b left right =>
    intro l h ok lo hi
    change _ && _ = true at ok
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp ok
    by_cases cut : get x j<c
    · exact left _ _ low lo (trim_hi x h j c hi cut)
    · exact right _ _ high (trim_lo l x j c lo (Nat.le_of_not_gt cut)) hi

private def lower : Row := ⟨0,0,0,0,0,0,0⟩
private def upper : Row := ⟨5,10,9,5,3,2,1⟩

private def certificate : Tree :=
  .branch .v 2
    (.branch .t 5
    (.branch .s 9
    (.branch .t 4
    (.branch .t 3
    (.branch .s 8
    (.branch .s 7
    (.branch .s 6
    (.branch .q 10
    (.branch .s 3
    (.branch .v 1
    (.branch .w 1
    (.branch .u 3
    (.branch .q 9
    (.branch .u 2
    (.branch .t 1
    (.branch .q 8 (.skip)
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip) (.skip))))
    (.branch .q 8
    (.branch .s 1
    (.branch .b 3 (.skip)
    (.branch .q 7 (.skip)
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 97)))))
    (.branch .q 1 (.skip)
    (.branch .b 1
    (.branch .s 2 (.skip)
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 28))))
    (.branch .q 7
    (.branch .t 2
    (.branch .q 6 (.skip)
    (.branch .s 2 (.skip)
    (.branch .b 2 (.skip)
    (.branch .u 1 (.skip) (.o 95)))))
    (.branch .u 1
    (.branch .b 5 (.skip)
    (.branch .q 6 (.skip)
    (.branch .s 2 (.skip) (.g 7))))
    (.branch .q 4 (.skip)
    (.branch .b 3
    (.branch .s 2 (.skip) (.o 28))
    (.branch .q 5
    (.branch .s 2 (.skip) (.o 28)) (.o 109))))))
    (.branch .s 2
    (.branch .t 2
    (.branch .b 5 (.skip) (.skip))
    (.branch .u 1 (.skip) (.o 65)))
    (.branch .t 2
    (.branch .u 1 (.skip) (.o 41)) (.o 70)))))))
    (.branch .b 5
    (.branch .t 2
    (.branch .s 1 (.skip)
    (.branch .u 1 (.skip)
    (.branch .b 1
    (.branch .s 2 (.skip) (.o 41)) (.o 73))))
    (.branch .u 1
    (.branch .s 2
    (.branch .b 4 (.skip) (.skip))
    (.branch .b 1 (.skip) (.o 70))) (.o 44))) (.skip))))
    (.branch .s 1
    (.branch .q 4 (.skip)
    (.branch .t 2
    (.branch .t 1
    (.branch .b 5 (.skip)
    (.branch .q 8 (.skip) (.skip)))
    (.branch .b 3
    (.branch .q 8 (.skip) (.o 52))
    (.branch .q 6 (.skip) (.o 77)))) (.o 33)))
    (.branch .t 1
    (.branch .q 1 (.skip)
    (.branch .q 5 (.skip)
    (.branch .q 8
    (.branch .b 3
    (.branch .q 7 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.o 66))))
    (.branch .q 7
    (.branch .s 2 (.skip) (.o 110)) (.o 98))) (.o 45)))) (.o 20))))
    (.branch .u 2
    (.branch .b 1
    (.branch .t 2
    (.branch .s 2 (.skip)
    (.branch .u 1 (.skip) (.o 50)))
    (.branch .s 1
    (.branch .u 1 (.skip) (.o 44)) (.o 49)))
    (.branch .b 5
    (.branch .b 4
    (.branch .s 1
    (.branch .t 2 (.skip)
    (.branch .u 1 (.skip) (.o 44)))
    (.branch .b 3
    (.branch .u 1
    (.branch .t 2 (.skip) (.o 49))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 73)) (.o 50))) (.skip))) (.skip)) (.skip)))
    (.branch .b 1
    (.branch .s 1
    (.branch .t 1 (.skip) (.o 52)) (.o 45)) (.o 88)))) (.o 6))
    (.branch .t 2
    (.branch .s 1
    (.branch .u 2
    (.branch .q 1 (.skip)
    (.branch .q 9
    (.branch .q 2 (.skip)
    (.branch .t 1
    (.branch .q 8
    (.branch .b 3 (.skip)
    (.branch .q 7 (.skip)
    (.branch .u 1 (.skip) (.o 115))))
    (.branch .b 1 (.skip)
    (.branch .u 1 (.skip) (.o 87))))
    (.branch .u 1
    (.branch .q 8
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .b 3 (.skip) (.o 101))) (.o 35))))
    (.branch .b 3
    (.branch .t 1
    (.branch .u 1 (.skip) (.o 81)) (.o 56)) (.skip)))) (.o 24))
    (.branch .u 1
    (.branch .q 9
    (.branch .q 8
    (.branch .b 1
    (.branch .s 2 (.skip)
    (.branch .t 1 (.skip) (.o 27)))
    (.branch .q 1 (.skip)
    (.branch .q 7
    (.branch .s 2
    (.branch .q 6 (.skip)
    (.branch .b 3 (.skip)
    (.branch .t 1 (.skip) (.o 114))))
    (.branch .t 1
    (.branch .b 5 (.skip)
    (.branch .q 6 (.skip) (.g 11))) (.o 27)))
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 85))
    (.branch .b 2
    (.branch .t 1 (.skip) (.o 27)) (.o 100))))))
    (.branch .s 2
    (.branch .t 1
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip) (.skip))) (.o 80)) (.o 54)))
    (.branch .b 1
    (.branch .s 2
    (.branch .t 1 (.skip) (.o 56)) (.o 54)) (.o 75))) (.o 11))) (.o 9)))
    (.branch .u 2
    (.branch .w 1
    (.branch .t 1
    (.branch .q 1 (.skip)
    (.branch .q 9
    (.branch .s 1
    (.branch .b 3 (.skip)
    (.branch .b 4 (.skip)
    (.branch .q 8 (.skip) (.skip))))
    (.branch .q 2 (.skip)
    (.branch .s 2
    (.branch .q 5 (.skip)
    (.branch .q 6 (.skip)
    (.branch .b 3
    (.branch .q 8 (.skip)
    (.branch .b 1 (.skip)
    (.branch .u 1 (.skip) (.o 69))))
    (.branch .u 1 (.skip) (.o 113)))))
    (.branch .u 1
    (.branch .q 8
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .b 1 (.skip) (.o 74))) (.o 22)))))
    (.branch .b 3
    (.branch .u 1
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.o 74))) (.o 48)) (.skip))))
    (.branch .q 1 (.skip)
    (.branch .u 1
    (.branch .t 2
    (.branch .q 9
    (.branch .s 1
    (.branch .b 5 (.skip)
    (.branch .q 8 (.skip) (.skip)))
    (.branch .q 5 (.skip)
    (.branch .q 8
    (.branch .b 3
    (.branch .q 7 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.o 67))))
    (.branch .q 7
    (.branch .s 2 (.skip) (.o 111)) (.o 99))) (.o 46))))
    (.branch .b 1
    (.branch .s 1 (.skip) (.o 46)) (.o 89)))
    (.branch .s 1
    (.branch .q 2 (.skip)
    (.branch .q 6 (.skip)
    (.branch .b 3
    (.branch .q 8 (.skip) (.o 53)) (.o 78)))) (.o 21))) (.o 10)))) (.o 5)) (.o 19)))
    (.branch .v 1
    (.branch .w 1
    (.branch .u 3
    (.branch .t 2
    (.branch .u 2
    (.branch .q 9
    (.branch .q 8
    (.branch .u 1
    (.branch .s 4
    (.branch .b 3 (.skip)
    (.branch .q 7 (.skip)
    (.branch .b 4 (.skip)
    (.branch .t 1 (.skip) (.g 10)))))
    (.branch .q 1 (.skip)
    (.branch .q 7
    (.branch .t 1
    (.branch .b 3 (.skip)
    (.branch .q 6 (.skip)
    (.branch .b 4 (.skip)
    (.branch .s 5 (.skip) (.g 9)))))
    (.branch .q 2 (.skip)
    (.branch .q 6
    (.branch .b 1 (.skip)
    (.branch .b 2 (.skip)
    (.branch .s 5
    (.branch .b 4 (.skip)
    (.branch .q 5 (.skip) (.g 6)))
    (.branch .q 4 (.skip) (.o 91)))))
    (.branch .b 1
    (.branch .s 5 (.skip) (.o 37)) (.o 68)))))
    (.branch .b 5
    (.branch .t 1
    (.branch .s 5 (.skip) (.o 43))
    (.branch .b 1
    (.branch .s 5 (.skip) (.o 37)) (.o 68))) (.skip)))))
    (.branch .s 4
    (.branch .b 1
    (.branch .q 7 (.skip)
    (.branch .t 1 (.skip) (.o 41)))
    (.branch .q 4 (.skip)
    (.branch .t 1
    (.branch .b 5
    (.branch .q 7 (.skip) (.o 71))
    (.branch .q 6 (.skip) (.g 8)))
    (.branch .b 3
    (.branch .q 5 (.skip) (.o 62)) (.o 107)))))
    (.branch .q 1 (.skip)
    (.branch .q 7
    (.branch .q 6
    (.branch .t 1
    (.branch .b 1 (.skip)
    (.branch .s 5
    (.branch .b 2 (.skip)
    (.branch .q 5 (.skip) (.o 93)))
    (.branch .b 3
    (.branch .q 5 (.skip) (.o 60))
    (.branch .q 3 (.skip) (.o 105))))) (.o 17)) (.o 39)) (.o 39)))))
    (.branch .s 5
    (.branch .b 5
    (.branch .b 4
    (.branch .u 1
    (.branch .t 1
    (.branch .b 3 (.skip)
    (.branch .s 4 (.skip) (.g 4))) (.o 47))
    (.branch .b 1
    (.branch .s 4
    (.branch .t 1 (.skip) (.o 41)) (.o 39)) (.o 71))) (.skip)) (.skip)) (.o 43)))
    (.branch .b 3
    (.branch .t 1
    (.branch .s 5
    (.branch .u 1
    (.branch .b 1 (.skip)
    (.branch .s 4 (.skip) (.g 2))) (.o 50)) (.o 43)) (.o 47)) (.skip))) (.o 13))
    (.branch .s 5
    (.branch .q 9
    (.branch .q 8
    (.branch .q 7
    (.branch .u 1
    (.branch .q 3 (.skip)
    (.branch .q 6
    (.branch .b 3
    (.branch .q 5 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 4 (.skip) (.o 59))))
    (.branch .q 5
    (.branch .s 4 (.skip) (.o 104)) (.o 92))) (.o 38))) (.o 28)) (.o 38)) (.o 38)) (.o 38)) (.o 18))) (.o 6))
    (.branch .s 4
    (.branch .t 1
    (.branch .u 1
    (.branch .q 5 (.skip)
    (.branch .b 3
    (.branch .q 7
    (.branch .b 1 (.skip)
    (.branch .q 6 (.skip) (.o 84))) (.o 79)) (.o 112))) (.o 11)) (.o 27)) (.o 16)))
    (.branch .t 1
    (.branch .u 1
    (.branch .s 5
    (.branch .q 9
    (.branch .w 1
    (.branch .q 4 (.skip)
    (.branch .q 5
    (.branch .b 3 (.skip)
    (.branch .s 4 (.skip) (.o 108)))
    (.branch .q 7
    (.branch .s 4
    (.branch .b 3 (.skip)
    (.branch .q 6 (.skip) (.o 96)))
    (.branch .b 1 (.skip) (.o 63))) (.o 42)))) (.o 5)) (.o 42)) (.o 15)) (.o 22)) (.o 29))))
    (.branch .b 3
    (.branch .b 2
    (.branch .t 1
    (.branch .v 1
    (.branch .u 2
    (.branch .s 5
    (.branch .s 2
    (.branch .w 1 (.skip)
    (.branch .u 1
    (.branch .b 1 (.skip)
    (.branch .s 1 (.skip) (.o 75))) (.o 81)))
    (.branch .u 1
    (.branch .s 4
    (.branch .w 1 (.skip) (.o 54)) (.g 1)) (.o 50))) (.g 1))
    (.branch .b 1
    (.branch .s 1
    (.branch .u 3
    (.branch .w 1 (.skip) (.o 24)) (.o 6)) (.o 45)) (.o 88)))
    (.branch .s 1
    (.branch .u 1
    (.branch .w 1 (.skip) (.o 5)) (.o 48)) (.o 83)))
    (.branch .s 3
    (.branch .u 1
    (.branch .t 2
    (.branch .w 1
    (.branch .v 1
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.g 3)))
    (.branch .b 1
    (.branch .s 1 (.skip) (.o 46)) (.o 89))) (.o 56))
    (.branch .s 1
    (.branch .v 1
    (.branch .w 1 (.skip) (.o 9)) (.o 53)) (.o 49))) (.o 82)) (.o 47))) (.skip)) (.skip)))
    (.branch .u 1
    (.branch .v 1
    (.branch .t 2
    (.branch .q 5
    (.branch .w 1
    (.branch .t 1
    (.branch .b 5 (.skip)
    (.branch .q 4 (.skip) (.g 5)))
    (.branch .b 3
    (.branch .b 1 (.skip)
    (.branch .q 4 (.skip) (.o 58)))
    (.branch .q 2 (.skip) (.o 103)))) (.o 16))
    (.branch .b 1
    (.branch .q 8
    (.branch .t 1
    (.branch .q 7
    (.branch .w 1 (.skip) (.o 16)) (.o 43)) (.o 37)) (.o 43)) (.o 64))) (.o 18)) (.o 15)) (.o 23)))
    (.branch .t 1
    (.branch .q 5
    (.branch .u 1
    (.branch .v 1
    (.branch .w 1
    (.branch .q 4
    (.branch .b 3 (.skip)
    (.branch .q 3 (.skip) (.o 90))) (.o 36)) (.o 16)) (.o 15)) (.o 23)) (.o 36)) (.o 31)))
    (.branch .t 1
    (.branch .q 5
    (.branch .u 1
    (.branch .v 1
    (.branch .q 2
    (.branch .w 1
    (.branch .b 3 (.skip)
    (.branch .q 1 (.skip) (.o 102))) (.o 16))
    (.branch .b 1
    (.branch .q 4
    (.branch .w 1 (.skip) (.o 16)) (.o 36)) (.o 57))) (.o 15)) (.o 23)) (.o 36)) (.o 31)))
    (.branch .s 4
    (.branch .u 1
    (.branch .v 1
    (.branch .s 3
    (.branch .q 10
    (.branch .w 1
    (.branch .q 9
    (.branch .q 8
    (.branch .s 1
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .q 4 (.skip)
    (.branch .q 7
    (.branch .b 3
    (.branch .q 6 (.skip)
    (.branch .b 1 (.skip)
    (.branch .s 2 (.skip) (.o 61))))
    (.branch .q 6
    (.branch .s 2 (.skip) (.o 106)) (.o 94))) (.o 40))))
    (.branch .b 1
    (.branch .s 1 (.skip) (.o 40)) (.o 72)))
    (.branch .b 1
    (.branch .s 1 (.skip) (.o 40)) (.o 72))) (.o 9)) (.g 0)) (.o 30)) (.o 12)) (.o 8)) (.o 30)))
    (.branch .s 1
    (.branch .u 1
    (.branch .v 1
    (.branch .w 1
    (.branch .q 5 (.skip)
    (.branch .q 6
    (.branch .b 3 (.skip) (.o 76))
    (.branch .b 3
    (.branch .q 7 (.skip) (.o 51)) (.o 76)))) (.o 9)) (.o 12)) (.o 8)) (.o 14))) (.o 32)) (.o 26))
    (.branch .s 1
    (.branch .t 1
    (.branch .u 1
    (.branch .w 1
    (.branch .q 1 (.skip)
    (.branch .q 6 (.skip)
    (.branch .q 8
    (.branch .b 5 (.skip)
    (.branch .q 7 (.skip) (.skip)))
    (.branch .b 1
    (.branch .q 9 (.skip) (.o 55)) (.o 86))))) (.o 5)) (.o 34)) (.o 25)) (.o 7))

set_option maxRecDepth 4096 in
private theorem checked : certificate.valid lower upper=true := by decide +kernel

theorem covers (u : Fin 4) (v : Fin 3) (w : Fin 2) (b : Fin 6) (q : Fin 11) (s : Fin 10) (t : Fin 6)
    (slots : b.val+q.val≤11)
    (many : 31≤b.val+2*q.val+3*s.val+4*t.val+5*u.val+6*v.val+7*w.val+(if q.val=10 then 0 else w.val)) :
    (∃ i,fits (last i) b q s t u v w) ∨ ∃ i,fits (row i) b q s t u v w := by
  let x : Row := ⟨b,q,s,t,u,v,w⟩
  have lo : Below lower x := by simp [Below,fits,lower,x]
  have hi : Below x upper := ⟨Nat.le_of_lt_succ b.isLt,Nat.le_of_lt_succ q.isLt,Nat.le_of_lt_succ s.isLt,Nat.le_of_lt_succ t.isLt,Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ v.isLt,Nat.le_of_lt_succ w.isLt⟩
  exact certificate.sound x slots many lower upper checked lo hi

end Census42

namespace Census42
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts CountProfiles

theorem convert (r : Row) (p : Profile 7) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) :
    Fits r.values p := by
  rcases h with ⟨a,b,c,d,e,f,g⟩
  intro i
  fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact g

theorem amount (r : Row) : total r.values CountProfiles.weight=r.weight ∧ total r.values cost=r.price := by
  simp [total,Row.values,Row.weight,Row.price,CountProfiles.weight,CountProfiles.cost,Fin.sum_univ_succ,Nat.mul_comm,Nat.add_assoc]

theorem force {c : Code (PackingReduction.V 42) 42 69} (hyp : Hyp 42 69) (I : Finset (Block c))
    (cubes : (counts (s:=7) I 0)≤5) (quints : (counts (s:=7) I 1)≤10) (slots : counts (s:=7) I 0+counts (s:=7) I 1≤11)
    (readers : 31≤counts (s:=7) I 0+2*counts (s:=7) I 1+3*counts (s:=7) I 2+4*counts (s:=7) I 3+5*counts (s:=7) I 4+6*counts (s:=7) I 5+7*counts (s:=7) I 6+
      (if counts (s:=7) I 1=10 then 0 else counts (s:=7) I 6)) : ∃ i,Fits (last i).values (counts (s:=7) I) := by
  let p := counts (s:=7) I
  have checked (r : Row) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) : passes r := by
    obtain ⟨J,_,proof⟩ := realize I _ (convert r p h)
    have test := BoundaryCuts.test c hyp (by rw [finrank_fin_fun]) (by decide) J
    dsimp only at test
    rw [weight_sum proof,cost_sum proof,(amount r).1,(amount r).2] at test
    exact test
  have h2 : p 2<10 := by
    by_contra! too
    exact invalid 0 (checked (row 0) ⟨Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h3 : p 3<6 := by
    by_contra! too
    exact invalid 1 (checked (row 1) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h4 : p 4<4 := by
    by_contra! too
    exact invalid 2 (checked (row 2) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _⟩)
  have h5 : p 5<3 := by
    by_contra! too
    exact invalid 3 (checked (row 3) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _⟩)
  have h6 : p 6<2 := by
    by_contra! too
    exact invalid 4 (checked (row 4) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too⟩)
  let b : Fin 6 := ⟨p 0,Nat.lt_succ_of_le cubes⟩
  let q : Fin 11 := ⟨p 1,Nat.lt_succ_of_le quints⟩
  let s : Fin 10 := ⟨p 2,h2⟩
  let t : Fin 6 := ⟨p 3,h3⟩
  let u : Fin 4 := ⟨p 4,h4⟩
  let v : Fin 3 := ⟨p 5,h5⟩
  let w : Fin 2 := ⟨p 6,h6⟩
  rcases covers u v w b q s t slots readers with ⟨i,yes⟩|⟨i,no⟩
  · exact ⟨i,convert _ p yes⟩
  · exact (invalid i (checked _ no)).elim

end Census42

namespace Geometry42
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (PackingReduction.V 42) 42 69}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 42 69) (I : Finset (Block c)) (r : ℕ) (p q : Profile 7)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 28+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤69+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤69+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 69+1-42+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := WeightedMirror.count c hyp (by rw [finrank_fin_fun]) (by decide) r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  omega

theorem exclude (hyp : Hyp 42 69) (I : Finset (Block c)) (i : Fin 12) (h : Fits (Census42.last i).values (counts I)) : False := by
  fin_cases i
  · apply mirror hyp I 3 _ ![0,10,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![0,10,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,9,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,10,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,8,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![4,0,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,6,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 3 _ ![1,7,0,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I 2 _ ![5,0,0,0,0,0,0] h <;> decide +kernel

end
end Geometry42

namespace Width70
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37
open BoundaryBlocks BoundaryCuts CountProfiles

theorem boundary : Hyp 42 69 where
  line := by decide
  minimal d p := by have h := Width68.bound d 42 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<41
    · exact Width68.boundary.earlier k d early p
    · have eq : k=41 := by omega
      subst k
      have floor := (Width68.exact41 d).1 p
      omega

theorem absent42 : ¬Pack 42 70 := by
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=42) (n:=69) h
  obtain ⟨I,many⟩ := FifteenSlots.account boundary (by decide) (by decide) id
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits boundary (by decide) I
  have number : 31≤counts (s:=7) I 0+2*counts (s:=7) I 1+3*counts (s:=7) I 2+4*counts (s:=7) I 3+5*counts (s:=7) I 4+6*counts (s:=7) I 5+7*counts (s:=7) I 6+
      (if counts (s:=7) I 1=10 then 0 else counts (s:=7) I 6) := by
    change 42≤11+counts (s:=7) I 0+2*counts (s:=7) I 1+3*counts (s:=7) I 2+4*counts (s:=7) I 3+5*counts (s:=7) I 4+6*counts (s:=7) I 5+
      (if counts (s:=7) I 1=10 then 7 else 8)*counts (s:=7) I 6 at many
    by_cases eq : counts (s:=7) I 1=10 <;> simp only [eq,ite_true,ite_false] at * <;> omega
  obtain ⟨i,fit⟩ := Census42.force boundary I cubes quints slots number
  exact Geometry42.exclude boundary I i fit

theorem exact42 (d : ℕ) : Pack 42 d ↔ 71≤d := by
  constructor
  · intro p
    by_contra! fail
    exact absent42 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 42 (by decide) (by decide)
    have p : Pack 42 71 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,42≤k → Pack k d → 7*k≤4*d+13 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width68.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+14 := by omega
    by_cases low : k≤45
    · have endpoint : k=42 ∧ d=70 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent42 p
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
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

end
end Width70

namespace ExactThrough42
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤42) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  by_cases old : k≤41
  · exact ExactThrough41.optimal_width lo old
  · have eq : k=42 := by omega
    subst k
    exact Width70.exact42 d

theorem lower66 {d : ℕ} (p : Pack 66 d) : 113≤d := by
  have bound := Width70.bound d 66 (by decide) p
  omega
end ExactThrough42

#print axioms WeightedMirror.count
#print axioms Geometry42.exclude
#print axioms Width70.absent42
#print axioms ExactThrough42.optimal_width
#print axioms Width70.bound
#print axioms ExactThrough42.lower66

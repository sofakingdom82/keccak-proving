import PackingWidth43

namespace FullInterpolation
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37
open NineQuintics RelativeCuts DivisorAmbient BoundaryBlocks
open DisjointDivisorChecks (accumulate multiple_anti)
variable {k m n : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- The interpolation budget includes the case where the total weight is exactly
the dimension of the polynomial coefficient space. -/
theorem complement_at {a b : Divisor} (sep : Apart a b) (wa : wt a≤n) (wb : wt b≤n)
    (total : wt a+wt b≤n+1) : multiples n a⊔multiples n b=⊤ := by
  by_cases below : wt a+wt b≤n
  · exact DisjointDivisorChecks.complement sep below
  have dis : multiples n a⊓multiples n b=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot F).mpr
    by_contra nz
    have nx : (x:P)≠0 := fun zero => nz (Subtype.ext zero)
    have ab := combine sep ((membership a wa x nx).mp hx.1) ((membership b wb x nx).mp hx.2)
    have cap := factor_wt ab
    rw [wt_mul,wt_lift nx x.property] at cap
    omega
  apply Submodule.eq_top_of_finrank_eq
  have add := Submodule.finrank_sup_add_finrank_inf_eq (multiples n a) (multiples n b)
  rw [dis,finrank_bot,DivisorAmbient.rank a wa,DivisorAmbient.rank b wb] at add
  rw [dimD]
  omega

variable {ι : Type} (b : ι→Divisor) (apartPairs : Pairwise fun i j => Apart (b i) (b j))
include apartPairs in
/-- A linear relation between checks on disjoint blocks needs more total
weight than the ambient degree bound. -/
theorem independent (positive : ∀ i,0<wt (b i)) (bounded : ∀ i,wt (b i)≤n)
    (I : Finset ι) (low : (∑ i∈I,wt (b i))≤n+1)
    (f : ι→Module.Dual F (D n)) (kill : ∀ i∈I,multiples n (b i)≤ker (f i))
    (sum : ∀ x, (∑ i∈I,f i x)=0) (i : ι) (hi : i∈I) : f i=0 := by
  classical
  let J := I.erase i
  have weights := Finset.sum_erase_add (s:=I) (fun j => wt (b j)) hi
  obtain ⟨a,w,parts,away⟩ := accumulate b apartPairs J
  have pos := positive i
  have wp : wt a+wt (b i)≤n+1 := by
    change (∑ j∈J,wt (b j))+wt (b i)=_ at weights
    omega
  have z : multiples n a≤ker (f i) := by
    intro x hx
    have van (j) (hj : j∈J) : f j x=0 :=
      kill j (Finset.mem_of_mem_erase hj) (multiple_anti (parts j hj) (by omega) hx)
    have ss := Finset.sum_erase_add (s:=I) (fun j => f j x) hi
    change (∑ j∈J,f j x)+f i x=_ at ss
    rw [Finset.sum_eq_zero van,zero_add,sum x] at ss
    exact ss
  have sup := sup_le (kill i hi) z
  have full := complement_at (away i (Finset.notMem_erase i I)) (bounded i) (by omega) (by omega : wt (b i)+wt a≤n+1)
  rw [full] at sup
  exact LinearMap.ker_eq_top.mp (top_unique sup)

theorem two_zero {ι : Type} [Fintype ι] (b : ι→Divisor)
    (apart : Pairwise fun i j => Apart (b i) (b j)) (f : ι→Module.Dual F (D n))
    (positive : ∀ i,0<wt (b i)) (bounded : ∀ i,wt (b i)≤n)
    (kill : ∀ i,multiples n (b i)≤ker (f i)) (sum : ∀ y,(∑ i,f i y)=0)
    (i j : ι) (diff : i≠j) (zi : f i=0) (zj : f j=0)
    (cap : (∑ t,wt (b t))≤n+1+wt (b i)+wt (b j)) (t : ι) : f t=0 := by
  classical
  let J := (Finset.univ.erase i).erase j
  have mem : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨diff.symm,Finset.mem_univ _⟩
  have weights := Finset.sum_erase_add (s:=Finset.univ.erase i) (fun t => wt (b t)) mem
  have full := Finset.sum_erase_add (s:=Finset.univ) (fun t => wt (b t)) (Finset.mem_univ i)
  change (∑ t∈J,wt (b t))+wt (b j)=_ at weights
  have low : (∑ t∈J,wt (b t))≤n+1 := by omega
  by_cases hi : t=i
  · exact hi ▸ zi
  by_cases hj : t=j
  · exact hj ▸ zj
  have part : t∈J := Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩
  apply FullInterpolation.independent b apart positive bounded J low f (fun u _ => kill u) _ t part
  intro y
  have one := Finset.sum_erase_add (s:=Finset.univ.erase i) (fun z => f z y) mem
  have two := Finset.sum_erase_add (s:=Finset.univ) (fun z => f z y) (Finset.mem_univ i)
  simp only [zi,zj,LinearMap.zero_apply,add_zero] at one two
  exact one.trans (two.trans (sum y))


open MirrorChecks (localCheck ambient_dim check_sum local_rank)
variable (c : Code U m n)

theorem independent_two (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61)
    (I : Finset (Block c)) (x : ∀ i : I,localCheck c i.val.val)
    (s t : I) (diff : s≠t) (xs : x s=0) (xt : x t=0)
    (zero : (∑ i : I,(x i).val)=0)
    (cap : (∑ i : I,wt i.val.val)≤n+1+wt s.val.val+wt t.val.val) : x=0 := by
  classical
  let f (i : I) : Module.Dual F (D n) := (x i).val
  have zs : f s=0 := congrArg Subtype.val xs
  have zt : f t=0 := congrArg Subtype.val xt
  have sum (y : D n) : (∑ i : I,f i y)=0 := by
    have h := LinearMap.congr_fun zero y
    simpa only [LinearMap.zero_apply,LinearMap.sum_apply] using h
  have kill (i : I) : multiples n i.val.val≤ker (f i) := by
    intro y hy
    exact ((range c.enc⊔multiples n i.val.val : Submodule F (D n)).mem_dualAnnihilator _).mp (x i).property y
      ((le_sup_right : multiples n i.val.val≤range c.enc⊔multiples n i.val.val) hy)
  have apart : Pairwise fun i j : I => Apart i.val.val j.val.val := by
    intro i j neq
    have diff : i.val.val≠j.val.val := fun eq => neq (Subtype.ext (Subtype.ext eq))
    exact separate c hyp dim limit i.val.property j.val.property diff
  funext i
  apply Subtype.ext
  exact FullInterpolation.two_zero (fun i : I => i.val.val) apart f (fun i => i.val.property.1.1) (fun i => i.val.property.1.2.1) kill sum s t diff zs zt cap i

theorem count (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61) (r : ℕ)
    (I T : Finset (Block c)) (sub : T⊆I) (many : n+1-k+r≤∑ i∈I,(wt i.val-fee c i.val))
    (pair : ∀ i∈T,∀ j∈T,i≠j → (∑ t∈I,wt t.val)≤n+1+wt i.val+wt j.val) :
    1+(∑ t∈T,(2^(r-(wt t.val-fee c t.val))-1))≤2^r := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  let idx (i : T) : I := ⟨i.val,sub i.property⟩
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  rw [←Finset.sum_coe_sort T (fun t : Block c => 2^(r-(wt t.val-fee c t.val))-1)]
  apply WeightedMirror.count_spaces r idx A H incl (fun t : T => wt t.val.val-fee c t.val.val)
  · intro t; exact local_rank c t.val.val t.val.property.1.2.1
  · change finrank F (range c.enc).dualAnnihilator+r≤∑ i : I,finrank F (localCheck c i.val.val)
    rwa [ambient_dim c dim,check_sum c I]
  · intro s t ne x z hs ht
    have diff : idx s≠idx t := fun eq => ne (Subtype.ext (congrArg (fun v : I => v.val) eq))
    apply FullInterpolation.independent_two c hyp dim limit I x (idx s) (idx t) diff hs ht z
    rw [Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
    exact pair s.val s.property t.val t.property (fun e => ne (Subtype.ext e))

#print axioms count
end
end FullInterpolation

namespace NineteenSlots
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

theorem per_block (hyp : Hyp k n) (upper : k≤44) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+7*mark (wt b.val=15)+9*mark (wt b.val=17)+10*mark (wt b.val=19) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 ∨ wt b.val=13 ∨ wt b.val=15 ∨ wt b.val=17 ∨ wt b.val=19 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h|h|h|h|h|h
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
    · have cap : J.card≤7 := by
        by_contra! high
        have p := BoundaryReaders.residue c id b clear J use 8 (by omega)
        by_cases q : Q.p∣b.val.p
        · exact FifteenQuadraticResidue.exclude h clear q p
        · exact ExceptionalResidues.fifteen h clear q p
      simpa [mark,clear,h] using cap
    · simp [mark,clear,h]; omega
    · simp [mark,clear,h]; omega
  · rcases shape with h|h|h|h|h|h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem account (hyp : Hyp k n) (upper : k≤44) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+7*(classSet c I 15).card+
      9*(classSet c I 17).card+10*(classSet c I 19).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+6*mark (wt b.val=13)+7*mark (wt b.val=15)+9*mark (wt b.val=17)+10*mark (wt b.val=19)) := by
    apply Finset.sum_le_sum
    intro b hb
    exact per_block hyp upper id b (bits b) (fun i hi => (Finset.mem_filter.mp hi).2 ▸ use i)
  let healthy := I.filter fun b => ¬Clear b.val
  have used := slots hyp (by omega) healthy place place_positive (by
    intro b hb
    have h : ¬ Clear b.val := (Finset.mem_filter.mp hb).2
    unfold Clear at h
    push_neg at h
    exact h)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,mark_sum] at bound
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+6*(classSet c I 13).card+7*(classSet c I 15).card+9*(classSet c I 17).card+10*(classSet c I 19).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  refine ⟨I,?_⟩
  omega

#print axioms account
end
end NineteenSlots

namespace Boundary44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {c : Code (PackingReduction.V 44) 44 73}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 44 73) (I : Finset (Block c)) (r : ℕ) (p q : Profile 9)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 30+r≤total p (fun i => i.val+1)) (many : 2^r≤total q (fun i => 2^(r-(i.val+1))-1))
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤74+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤74+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 73+1-44+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := FullInterpolation.count c hyp (by rw [finrank_fin_fun]) (by decide) r J T sub size pair
  have sum := tr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)) (fun i => 2^(r-(i.val+1))-1) (by
    intro i t _ w
    have twice := t.property.1.2.2
    unfold weight at w
    have dim : wt t.val-fee c t.val=i.val+1 := by omega
    rw [dim])
  rw [sum] at bound
  omega


theorem four_seven_five (hyp : Hyp 44 73) (I : Finset (Block c))
    (h : Fits (![4,7,5,0,0,0,0,0,0] : Profile 9) (counts I)) : False := by
  apply mirror hyp I 3 _ ![1,5,0,0,0,0,0,0,0] h <;> decide +kernel

theorem boundary : Hyp 44 73 where
  line := by decide
  minimal d p := by have h := Width72.bound d 44 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<43
    · exact Width72.boundary.earlier k d early p
    · have eq : k=43 := by omega
      subst k
      have floor := (Width72.exact43 d).1 p
      omega

#print axioms four_seven_five
#print axioms boundary
end
end Boundary44

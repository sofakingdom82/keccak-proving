/-
The exact width at 44 channels and the 64-channel lower bound of 110.
sofakingdom82 with Codex, December 2026.
-/
import PackingQuarticPlaces
import PackingCensusCases44

namespace AssignedReaders44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
variable {c : Full 44 73}

structure Assignment (c : Full 44 73) where
  pool : Finset (BoundaryBlocks.Block c)
  readers : BoundaryBlocks.Block c → Finset (Fin 44)
  covers : 44=∑ b∈pool,(readers b).card
  uses : ∀ b,∀ i∈readers b,Uses c i b

theorem exists_assignment (id : c.bits=LinearMap.id) : Nonempty (Assignment c) := by
  classical
  choose pick use using BoundaryReaders.locate c Boundary44.boundary (by decide) id
  let I := Finset.univ.image pick
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter fun i => pick i=b
  exact ⟨⟨I,bits,by simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using
    Finset.card_eq_sum_card_image pick Finset.univ,fun b i hi => (Finset.mem_filter.mp hi).2 ▸ use i⟩⟩

def allowance (p : Profile 9) (w : ℕ) : ℕ := ∑ i, if w=weight i then p i else 0

theorem at_weight (p : Profile 9) (i : Fin 9) : allowance p (weight i)=p i := by
  have injective : Function.Injective (weight : Fin 9→ℕ) := fun i j h => by apply Fin.ext; unfold weight at h; omega
  simp [allowance,injective.eq_iff]

@[simp] theorem at_one (p : Profile 9) : allowance p 1=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have ne : 1≠weight (s:=9) i := by unfold weight; omega
  simp [ne]

theorem sum_allowance (I : Finset (BoundaryBlocks.Block c)) (p : Profile 9) :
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
    (pos : ∀ j,0<wt (site j)) (p : Profile 9)
    (localBound : ∀ b∈a.pool, (a.readers b).card≤allowance p (wt b.val)+mark (∃ j,factor (site j) b.val)) :
    44≤total (counts a.pool) p+Fintype.card ι := by
  classical
  let marked := a.pool.filter fun b => ∃ j,factor (site j) b.val
  have cap := BoundarySlots.slots Boundary44.boundary (by decide) marked site pos
    (fun b hb => (Finset.mem_filter.mp hb).2)
  have estimate := Finset.sum_le_sum localBound
  rw [←a.covers,Finset.sum_add_distrib,sum_allowance,mark_sum] at estimate
  change 44≤total (counts a.pool) p+marked.card at estimate
  omega

theorem weights (b : BoundaryBlocks.Block c) : wt b.val=1 ∨ ∃ i : Fin 9,wt b.val=weight i := by
  have p := b.property.1.1
  have eq := b.property.1.2.2
  have small := (BoundaryBlocks.small c Boundary44.boundary (by rw [finrank_fin_fun]) b.property.1).2
  by_cases one : wt b.val=1
  · exact Or.inl one
  · refine Or.inr ⟨⟨fee c b.val-2,by omega⟩,?_⟩
    unfold weight; dsimp; omega

theorem positive_count (a : Assignment c) {b : BoundaryBlocks.Block c} (hb : b∈a.pool) (i : Fin 9)
    (w : wt b.val=weight i) : 0<counts a.pool i := by
  exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,w⟩⟩

end
end AssignedReaders44

namespace ReaderBudget44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders44
open NonicFactors (Clear)
variable {c : Full 44 73}

def coarse : Profile 9 := ![1,2,3,4,5,6,7,9,10]
def base : Profile 9 := fun i => i.val+1
def critical (a : Assignment c) (b : BoundaryBlocks.Block c) := Clear b.val ∧
    ((wt b.val=17 ∧ 9≤(a.readers b).card) ∨ (wt b.val=19 ∧ 10≤(a.readers b).card))

theorem fee (a : Assignment c) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c) :
    2*(a.readers b).card≤wt b.val+1 := by
  have le := BoundaryReaders.price c id b (a.readers b) (a.uses b)
  have eq := b.property.1.2.2
  omega

theorem max_coarse (a : Assignment c) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c) :
    (a.readers b).card≤allowance coarse (wt b.val)+mark (¬Clear b.val) := by
  classical
  have h := NineteenSlots.per_block Boundary44.boundary (by decide) id b (a.readers b) (a.uses b)
  rcases weights b with one|⟨i,w⟩
  · rw [one,at_one,zero_add]
    simpa [one,mark] using h
  · rw [w,at_weight]
    fin_cases i <;> simp [w,weight,coarse,mark] at h ⊢ <;> omega

theorem odd_sites (z : Divisor) : (¬Clear z) = (∃ i,factor (place i) z) := by
  classical
  apply propext
  constructor
  · intro h
    unfold Clear at h
    push_neg at h
    exact h
  · rintro ⟨i,hi⟩ h
    exact h i hi

theorem coarse_budget (a : Assignment c) (id : c.bits=LinearMap.id) : 33≤total (counts a.pool) coarse := by
  have h := budget a place place_positive coarse (fun b _ => by
    rw [←odd_sites]; exact max_coarse a id b)
  change 44≤total (counts a.pool) coarse+Fintype.card Slot at h
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at h
  omega

theorem max_plain (a : Assignment c) (id : c.bits=LinearMap.id) (b : BoundaryBlocks.Block c) (no : ¬critical a b) :
    (a.readers b).card≤allowance base (wt b.val)+mark (¬Clear b.val) := by
  classical
  have cap := fee a id b
  have coarseCap := max_coarse a id b
  rcases weights b with one|⟨i,w⟩
  · simpa only [one,at_one] using coarseCap
  · rw [w,at_weight] at coarseCap ⊢
    by_cases clear : Clear b.val
    · have cleanCap : (wt b.val=17 → (a.readers b).card<9) ∧ (wt b.val=19 → (a.readers b).card<10) := by
        constructor
        · intro eq; apply Nat.lt_of_not_ge; intro ge; exact no ⟨clear,Or.inl ⟨eq,ge⟩⟩
        · intro eq; apply Nat.lt_of_not_ge; intro ge; exact no ⟨clear,Or.inr ⟨eq,ge⟩⟩
      fin_cases i <;> simp [coarse,base,mark,clear,w,weight] at coarseCap cleanCap ⊢ <;> omega
    · unfold base
      simp [mark,clear]
      unfold weight at w
      omega

theorem critical_exists (a : Assignment c) (id : c.bits=LinearMap.id)
    (price : total (counts a.pool) base≤32) : ∃ b∈a.pool,critical a b := by
  classical
  by_contra! none
  have h := budget a place place_positive base (fun b hb => by
    rw [←odd_sites]; exact max_plain a id b (none b hb))
  change 44≤total (counts a.pool) base+Fintype.card Slot at h
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at h
  omega

end
end ReaderBudget44

namespace Charges44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders44 LowSepticPlaces44
open NonicFactors (Clear)
variable {c : Full 44 73}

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

def low_price : Profile 9 := ![1,3,3,0,0,0,0,0,0]
def high_price : Profile 9 := ![0,2,3,0,0,0,0,9,10]

theorem small_total (a : Assignment c) (id : c.bits=LinearMap.id)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7) :
    44≤total (counts a.pool) low_price+6 := by
  have estimate := budget a small (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (Cb j); simp) low_price (by
    intro b hb
    have fee := ReaderBudget44.fee a id b
    rcases shape b hb with w|w|w|w
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,show 3=weight (0:Fin 9) by decide,at_weight]
      change _≤1+mark _
      apply charge (by omega)
      intro _
      rcases rational_or_cubic b.val w with ⟨r,hr⟩|⟨i,hi⟩
      · exact ⟨Sum.inl r,hr⟩
      · exact ⟨Sum.inr (Sum.inr i),by change factor (Cb i) b.val; rw [hi]; exact factor_self _⟩
    · rw [w,show 5=weight (1:Fin 9) by decide,at_weight]
      change _≤3+mark _; omega
    · rw [w,show 7=weight (2:Fin 9) by decide,at_weight]
      change _≤3+mark _
      apply charge (by omega)
      intro full
      rcases (seven w (seven_marked a id w full)).1 with ⟨i,h⟩|h|⟨i,h⟩
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr (Sum.inl ()),h⟩
      · exact ⟨Sum.inr (Sum.inr i),h⟩)
  simpa only [SmallSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate

theorem big_total (a : Assignment c) (id : c.bits=LinearMap.id) (d : Divisor) (positive : 0<wt d)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=17 ∨ wt b.val=19)
    (five : ∀ b∈a.pool,wt b.val=5 → Hit (big d) b.val)
    (septic : ∀ b∈a.pool,wt b.val=7 → ¬Clear b.val → Hit (big d) b.val) :
    44≤total (counts a.pool) high_price+10 := by
  have estimate := budget a (big d) (by
    rintro (i|u|j)
    · change 0<wt (R i); simp
    · exact positive
    · change 0<wt (H j); simp) high_price (by
    intro b hb
    have fee := ReaderBudget44.fee a id b
    rcases shape b hb with w|w|w|w|w
    · rw [w,at_one]
      apply charge (by omega)
      intro _
      obtain ⟨r,hr⟩ := is_rational b.val w
      exact ⟨Sum.inl r,by change factor (R r) b.val; rw [hr]; exact factor_self _⟩
    · rw [w,show 5=weight (1:Fin 9) by decide,at_weight]
      change _≤2+mark _
      exact charge (by omega) _ (fun _ => five b hb w)
    · rw [w,show 7=weight (2:Fin 9) by decide,at_weight]
      change _≤3+mark _
      exact charge (by omega) _ (fun h => septic b hb w (seven_marked a id w h))
    · rw [w,show 17=weight (7:Fin 9) by decide,at_weight]
      change _≤9+mark _; omega
    · rw [w,show 19=weight (8:Fin 9) by decide,at_weight]
      change _≤10+mark _; omega)
  simpa only [BigSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using estimate

end
end Charges44

namespace ExceptionalCharges44
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles
open AssignedReaders44 LowSepticPlaces44 Charges44
open NonicFactors (Clear)
variable {c : Full 44 73}

private theorem other {z b : BoundaryBlocks.Block c} (ne : b≠z) {d : Divisor} (pos : 0<wt d)
    (right : factor d z.val) : ¬factor d b.val := by
  intro left
  have diff : b.val≠z.val := fun h => ne (Subtype.ext h)
  have sep := separate c Boundary44.boundary (by rw [finrank_fin_fun]) (by decide) b.property z.property diff
  exact (Nat.ne_of_gt pos) (both_zero sep left right)

theorem five_hit {b : Divisor} (w : wt b=5) : Hit (big Q) b := by
  rcases high_cover b w with ⟨i,h⟩|⟨_,h,_⟩|⟨i,h⟩
  · exact ⟨.inl i,h⟩
  · exact ⟨.inr (.inl ()),h⟩
  · exact ⟨.inr (.inr i),by change factor (H i) b; rw [h]; exact factor_self _⟩

theorem ten_free (a : Assignment c) (ten : counts (s:=9) a.pool 1=10)
    (z : BoundaryBlocks.Block c) (away : wt z.val≠5) : ¬factor Q z.val := by
  classical
  intro hit
  let quints := classSet c a.pool 5
  have outside : z∉quints := fun h => away (Finset.mem_filter.mp h).2
  have bound := slots Boundary44.boundary (by decide) (insert z quints) (big Q) (by
    rintro (i|j|i)
    · change 0<wt (R i); simp
    · change 0<wt Q; simp
    · change 0<wt (H i); simp) (by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|h
      · exact ⟨.inr (.inl ()),hit⟩
      · exact five_hit (Finset.mem_filter.mp h).2)
  rw [Finset.card_insert_of_notMem outside] at bound
  change quints.card=10 at ten
  simp only [BigSite,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at bound
  omega

theorem q_factor {z : Divisor} (div : Q.p∣z.p) : factor Q z := by
  have w := wQ
  have d := LargeFactorShapes.quadratic_degree
  unfold wt at w
  exact ⟨div,by omega⟩

private theorem reserve {z : Divisor} (cl : Clear z) (w : wt z=17) (q : Q.p∣z.p)
    (pack : NonicResidual.Residue 9 z.p) :
    ∃ f : Fin 3,∀ j : Fin 3,¬factor (fourth j) z → j=f := by
  classical
  by_cases ex : ∃ j,¬factor (fourth j) z
  · obtain ⟨f,hf⟩ := ex
    exact ⟨f,fun j hj => QuarticPlaces44.seventeen_catalogue cl w q pack j f
      (fun d => hj ⟨d,Nat.zero_le _⟩) (fun d => hf ⟨d,Nat.zero_le _⟩)⟩
  · exact ⟨0,fun j h => (ex ⟨j,h⟩).elim⟩

theorem seventeen (a : Assignment c) (id : c.bits=LinearMap.id) (z : BoundaryBlocks.Block c)
    (cl : Clear z.val) (w : wt z.val=17) (q : Q.p∣z.val.p) (pack : NonicResidual.Residue 9 z.val.p)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=17 ∨ wt b.val=19) :
    44≤total (counts a.pool) high_price+10 := by
  obtain ⟨f,all⟩ := reserve cl w q pack
  apply big_total a id (fourth f) (by simp) shape
  · intro b _ wb
    have ne : b≠z := by rintro rfl; omega
    rcases high_cover b.val wb with ⟨i,h⟩|⟨_,hit,_⟩|⟨i,eq⟩
    · exact ⟨.inl i,h⟩
    · exact (other ne (by simp : 0<wt Q) (q_factor q) hit).elim
    · exact ⟨.inr (.inr i),by change factor (H i) b.val; rw [eq]; exact factor_self _⟩
  · intro b _ wb marked
    have ne : b≠z := by rintro rfl; omega
    rcases (seven wb marked).2 with ⟨i,h⟩|h|⟨i,h⟩|⟨i,h⟩
    · exact ⟨.inl i,h⟩
    · exact (other ne (by simp : 0<wt Q) (q_factor q) h).elim
    · exact ⟨.inr (.inr i),h⟩
    · have eq := all i (fun hit => other ne (by simp : 0<wt (fourth i)) hit h)
      exact ⟨.inr (.inl ()),eq ▸ h⟩

theorem nineteen (a : Assignment c) (id : c.bits=LinearMap.id) (z : BoundaryBlocks.Block c)
    (cl : Clear z.val) (w : wt z.val=19) (free : ¬Q.p∣z.val.p) (pack : NonicResidual.Residue 10 z.val.p)
    (shape : ∀ b∈a.pool, wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=17 ∨ wt b.val=19) :
    44≤total (counts a.pool) high_price+10 := by
  apply big_total a id Q (by simp) shape (fun _ _ wb => five_hit wb)
  intro b _ wb marked
  have ne : b≠z := by rintro rfl; omega
  rcases (seven wb marked).2 with ⟨i,h⟩|h|⟨i,h⟩|⟨i,h⟩
  · exact ⟨.inl i,h⟩
  · exact ⟨.inr (.inl ()),h⟩
  · exact ⟨.inr (.inr i),h⟩
  · have hit : factor (fourth i) z.val := ⟨QuarticPlaces44.nineteen_catalogue cl w free pack i,Nat.zero_le _⟩
    exact (other ne (by simp : 0<wt (fourth i)) hit h).elim

end
end ExceptionalCharges44

namespace Width74
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks
open BoundaryBlocks BoundaryReaders BoundaryCuts CountProfiles AssignedReaders44 Charges44
open NonicFactors (Clear)
variable {c : Full 44 73}

private def Low (p : Profile 9) := ∀ i,0<p i → weight i=3 ∨ weight i=5 ∨ weight i=7
private def High (p : Profile 9) := ∀ i,0<p i → weight i=5 ∨ weight i=7 ∨ weight i=17 ∨ weight i=19
private instance (p : Profile 9) : Decidable (Low p) := by unfold Low; infer_instance
private instance (p : Profile 9) : Decidable (High p) := by unfold High; infer_instance
private def Data (p : Profile 9) :=
    (Low p ∧ total p low_price+6<44) ∨
    (total p ReaderBudget44.base≤32 ∧
      (p 7=0 ∨ p 1=10 ∨ (High p ∧ total p high_price+10<44)) ∧
      (p 8=0 ∨ (p 1=10 ∧ High p ∧ total p high_price+10<44)))
private instance (p : Profile 9) : Decidable (Data p) := by unfold Data; infer_instance

private theorem data : ∀ i, Data (Exhaustive44.endpoint i) := by decide +kernel

private theorem high_shape (a : Assignment c) (h : High (counts a.pool)) :
    ∀ b∈a.pool,wt b.val=1 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=17 ∨ wt b.val=19 := by
  intro b hb
  rcases weights b with w|⟨i,w⟩
  · exact Or.inl w
  · rw [w]; exact Or.inr (h i (positive_count a hb i w))

theorem exclude (a : Assignment c) (id : c.bits=LinearMap.id) : False := by
  obtain ⟨i,row⟩ := Exhaustive44.sampled a.pool (ReaderBudget44.coarse_budget a id)
  have d := data i
  rw [←row] at d
  rcases d with ⟨low,lim⟩|⟨price,h17,h19⟩
  · have cap := small_total a id (by
      intro b hb
      rcases weights b with w|⟨j,w⟩
      · exact Or.inl w
      · rw [w]; exact Or.inr (low j (positive_count a hb j w)))
    omega
  obtain ⟨z,hz,cl,⟨w,many⟩|⟨w,many⟩⟩ := ReaderBudget44.critical_exists a id price
  · have exists17 := positive_count a hz 7 (by exact w)
    have pack := BoundaryReaders.residue c id z cl (a.readers z) (a.uses z) 9 many
    have q : Q.p∣z.val.p := by
      by_contra h
      exact SeventeenResidue.exclude w cl h pack
    rcases h17 with zero|ten|⟨high,lim⟩
    · omega
    · exact ExceptionalCharges44.ten_free a ten z (by omega) (ExceptionalCharges44.q_factor q)
    · have cap := ExceptionalCharges44.seventeen a id z cl w q pack (high_shape a high)
      omega
  · have exists19 := positive_count a hz 8 (by exact w)
    rcases h19 with zero|⟨ten,high,lim⟩
    · omega
    · have pack := BoundaryReaders.residue c id z cl (a.readers z) (a.uses z) 10 many
      have free : ¬Q.p∣z.val.p := fun h => ExceptionalCharges44.ten_free a ten z (by omega) (ExceptionalCharges44.q_factor h)
      have cap := ExceptionalCharges44.nineteen a id z cl w free pack (high_shape a high)
      omega

theorem absent44 : ¬Pack 44 74 := by
  intro p
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=44) (n:=73) p
  obtain ⟨a⟩ := exists_assignment id
  exact exclude a id

theorem exact44 (d : ℕ) : Pack 44 d ↔ 75≤d := by
  constructor
  · intro p
    by_contra! short
    exact absent44 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 44 (by decide) (by decide)
    have p : Pack 44 75 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,44≤k → Pack k d → 7*k≤4*d+11 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width72.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+12 := by omega
    by_cases low : k≤47
    · have endpoint : k=44 ∧ d=74 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent44 p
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
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

theorem width64 {d : ℕ} (p : Pack 64 d) : 110≤d := by
  have h := bound d 64 (by decide) p
  omega

theorem absent109 : ¬Pack 64 109 := fun p => by have h := width64 p; omega

#print axioms width64
#print axioms bound
#print axioms exact44
end
end Width74

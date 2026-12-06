/-
The exact width for 41 binary product channels.
sofakingdom82, with Codex assistance, December 2026.

For polynomial packing over the two-element field, 41 channels require at
least 69 input coefficients. The published construction in PR 140 attains 69.
For k ≥ 41 the propagated inequality is 7k ≤ 4d + 14. In particular, 65
channels require at least 111 coefficients in this model.

There are five surviving profiles of disjoint maximal blocks at width 68.
For three profiles, shortening leaves at least six encoded dimensions in
eight coefficient dimensions. Four or more surviving cubics then require
distinct nonzero checks in a binary dual space of dimension at most two.
For the two other profiles, the local parity checks have at least three
independent linear relations. All eight selected coordinates kill a
nonzero vector on a three-dimensional relation space. No pair can kill
the same vector because the remaining support has total weight at most
67. There are only seven nonzero vectors to choose from.

The certificate below verifies both the five-profile classification and
the subset tests used to discard the other profiles. Its finite decisions
are reduced in the Lean kernel. The field-pair argument for degree thirteen
uses the cancellable-anchor relation originating in PR 93.

https://github.com/MuncleUscles/keccak-proving/pull/23
https://github.com/MuncleUscles/keccak-proving/pull/93
https://github.com/MuncleUscles/keccak-proving/pull/129
https://github.com/MuncleUscles/keccak-proving/pull/140
https://github.com/MuncleUscles/keccak-proving/pull/145
-/
import PackingWidth40
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace SplitAtEquality
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit

variable {R K : Type} [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [Field K] [Algebra F K] [FiniteDimensional F K]

theorem separate {k : ℕ} (J : Submodule F R) (nil : ∀ x∈J,∀ y∈J,x*y=0)
    (outside : ∀ x,x∉J → IsUnit x) {a b : ℕ} (small : a+3<k) (cap : a+b<k)
    (leftCap : ¬PackA (a+1) R) (rightCap : ¬PackA (b+1) K) (size : finrank F (R×K)+1=2*k) :
    ¬PackA k (R×K) := by
  classical
  rintro ⟨E,D,law⟩
  let L := (LinearMap.fst F R K).comp E
  let P := (LinearMap.snd F R K).comp E
  let S := ker P
  let T := Submodule.comap L J
  have left : finrank F S≤a := by
    by_contra! big
    apply leftCap
    apply from_subspace S (L.comp S.subtype) (D.comp (LinearMap.inl F R K)) _ (by omega)
    intro x y
    have ex : P x.val=0 := x.property
    have ey : P y.val=0 := y.property
    have prod : (L x.val*L y.val,(0:K))=E x.val*E y.val := by
      apply Prod.ext
      · rfl
      · change 0=P x.val*P y.val
        rw [ex,ey,zero_mul]
    change D (L x.val*L y.val,0)=_
    rw [prod,law]
  have right : finrank F T≤b := by
    by_contra! big
    apply rightCap
    apply from_subspace T (P.comp T.subtype) (D.comp (LinearMap.inr F R K)) _ (by omega)
    intro x y
    have ex : L x.val∈J := x.property
    have ey : L y.val∈J := y.property
    have prod : ((0:R),P x.val*P y.val)=E x.val*E y.val := by
      apply Prod.ext
      · exact (nil _ ex _ ey).symm
      · rfl
    change D (0,P x.val*P y.val)=_
    rw [prod,law]
  by_cases anchor : ∃ i,P (unit i)≠0 ∧ L (unit i)∉J
  · obtain ⟨i,ri,li⟩ := anchor
    have cancel : Function.Injective (fun z : R×K => E (unit i)*z) := by
      intro x y xy
      apply Prod.ext
      · exact (outside _ li).mul_left_cancel (congrArg Prod.fst xy)
      · exact mul_left_cancel₀ ri (congrArg Prod.snd xy)
    have rel := relation size E D law i cancel
    have proj : Relation (fun j => P (unit j)) i := by
      intro j t diff
      rcases rel j t diff with h|h|h|h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr (Or.inl (congrArg Prod.snd h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Prod.snd h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Prod.snd h)))
    have le := OddAlgebraRelations.bound P i proj
    have dims := P.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at dims
    change finrank F (ker P)≤a at left
    omega
  · have cover : S⊔T=⊤ := by
      apply top_unique
      intro x _
      rw [←sum_unit x]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      by_cases z : P (unit i)=0
      · exact (le_sup_left : S≤S⊔T) (show unit i∈S from z)
      · have hit : L (unit i)∈J := by by_contra out; exact anchor ⟨i,z,out⟩
        exact (le_sup_right : T≤S⊔T) (show unit i∈T from hit)
    have dims := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [cover,finrank_top,finrank_fin_fun] at dims
    omega

end
end SplitAtEquality

namespace ThirteenCapacity
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Module LinearMap Polynomial Packing37 NonicFactors LocalAlgebraSplit

def NoSmall (g : P) := ∀ p : P,p∣g → ¬(p.natDegree=1 ∨ p.natDegree=2 ∨ p.natDegree=3 ∨ p.natDegree=5)

theorem small_factors {g : P} (nz : g≠0) (no : NoOdd g) (free : ¬Q.p∣g) : NoSmall g := by
  intro p pg bad
  have prior := no p pg
  have two : p.natDegree=2 := by omega
  have pn : p≠0 := fun h => nz (by simpa [h] using pg)
  have ip := irr pn (Or.inl two) (fun t f => no t (f.trans pg))
  exact free ((UndecicCapacity.quadratic_eq ip two) ▸ pg)

theorem prime {g : P} (nz : g≠0) (no : NoSmall g)
    (size : g.natDegree=4 ∨ g.natDegree=6 ∨ g.natDegree=7 ∨ g.natDegree=9) : Irreducible g := by
  by_contra red
  obtain ⟨a,b,eq,pa,pb⟩ := split nz (by omega) red
  have z := nz; rw [eq] at z
  have sum := congrArg natDegree eq
  rw [natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at sum
  have na := no a ⟨b,eq⟩; have nb := no b ⟨a,eq.trans (mul_comm ..)⟩
  omega

theorem pair {a b : P} (ia : Irreducible a) (ib : Irreducible b)
    (degrees : (a.natDegree=4 ∧ b.natDegree=9) ∨ (a.natDegree=6 ∧ b.natDegree=7))
    (pack : NonicResidual.Residue 7 (a*b)) : False := by
  letI : Fact (Irreducible a) := ⟨ia⟩
  letI : Fact (Irreducible b) := ⟨ib⟩
  have ma := Packing37.monic₂ ia.ne_zero
  have mb := Packing37.monic₂ ib.ne_zero
  letI : FiniteDimensional F (AdjoinRoot a) := ma.finite_adjoinRoot
  letI : FiniteDimensional F (AdjoinRoot b) := mb.finite_adjoinRoot
  have da : finrank F (AdjoinRoot a)=a.natDegree := finrank_quotient_span_eq_natDegree
  have db : finrank F (AdjoinRoot b)=b.natDegree := finrank_quotient_span_eq_natDegree
  have dim : finrank F (AdjoinRoot a × AdjoinRoot b)+1=2*7 := by
    rw [Module.finrank_prod,da,db]; rcases degrees with h|h <;> omega
  have cop := UndecicCapacity.cop_of_lt ia.ne_zero ib (by rcases degrees with h|h <;> omega)
  let J : Submodule F (AdjoinRoot a) := ⊥
  have nil (x) (hx : x∈J) (y) (_ : y∈J) : x*y=0 := by rw [(Submodule.mem_bot F).mp hx,zero_mul]
  have inv (x) (nx : x∉J) : IsUnit x := isUnit_iff_ne_zero.mpr (fun h => nx ((Submodule.mem_bot F).mpr h))
  have p := FieldLocalCapacity.transport a b ma mb cop pack
  rcases degrees with ⟨four,nine⟩|⟨six,seven⟩
  · apply SplitAtEquality.separate (a:=2) (b:=4) J nil inv (by decide) (by decide) _ _ dim p
    · intro h; have bad := FieldLocalCapacity.elementary h; change 2*3≤finrank F (AdjoinRoot a)+1 at bad; omega
    · intro h; have bad := FieldLocalCapacity.residue_field b mb (by decide) h; omega
  · apply SplitAtEquality.separate (a:=3) (b:=3) J nil inv (by decide) (by decide) _ _ dim p
    · intro h; have bad := FieldLocalCapacity.elementary h; change 2*4≤finrank F (AdjoinRoot a)+1 at bad; omega
    · intro h; have bad := FieldLocalCapacity.residue_field b mb (by decide) h; omega

theorem no_thirteen {z : Divisor} (w : wt z=13) (clear : Clear z) (free : ¬Q.p∣z.p)
    (pack : NonicResidual.Residue 7 z.p) : False := by
  obtain ⟨degree,no⟩ := clean clear
  have tiny := small_factors z.nz no free
  by_cases ir : Irreducible z.p
  · have bad := Width53.field (by decide : 4≤7) ir pack; omega
  obtain ⟨a,b,eq,pa,pb⟩ := split z.nz (by omega) ir
  have nz := z.nz; rw [eq] at nz
  have az := left_ne_zero_of_mul nz; have bz := right_ne_zero_of_mul nz
  have sum := congrArg natDegree eq; rw [natDegree_mul az bz] at sum
  have af : a∣z.p := ⟨b,eq⟩
  have bf : b∣z.p := ⟨a,eq.trans (mul_comm ..)⟩
  have na := tiny a af; have nb := tiny b bf
  have shape : a.natDegree=4 ∨ a.natDegree=6 ∨ a.natDegree=7 ∨ a.natDegree=9 := by omega
  have other : b.natDegree=4 ∨ b.natDegree=6 ∨ b.natDegree=7 ∨ b.natDegree=9 := by omega
  have ia := prime az (fun t f => tiny t (f.trans af)) shape
  have ib := prime bz (fun t f => tiny t (f.trans bf)) other
  rw [eq] at pack
  rcases shape with h|h|h|h
  · exact pair ia ib (Or.inl ⟨h,by omega⟩) pack
  · exact pair ia ib (Or.inr ⟨h,by omega⟩) pack
  · rw [mul_comm] at pack
    exact pair ib ia (Or.inr ⟨by omega,h⟩) pack
  · rw [mul_comm] at pack
    exact pair ib ia (Or.inl ⟨by omega,h⟩) pack

end
end ThirteenCapacity

namespace ThirteenSlots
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
    (ten : (classSet c I 5).card=10) (b : BoundaryBlocks.Block c) (degree : wt b.val=13) : ¬Q.p∣b.val.p := by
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

theorem per_block (hyp : Hyp k n) (upper : k≤41) (id : c.bits=LinearMap.id)
    (b : BoundaryBlocks.Block c) (z : ℕ) (rate : z=6 ∨ z=7)
    (free : z=6 → wt b.val=13 → ¬Q.p∣b.val.p) (J : Finset (Fin k)) (use : ∀ i∈J,Uses c i b) :
    letI := Classical.propDecidable
    J.card≤mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+
      3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+z*mark (wt b.val=13) := by
  classical
  have fee := BoundaryReaders.price c id b J use
  have eq := b.property.1.2.2
  have pos := b.property.1.1
  have small := (BoundaryBlocks.small c hyp (by rw [finrank_fin_fun]) b.property.1).2
  have shape : wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9 ∨ wt b.val=11 ∨ wt b.val=13 := by omega
  by_cases clear : Clear b.val
  · rcases shape with h|h|h|h|h|h|h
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
    · have cap : J.card≤z := by
        rcases rate with rfl|rfl
        · by_contra! high
          exact ThirteenCapacity.no_thirteen h clear (free rfl h) (BoundaryReaders.residue c id b clear J use 7 (by omega))
        · omega
      simpa [mark,clear,h] using cap
  · rcases shape with h|h|h|h|h|h|h <;> simp [mark,clear,h] <;> omega

theorem account (hyp : Hyp k n) (upper : k≤41) (pos : 0<k) (id : c.bits=LinearMap.id) :
    ∃ I : Finset (BoundaryBlocks.Block c),
      k≤11+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+
      (if (classSet c I 5).card=10 then 6 else 7)*(classSet c I 13).card := by
  classical
  choose pick use using BoundaryReaders.locate c hyp pos id
  let I : Finset (BoundaryBlocks.Block c) := Finset.univ.image pick
  let z := if (classSet c I 5).card=10 then 6 else 7
  have rate : z=6 ∨ z=7 := by unfold z; split <;> omega
  have free (b : BoundaryBlocks.Block c) (eq : z=6) (degree : wt b.val=13) : ¬Q.p∣b.val.p := by
    have ten : (classSet c I 5).card=10 := by unfold z at eq; split at eq <;> omega
    exact free_quadratic hyp (by omega) I ten b degree
  let bits (b : BoundaryBlocks.Block c) := Finset.univ.filter (fun i => pick i=b)
  have card : k=∑ b∈I,(bits b).card := by
    simpa only [I,bits,Finset.card_univ,Fintype.card_fin] using Finset.card_eq_sum_card_image pick Finset.univ
  have bound : (∑ b∈I,(bits b).card)≤∑ b∈I,
      (mark (¬Clear b.val)+mark (wt b.val=3)+2*mark (wt b.val=5)+3*mark (wt b.val=7)+4*mark (wt b.val=9)+5*mark (wt b.val=11)+z*mark (wt b.val=13)) := by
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
  change (∑ b∈I,(bits b).card)≤healthy.card+(classSet c I 3).card+2*(classSet c I 5).card+3*(classSet c I 7).card+4*(classSet c I 9).card+5*(classSet c I 11).card+z*(classSet c I 13).card at bound
  simp only [Slot,Fintype.card_sum,Fintype.card_fin] at used
  refine ⟨I,?_⟩
  change k≤11+_+_+_+_+_+z*_
  omega

end
end ThirteenSlots

namespace ParityRelations
noncomputable section
open Module LinearMap
abbrev F := ZMod 2
abbrev V3 := Fin 3→F
variable {ι α H : Type} [Fintype ι] [Fintype α] [AddCommGroup H] [Module F H] [FiniteDimensional F H]
variable {A : ι→Type} [∀ i,AddCommGroup (A i)] [∀ i,Module F (A i)] [∀ i,FiniteDimensional F (A i)]

/-- If three independent relations are forced, at most seven small coordinates
can have pairwise disjoint kernels on the relation space. -/
theorem bound (L : (∀ i,A i)→ₗ[F] H) (idx : α→ι)
    (surplus : finrank F H+3≤∑ i,finrank F (A i))
    (small : ∀ t,finrank F (A (idx t))≤2)
    (disjoint : ∀ s t,s≠t → ∀ x, L x=0 → x (idx s)=0 → x (idx t)=0 → x=0) :
    Fintype.card α≤7 := by
  classical
  let T := ker L
  have rank := L.finrank_range_add_finrank_ker
  have image : finrank F (range L)≤finrank F H := Submodule.finrank_le _
  rw [Module.finrank_pi_fintype] at rank
  have room : 3≤finrank F T := by change 3≤finrank F (ker L); omega
  let emb := Fin.castLEEmb room
  let e := (Module.finBasis F T).equivFun
  let lift := e.symm.toLinearMap.comp (BoundaryReaders.embed emb)
  have inj : Function.Injective lift := by
    intro x y eq
    have z : BoundaryReaders.embed emb x=BoundaryReaders.embed emb y := e.symm.injective eq
    funext i
    simpa only [BoundaryReaders.embed_hit] using congrFun z (emb i)
  let proj (t : α) := (LinearMap.proj (idx t)).comp (T.subtype.comp lift)
  have witness (t) : ∃ x : V3,x≠0 ∧ (lift x).val (idx t)=0 := by
    have h := small t
    by_contra! no
    have bot : ker (proj t)=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      by_contra nz
      exact no x nz hx
    have dimension := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp bot)
    have lower : 3≤finrank F (A (idx t)) := by simpa only [finrank_fin_fun] using dimension
    omega
  choose pick nz zero using witness
  have uniq : Function.Injective pick := by
    intro s t eq
    by_contra ne
    have zs := zero s
    rw [eq] at zs
    have empty := disjoint s t ne (lift (pick t)).val (lift (pick t)).property zs (zero t)
    have v : lift (pick t)=0 := Subtype.ext empty
    exact nz t (inj (v.trans (map_zero lift).symm))
  let all : Option α→V3 := fun t => t.elim 0 pick
  have inject : Function.Injective all := by
    rintro (_|s) (_|t) eq
    · rfl
    · exact (nz t eq.symm).elim
    · exact (nz s eq).elim
    · exact congrArg some (uniq eq)
  have count := Fintype.card_le_of_injective all inject
  simp only [V3,Fintype.card_option,Fintype.card_fun,Fintype.card_fin,ZMod.card] at count
  omega

end
end ParityRelations

namespace DisjointDivisorChecks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open BlockCapacity NineQuintics RelativeCuts DivisorAmbient
variable {ι : Type} {n : ℕ} (b : ι→Divisor) (apartPairs : Pairwise fun i j => Apart (b i) (b j))

include apartPairs in
theorem accumulate (I : Finset ι) :
    ∃ a : Divisor,wt a=∑ i∈I,wt (b i) ∧ (∀ i∈I,factor (b i) a) ∧ (∀ i,i∉I → Apart (b i) a) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨trivialD,by simp [wunit],?_,?_⟩
    · intro i hi; exact (Finset.notMem_empty i hi).elim
    · intro i _; exact ⟨isCoprime_one_right,Or.inr rfl⟩
  | @insert i I fresh ih =>
    obtain ⟨a,w,parts,away⟩ := ih
    refine ⟨mulD (b i) a,by rw [wt_mul,w,Finset.sum_insert fresh],?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hit
      · exact left_mul _ _
      · exact factor_trans (parts _ hit) (NonicRegion.mul_right ..)
    · intro j hj
      have ne : j≠i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      exact apart_product (apartPairs ne) (away j (fun h => hj (Finset.mem_insert_of_mem h)))

theorem multiple_anti {a z : Divisor} (div : factor a z) (low : wt z≤n) :
    multiples n z≤multiples n a := by
  intro x hx
  by_cases nx : (x:P)=0
  · have eq : x=0 := Subtype.ext nx
    rw [eq]; exact Submodule.zero_mem _
  exact (membership _ ((factor_wt div).trans low) x nx).2 (factor_trans div ((membership _ low x nx).1 hx))

theorem complement {a z : Divisor} (apart : Apart a z) (low : wt a+wt z≤n) :
    multiples n a⊔multiples n z=⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq (multiples n a) (multiples n z)
  rw [intersect apart low,DivisorAmbient.rank _ (by rwa [wt_mul]),wt_mul,
    DivisorAmbient.rank a (by omega),DivisorAmbient.rank z (by omega)] at h
  rw [dimD]
  omega

include apartPairs in
/-- A linear relation between checks on disjoint blocks needs more total
weight than the ambient degree bound. -/
theorem independent (I : Finset ι) (low : (∑ i∈I,wt (b i))≤n)
    (f : ι→Module.Dual F (D n)) (kill : ∀ i∈I,multiples n (b i)≤ker (f i))
    (sum : ∀ x, (∑ i∈I,f i x)=0) (i : ι) (hi : i∈I) : f i=0 := by
  classical
  let J := I.erase i
  have weights := Finset.sum_erase_add (s:=I) (fun j => wt (b j)) hi
  obtain ⟨a,w,parts,away⟩ := accumulate b apartPairs J
  have wp : wt a+wt (b i)≤n := by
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
  have full := complement (away i (Finset.notMem_erase i I)) (by omega : wt (b i)+wt a≤n)
  rw [full] at sup
  exact LinearMap.ker_eq_top.mp (top_unique sup)

end
end DisjointDivisorChecks

namespace MirrorChecks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37
open NineQuintics RelativeCuts DivisorAmbient BoundaryBlocks
variable {k m n : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
variable (c : Code U m n)

def localCheck (a : Divisor) := (range c.enc⊔multiples n a).dualAnnihilator

theorem local_rank (a : Divisor) (low : wt a≤n) : finrank F (localCheck c a)=wt a-fee c a := by
  let M := multiples n a
  let E := range c.enc
  have add := Subspace.finrank_add_finrank_dualAnnihilator_eq (E⊔M)
  have total := Submodule.finrank_sup_add_finrank_inf_eq E M
  have both : finrank F (E⊓M : Submodule F (D n))=finrank F (space c a) := by
    change finrank F (range c.enc⊓multiples n a : Submodule F (D n))=_
    rw [inf_comm,image_dim]
  have cut := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank F (space c a)=finrank F U at cut
  have md : finrank F M=n-wt a+1 := DivisorAmbient.rank a low
  have ed : finrank F E=finrank F U := finrank_range_of_inj c.enc_inj
  rw [dimD] at add
  change finrank F (E⊔M : Submodule F (D n)).dualAnnihilator=_
  omega

theorem two_zero {ι : Type} [Fintype ι] (b : ι→Divisor)
    (apart : Pairwise fun i j => Apart (b i) (b j)) (f : ι→Module.Dual F (D n))
    (kill : ∀ i,multiples n (b i)≤ker (f i)) (sum : ∀ y,(∑ i,f i y)=0)
    (i j : ι) (diff : i≠j) (zi : f i=0) (zj : f j=0)
    (cap : (∑ t,wt (b t))≤n+wt (b i)+wt (b j)) (t : ι) : f t=0 := by
  classical
  let J := (Finset.univ.erase i).erase j
  have mem : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨diff.symm,Finset.mem_univ _⟩
  have weights := Finset.sum_erase_add (s:=Finset.univ.erase i) (fun t => wt (b t)) mem
  have full := Finset.sum_erase_add (s:=Finset.univ) (fun t => wt (b t)) (Finset.mem_univ i)
  change (∑ t∈J,wt (b t))+wt (b j)=_ at weights
  have low : (∑ t∈J,wt (b t))≤n := by omega
  by_cases hi : t=i
  · exact hi ▸ zi
  by_cases hj : t=j
  · exact hj ▸ zj
  have part : t∈J := Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩
  apply DisjointDivisorChecks.independent b apart J low f (fun u _ => kill u) _ t part
  intro y
  have one := Finset.sum_erase_add (s:=Finset.univ.erase i) (fun z => f z y) mem
  have two := Finset.sum_erase_add (s:=Finset.univ) (fun z => f z y) (Finset.mem_univ i)
  simp only [zi,zj,LinearMap.zero_apply,add_zero] at one two
  exact one.trans (two.trans (sum y))

section Sum
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V]
variable (S : ι→Submodule F V) (H : Submodule F V) (incl : ∀ i,S i≤H)

/-- The sum of local checks, with its codomain restricted to the common check space. -/
def sumIn : (∀ i,S i)→ₗ[F] H := by
  classical
  let add : (∀ i,S i)→ₗ[F] V := ∑ i,(S i).subtype.comp (LinearMap.proj i)
  apply LinearMap.codRestrict H add
  intro x
  change (∑ i,(S i).subtype.comp (LinearMap.proj i)) x ∈ H
  rw [LinearMap.sum_apply]
  exact H.sum_mem (fun i _ => incl i (x i).property)

theorem sumIn_val (x : ∀ i,S i) : (sumIn S H incl x).val=∑ i,(x i).val := by
  classical
  change (∑ i,(S i).subtype.comp (LinearMap.proj i)) x=_
  rw [LinearMap.sum_apply]
  rfl
end Sum

theorem independent_two (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61)
    (I : Finset (Block c)) (x : ∀ i : I,localCheck c i.val.val)
    (s t : I) (diff : s≠t) (xs : x s=0) (xt : x t=0)
    (zero : (∑ i : I,(x i).val)=0)
    (cap : (∑ i : I,wt i.val.val)≤n+wt s.val.val+wt t.val.val) : x=0 := by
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
  exact two_zero (fun i : I => i.val.val) apart f kill sum s t diff zs zt cap i

section Abstract
variable {ι α V : Type} [Fintype ι] [Fintype α] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem subspace_bound (idx : α→ι) (A : ι→Submodule F V) (H : Submodule F V)
    (incl : ∀ i,A i≤H) (big : finrank F H+3≤∑ i,finrank F (A i))
    (tiny : ∀ t,finrank F (A (idx t))≤2)
    (dis : ∀ s t,s≠t → ∀ x : ∀ i,A i,(∑ i,(x i).val)=0 → x (idx s)=0 → x (idx t)=0 → x=0) :
    Fintype.card α≤7 := by
  classical
  let L := sumIn A H incl
  apply ParityRelations.bound (ι:=ι) (α:=α) (A:=fun i => ↥(A i)) (H:=↥H) L idx big tiny
  intro s t ne x zero hs ht
  apply dis s t ne x _ hs ht
  exact (sumIn_val A H incl x).symm.trans (congrArg Subtype.val zero)
end Abstract

theorem ambient_dim (dim : finrank F U=k) : finrank F (range c.enc).dualAnnihilator=n+1-k := by
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (range c.enc)
  rw [finrank_range_of_inj c.enc_inj,dimD,dim] at eq
  omega

theorem check_sum (I : Finset (Block c)) :
    (∑ i : I,finrank F (localCheck c i.val.val))=∑ i∈I,(wt i.val-fee c i.val) := by
  classical
  calc
    _ = ∑ i : I,(wt i.val.val-fee c i.val.val) := Finset.sum_congr rfl
      (fun i _ => local_rank c i.val.val i.val.property.1.2.1)
    _ = _ := Finset.sum_coe_sort I (fun i : Block c => wt i.val-fee c i.val)

theorem mirror (hyp : Hyp k n) (dim : finrank F U=k) (limit : k≤61)
    (I T : Finset (Block c)) (sub : T⊆I)
    (many : n+1-k+3≤∑ i∈I,(wt i.val-fee c i.val))
    (small : ∀ i∈T,wt i.val-fee c i.val≤2)
    (pairWeight : ∀ i∈T,∀ j∈T,i≠j → (∑ t∈I,wt t.val)≤n+wt i.val+wt j.val) :
    T.card≤7 := by
  classical
  let H := (range c.enc).dualAnnihilator
  let A (i : I) := localCheck c i.val.val
  let idx (i : T) : I := ⟨i.val,sub i.property⟩
  have incl (i : I) : A i≤H := Submodule.dualAnnihilator_anti le_sup_left
  rw [←Fintype.card_coe T]
  apply subspace_bound idx A H incl
  · change finrank F (range c.enc).dualAnnihilator+3≤∑ i : I,finrank F (localCheck c i.val.val)
    rw [ambient_dim c dim,check_sum c I]
    exact many
  · intro t
    exact (local_rank c t.val.val t.val.property.1.2.1).le.trans (small t.val t.property)
  · intro s t ne x z hs ht
    have diff : idx s≠idx t := fun eq => ne (Subtype.ext (congrArg (fun z : I => z.val) eq))
    apply independent_two c hyp dim limit I x (idx s) (idx t) diff hs ht z
    rw [Finset.sum_coe_sort I (fun i : Block c => wt i.val)]
    exact pairWeight s.val s.property t.val t.property (fun eq => ne (Subtype.ext eq))

end
end MirrorChecks

namespace ShortenedCubicFamily
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 ExactBlocks
open NineQuintics RelativeCuts BoundaryBlocks BoundaryCuts DivisorAmbient
variable {k n : ℕ} {c : Code (PackingReduction.V k) k n}

theorem impossible (hyp : Hyp k n) (lim : k≤61) (J T : Finset (BoundaryBlocks.Block c))
    (dis : Disjoint T J) (three : ∀ i∈T,wt i.val=3) (enough : 4≤T.card)
    (degree : (∑ i∈J,wt i.val)+7=n) (price : (∑ i∈J,fee c i.val)+6≤k) : False := by
  classical
  have dim : finrank F (PackingReduction.V k)=k := finrank_fin_fun F
  obtain ⟨p,W,away,div⟩ := BoundaryCuts.product c hyp dim lim J
  have wp : wt p+7=n := by omega
  obtain ⟨L,cost,inc⟩ := AwayCounts.family (U:=PackingReduction.V k) J (fun b => space c b.val)
  change codim L≤∑ j∈J,fee c j.val at cost
  have subset : L≤space c p := by
    intro x hx
    by_cases nz : (c.enc x:P)=0
    · have zero : x=0 := c.enc_inj (by rw [map_zero]; exact Subtype.ext nz)
      rw [zero]; exact Submodule.zero_mem _
    have hit := div (lift (c.enc x:P) n nz) (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
    apply (mem_space c p (by omega) _).2
    have exponent := hit.2
    change p.e≤n-(c.enc x:P).natDegree at exponent
    exact ⟨hit.1,by have d := memD.mp (c.enc x).property; omega⟩
  let E := range c.enc
  let W := multiples n p
  let b (i : T) := i.val.val
  let B (i : T) := multiples n (b i)
  have wc (i : T) : wt (b i)=3 := three i.val i.property
  have apart (i : T) : Apart p (b i) := by
    exact apart_flip (away i.val (Finset.disjoint_left.mp dis i.property))
  have pair (i j : T) (diff : i≠j) : Apart (b i) (b j) :=
    separate c hyp dim lim i.val.property j.val.property (fun eq => diff (Subtype.ext (Subtype.ext eq)))
  have remain : 6≤finrank F (W⊓E : Submodule F (D n)) := by
    have le := Submodule.finrank_mono subset
    have dims := L.finrank_quotient_add_finrank
    change codim L+finrank F L=finrank F (PackingReduction.V k) at dims
    change 6≤finrank F (multiples n p⊓range c.enc : Submodule F (D n))
    rw [image_dim]; omega
  have cuts (i : T) : finrank F (W⊓B i : Submodule F (D n))=5 := by
    have wi := wc i
    change finrank F (multiples n p⊓multiples n (b i) : Submodule F (D n))=_
    rw [intersect (apart i) (by omega),DivisorAmbient.rank _ (by rw [wt_mul]; omega),wt_mul,wi]; omega
  have pairs (i j : T) (diff : i≠j) : finrank F (W⊓(B i⊓B j) : Submodule F (D n))=2 := by
    have wi := wc i; have wj := wc j
    change finrank F (multiples n p⊓(multiples n (b i)⊓multiples n (b j)) : Submodule F (D n))=_
    rw [intersect (pair i j diff) (by omega),intersect (apart_product (apart i) (apart j)) (by rw [wt_mul]; omega),
      DivisorAmbient.rank _ (by rw [wt_mul,wt_mul]; omega),wt_mul,wt_mul,wi,wj]; omega
  have f (i : T) : finrank F E≤finrank F (E⊓B i : Submodule F (D n))+2 := by
    change finrank F (range c.enc)≤finrank F (range c.enc⊓multiples n (b i) : Submodule F (D n))+2
    rw [finrank_range_of_inj c.enc_inj,inf_comm,image_dim]
    have eq := i.val.property.1.2.2
    have wi := wc i
    change 2*fee c (b i)=wt (b i)+1 at eq
    have d := (space c (b i)).finrank_quotient_add_finrank
    change fee c (b i)+finrank F (space c (b i))=finrank F (PackingReduction.V k) at d
    omega
  have size : finrank F W=8 := by
    change finrank F (multiples n p)=8
    rw [DivisorAmbient.rank _ (by omega)]; omega
  have bound := ShortenedDual.obstruction E W B size remain cuts pairs f
  rw [Fintype.card_coe] at bound
  change T.card≤3 at bound
  omega

end
end ShortenedCubicFamily

namespace BlockProfiles
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts
variable {k n m : ℕ} {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {c : Code U m n}

local instance : DecidableEq (Block c) := Classical.decEq _

abbrev Profile := Fin 6→ℕ
def weight (i : Fin 6) := 2*i.val+3
def cost (i : Fin 6) := i.val+2
def total (p : Profile) (f : Fin 6→ℕ) := ∑ i,p i*f i
def counts (I : Finset (Block c)) : Profile := fun i => (classSet c I (weight i)).card
def Fits (p q : Profile) := ∀ i,p i≤q i
instance (p q : Profile) : Decidable (Fits p q) := by unfold Fits; infer_instance

structure Realizes (J : Finset (Block c)) (p : Profile) : Prop where
  numbers : ∀ i,(classSet c J (weight i)).card=p i
  covered : ∀ j∈J,∃ i,0<p i ∧ wt j.val=weight i
  sum : ∀ (z : Block c→ℕ) (f : Fin 6→ℕ),
    (∀ i,∀ j∈J,wt j.val=weight i → z j=f i) → (∑ j∈J,z j)=total p f

theorem realize (I : Finset (Block c)) (p : Profile) (fit : Fits p (counts I)) :
    ∃ J⊆I,Realizes J p := by
  classical
  choose pieces subset number using fun i => Finset.exists_subset_card_eq (fit i)
  have hit {i j} (hj : j∈pieces i) : j∈I ∧ wt j.val=weight i := Finset.mem_filter.mp (subset i hj)
  have unique {i j : Fin 6} (h : weight i=weight j) : i=j := by
    apply Fin.ext; unfold weight at h; omega
  let J := Finset.univ.biUnion pieces
  have part (i) : pieces i⊆J := fun _ hi => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  have source {j} (h : j∈J) : ∃ i,j∈pieces i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i,hi⟩
  have dis : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint pieces := by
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

theorem weight_sum {J : Finset (Block c)} {p : Profile} (h : Realizes J p) :
    (∑ j∈J,wt j.val)=total p weight := h.sum _ _ (fun _ _ _ h => h)

theorem cost_sum {J : Finset (Block c)} {p : Profile} (h : Realizes J p) :
    (∑ j∈J,fee c j.val)=total p cost := by
  apply h.sum
  intro i j _ w
  have f := j.property.1.2.2
  unfold weight at w; unfold cost; omega

theorem deficit_sum {J : Finset (Block c)} {p : Profile} (h : Realizes J p) :
    (∑ j∈J,(wt j.val-fee c j.val))=total p (fun i => i.val+1) := by
  apply h.sum
  intro i j _ w
  have f := j.property.1.2.2
  unfold weight at w; omega

theorem card {J : Finset (Block c)} {p : Profile} (h : Realizes J p) :
    J.card=total p (fun _ => 1) := by
  simpa using h.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)

theorem rest {J I : Finset (Block c)} {p : Profile} (sub : J⊆I) (h : Realizes J p) (i : Fin 6) :
    (classSet c (I\J) (weight i)).card=(counts I i)-p i := by
  classical
  have eq : classSet c (I\J) (weight i)=classSet c I (weight i)\classSet c J (weight i) := by
    ext j; simp [classSet]; tauto
  have incl : classSet c J (weight i)⊆classSet c I (weight i) := Finset.filter_subset_filter _ sub
  rw [eq,Finset.card_sdiff_of_subset incl,h.numbers]
  rfl

end
end BlockProfiles

namespace Census41
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts BlockProfiles

structure Row where
  b : ℕ
  q : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
deriving Inhabited

def Row.values (r : Row) : Profile := ![r.b,r.q,r.s,r.t,r.u,r.v]
def Row.weight (r : Row) := 3*r.b+5*r.q+7*r.s+9*r.t+11*r.u+13*r.v
def Row.price (r : Row) := 2*r.b+3*r.q+4*r.s+5*r.t+6*r.u+7*r.v
def fits (r : Row) (b q s t u v : ℕ) := r.b≤b ∧ r.q≤q ∧ r.s≤s ∧ r.t≤t ∧ r.u≤u ∧ r.v≤v
instance (r b q s t u v) : Decidable (fits r b q s t u v) := by unfold fits; infer_instance

def passes (r : Row) := (r.weight≤67 → 41≤68-r.weight+r.price ∧ 205≤3*(68-r.weight)+8+5*r.price) ∧
    (67<r.weight → 41≤r.price)
instance (r) : Decidable (passes r) := by unfold passes; infer_instance
def obstacles : Array Row := #[
  ⟨0,0,8,0,0,0⟩,⟨0,0,0,4,0,0⟩,⟨0,0,0,0,3,0⟩,⟨0,0,0,0,0,2⟩,
  ⟨0,0,3,1,1,0⟩,⟨0,0,0,2,0,1⟩,⟨0,0,1,0,1,1⟩,⟨0,0,6,1,0,0⟩,
  ⟨0,0,2,0,2,0⟩,⟨0,0,4,0,0,1⟩,⟨0,0,0,1,2,0⟩,⟨0,0,2,3,0,0⟩,
  ⟨0,0,5,0,1,0⟩,⟨0,0,1,2,1,0⟩,⟨0,8,4,0,0,0⟩,⟨0,0,2,1,0,1⟩,
  ⟨0,0,4,2,0,0⟩,⟨0,5,6,0,0,0⟩,⟨0,7,2,2,0,0⟩,⟨0,8,0,3,0,0⟩,
  ⟨0,0,0,0,2,1⟩,⟨0,0,0,1,1,1⟩,⟨0,6,4,1,0,0⟩,⟨0,8,1,1,1,0⟩,
  ⟨0,8,2,0,0,1⟩,⟨0,7,3,0,1,0⟩,⟨0,0,0,3,1,0⟩,⟨0,8,1,1,0,1⟩,
  ⟨0,8,0,2,1,0⟩,⟨0,8,1,0,2,0⟩,⟨1,3,7,0,0,0⟩,⟨1,5,4,0,1,0⟩,
  ⟨1,4,5,1,0,0⟩,⟨1,5,3,2,0,0⟩,⟨1,6,1,3,0,0⟩,⟨1,6,2,1,1,0⟩,
  ⟨1,6,3,0,0,1⟩,⟨0,9,2,1,0,0⟩,⟨0,9,0,0,1,1⟩,⟨1,6,5,0,0,0⟩,
  ⟨1,7,3,1,0,0⟩,⟨0,9,0,1,0,1⟩,⟨1,8,1,2,0,0⟩,⟨1,8,2,0,1,0⟩,
  ⟨3,6,1,1,0,1⟩,⟨0,9,0,0,2,0⟩,⟨3,6,0,2,1,0⟩,⟨3,6,1,0,2,0⟩,
  ⟨1,8,0,0,1,1⟩,⟨1,9,1,0,0,1⟩,⟨2,4,6,0,0,0⟩,⟨2,5,4,1,0,0⟩,
  ⟨2,6,2,2,0,0⟩,⟨2,6,3,0,1,0⟩,⟨2,7,2,0,0,1⟩,⟨3,5,3,0,0,1⟩,
  ⟨0,7,3,0,0,1⟩,⟨1,7,1,1,0,1⟩,⟨0,10,0,2,0,0⟩,⟨0,10,1,0,1,0⟩,
  ⟨1,9,0,1,1,0⟩,⟨2,7,0,3,0,0⟩,⟨2,7,1,1,1,0⟩,⟨2,8,0,1,0,1⟩,
  ⟨3,2,7,0,0,0⟩,⟨3,3,5,1,0,0⟩,⟨3,4,3,2,0,0⟩,⟨3,4,4,0,1,0⟩,
  ⟨3,5,1,3,0,0⟩,⟨3,5,2,1,1,0⟩,⟨3,7,0,0,1,1⟩]
def geometry : Array Row := #[
  ⟨1,10,3,0,0,0⟩,⟨4,7,4,0,0,0⟩,⟨5,5,5,0,0,0⟩,⟨5,6,2,0,0,1⟩,
  ⟨5,6,3,1,0,0⟩]
def row (i : Fin 71) := obstacles[i.val]!
def last (i : Fin 5) := geometry[i.val]!

theorem invalid : ∀ i,¬passes (row i) := by decide +kernel


end Census41

namespace Census41
private def Below (a b : Row) := fits a b.b b.q b.s b.t b.u b.v
private instance (a b : Row) : Decidable (Below a b) := by unfold Below; infer_instance
private def readers (x : Row) := x.b+2*x.q+3*x.s+4*x.t+5*x.u+6*x.v
private def Guard (l h : Row) := 11<l.b+l.q ∨ readers h+(if l.q=10 ∧ h.q=10 then 0 else h.v)<30
private instance (l h : Row) : Decidable (Guard l h) := by unfold Guard; infer_instance
private inductive Axis | b | q | s | t | u | v
private def get (x : Row) : Axis→ℕ
  | .b => x.b
  | .q => x.q
  | .s => x.s
  | .t => x.t
  | .u => x.u
  | .v => x.v
private def put (x : Row) (v : ℕ) : Axis→Row
  | .b => {x with b:=v}
  | .q => {x with q:=v}
  | .s => {x with s:=v}
  | .t => {x with t:=v}
  | .u => {x with u:=v}
  | .v => {x with v:=v}

private theorem below_trans {a b c : Row} (ab : Below a b) (bc : Below b c) : Below a c := by
  unfold Below fits at *
  exact ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.1.trans bc.2.2.1,
    ab.2.2.2.1.trans bc.2.2.2.1,ab.2.2.2.2.1.trans bc.2.2.2.2.1,ab.2.2.2.2.2.trans bc.2.2.2.2.2⟩

private theorem trim_hi (x h : Row) (j : Axis) (c : ℕ) (le : Below x h) (cut : get x j<c) : Below x (put h (c-1) j) := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem trim_lo (l x : Row) (j : Axis) (c : ℕ) (le : Below l x) (cut : c≤get x j) : Below (put l c j) x := by
  cases j <;> simp only [Below,fits,put,get] at * <;> omega

private theorem skipped (x l h : Row) (lo : Below l x) (hi : Below x h) (g : Guard l h)
    (slots : x.b+x.q≤11) (many : 30≤readers x+(if x.q=10 then 0 else x.v)) : False := by
  unfold Guard readers at g
  unfold Below fits at lo hi
  unfold readers at many
  split_ifs at g many <;> omega

private inductive Tree
  | skip
  | g (i : Fin 5)
  | o (i : Fin 71)
  | branch (j : Axis) (cut : ℕ) (low high : Tree)

private def Tree.valid : Tree→Row→Row→Bool
  | .skip,l,h => decide (Guard l h)
  | .g i,l,_ => decide (Below (last i) l)
  | .o i,l,_ => decide (Below (row i) l)
  | .branch j c a b,l,h => a.valid l (put h (c-1) j) && b.valid (put l c j) h

private theorem Tree.sound (tree : Tree) (x : Row) (slots : x.b+x.q≤11)
    (many : 30≤readers x+(if x.q=10 then 0 else x.v)) :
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

private def lower : Row := ⟨0,0,0,0,0,0⟩
private def upper : Row := ⟨5,10,7,3,2,1⟩

private def certificate : Tree :=
  .branch .u 2
    (.branch .s 4
      (.branch .t 2
        (.branch .b 5
          (.branch .q 10
            (.branch .s 1
              (.branch .v 1
                (.branch .q 9 (.skip) (.branch .b 1 (.skip) (.branch .b 3 (.skip) (.skip))))
                (.branch .q 1
                  (.skip)
                  (.branch .q 9
                    (.branch .u 1
                      (.branch .q 8 (.skip) (.branch .b 2 (.skip) (.branch .t 1 (.skip) (.o 63))))
                      (.branch .q 5
                        (.skip)
                        (.branch .t 1
                          (.branch .q 8
                            (.branch .b 4 (.skip) (.branch .q 7 (.skip) (.o 70)))
                            (.branch .b 1 (.skip) (.o 48)))
                          (.o 21))))
                    (.branch .t 1 (.branch .u 1 (.skip) (.o 38)) (.o 41)))))
              (.branch .u 1
                (.branch .q 1
                  (.skip)
                  (.branch .q 2
                    (.skip)
                    (.branch .v 1
                      (.branch .q 6
                        (.skip)
                        (.branch .q 7
                          (.skip)
                          (.branch .t 1
                            (.branch .q 9
                              (.skip)
                              (.branch .b 1 (.skip) (.branch .b 3 (.skip) (.skip))))
                            (.branch .s 2
                              (.skip)
                              (.branch .b 1
                                (.branch .q 9 (.skip) (.o 37))
                                (.branch .q 9
                                  (.branch .s 3
                                    (.branch .b 4 (.skip) (.branch .q 8 (.skip) (.skip)))
                                    (.o 40))
                                  (.o 37)))))))
                      (.branch .s 2
                        (.branch .q 3
                          (.skip)
                          (.branch .q 9
                            (.branch .t 1
                              (.branch .b 4 (.skip) (.branch .q 8 (.skip) (.skip)))
                              (.branch .q 6
                                (.skip)
                                (.branch .q 7
                                  (.branch .b 4 (.skip) (.o 44))
                                  (.branch .b 1 (.branch .q 8 (.skip) (.o 27)) (.o 57)))))
                            (.branch .b 1 (.branch .t 1 (.skip) (.o 27)) (.o 49))))
                        (.branch .q 3
                          (.skip)
                          (.branch .q 9
                            (.branch .q 8
                              (.branch .t 1
                                (.branch .s 3
                                  (.branch .b 2 (.skip) (.branch .q 7 (.skip) (.o 54)))
                                  (.branch .q 5
                                    (.skip)
                                    (.branch .q 6
                                      (.branch .b 4 (.skip) (.o 55))
                                      (.branch .b 1 (.branch .q 7 (.skip) (.o 56)) (.o 36)))))
                                (.o 15))
                              (.o 24))
                            (.o 24)))))))
                (.branch .q 1
                  (.skip)
                  (.branch .v 1
                    (.branch .s 3
                      (.branch .q 2
                        (.skip)
                        (.branch .q 3
                          (.skip)
                          (.branch .q 9
                            (.branch .t 1
                              (.branch .q 8
                                (.skip)
                                (.branch .b 1 (.skip) (.branch .s 2 (.skip) (.o 43))))
                              (.branch .q 6
                                (.skip)
                                (.branch .b 1
                                  (.branch .q 8 (.skip) (.o 23))
                                  (.branch .q 7
                                    (.branch .s 2 (.skip) (.o 35))
                                    (.branch .b 2 (.branch .s 2 (.skip) (.o 35)) (.o 62))))))
                            (.branch .b 4
                              (.branch .s 2
                                (.branch .t 1 (.skip) (.o 23))
                                (.branch .b 1 (.branch .t 1 (.skip) (.o 23)) (.o 43)))
                              (.skip)))))
                      (.branch .q 5
                        (.branch .t 1 (.skip) (.o 4))
                        (.branch .q 7
                          (.branch .t 1
                            (.branch .b 2 (.skip) (.branch .q 6 (.skip) (.o 53)))
                            (.o 4))
                          (.o 25))))
                    (.o 6)))))
            (.branch .b 4
              (.branch .u 1
                (.branch .b 3
                  (.branch .s 2
                    (.branch .v 1
                      (.skip)
                      (.branch .t 1 (.branch .b 1 (.skip) (.branch .s 1 (.skip) (.o 49))) (.o 41)))
                    (.branch .t 1
                      (.branch .v 1 (.branch .b 1 (.skip) (.branch .s 3 (.skip) (.g 0))) (.o 24))
                      (.o 37)))
                  (.skip))
                (.branch .b 2
                  (.branch .s 1
                    (.branch .v 1 (.branch .b 1 (.skip) (.branch .t 1 (.skip) (.o 60))) (.o 38))
                    (.o 59))
                  (.skip)))
              (.skip)))
          (.branch .q 10
            (.branch .q 5
              (.branch .v 1
                (.branch .q 4
                  (.skip)
                  (.branch .s 3 (.skip) (.branch .t 1 (.skip) (.branch .u 1 (.skip) (.o 4)))))
                (.branch .u 1
                  (.branch .s 2 (.skip) (.branch .t 1 (.skip) (.o 15)))
                  (.branch .s 1 (.skip) (.o 6))))
              (.branch .q 9
                (.branch .q 8
                  (.branch .s 1
                    (.branch .q 7
                      (.branch .t 1 (.skip) (.branch .u 1 (.skip) (.branch .v 1 (.skip) (.o 21))))
                      (.skip))
                    (.branch .u 1
                      (.branch .q 6
                        (.branch .s 2
                          (.skip)
                          (.branch .v 1
                            (.skip)
                            (.branch .s 3 (.branch .t 1 (.skip) (.o 15)) (.o 55))))
                        (.branch .v 1
                          (.branch .s 3 (.skip) (.branch .t 1 (.skip) (.g 4)))
                          (.branch .s 2 (.branch .t 1 (.skip) (.o 44)) (.g 3))))
                      (.branch .q 7
                        (.branch .v 1
                          (.branch .t 1
                            (.branch .q 6 (.skip) (.branch .s 3 (.skip) (.o 53)))
                            (.branch .s 2 (.skip) (.o 69)))
                          (.o 6))
                        (.skip))))
                  (.skip))
                (.skip)))
            (.skip)))
        (.branch .q 10
          (.branch .u 1
            (.branch .v 1
              (.branch .s 2
                (.branch .q 1
                  (.skip)
                  (.branch .q 9
                    (.branch .b 1
                      (.branch .q 8 (.skip) (.branch .t 3 (.skip) (.o 19)))
                      (.branch .q 2
                        (.skip)
                        (.branch .q 8
                          (.branch .s 1
                            (.branch .q 7
                              (.skip)
                              (.branch .b 2 (.skip) (.branch .t 3 (.skip) (.o 61))))
                            (.branch .t 3
                              (.branch .b 5 (.skip) (.branch .q 7 (.skip) (.skip)))
                              (.branch .b 3
                                (.branch .q 7 (.skip) (.o 34))
                                (.branch .q 5 (.skip) (.o 68)))))
                          (.branch .s 1 (.branch .t 3 (.skip) (.o 19)) (.o 42)))))
                    (.branch .b 3
                      (.branch .t 3 (.branch .b 1 (.skip) (.branch .s 1 (.skip) (.o 42))) (.o 19))
                      (.skip))))
                (.branch .q 1
                  (.skip)
                  (.branch .q 2
                    (.skip)
                    (.branch .q 9
                      (.branch .q 8
                        (.branch .q 7
                          (.branch .t 3
                            (.branch .b 1
                              (.skip)
                              (.branch .s 3
                                (.branch .b 2 (.skip) (.branch .q 6 (.skip) (.o 52)))
                                (.branch .b 3
                                  (.branch .q 6 (.skip) (.o 33))
                                  (.branch .q 4 (.skip) (.o 66)))))
                            (.o 11))
                          (.o 18))
                        (.o 18))
                      (.o 18)))))
              (.o 5))
            (.branch .s 1
              (.branch .t 3
                (.branch .v 1
                  (.branch .q 5
                    (.skip)
                    (.branch .q 7
                      (.branch .b 3 (.skip) (.branch .q 6 (.skip) (.o 46)))
                      (.branch .b 3 (.branch .q 8 (.skip) (.o 28)) (.o 46))))
                  (.o 5))
                (.o 26))
              (.o 13)))
          (.o 58)))
      (.branch .t 2
        (.branch .q 10
          (.branch .q 9
            (.branch .q 8
              (.branch .u 1
                (.branch .v 1
                  (.branch .s 6
                    (.branch .q 7
                      (.branch .b 1
                        (.branch .q 6 (.skip) (.branch .t 1 (.skip) (.o 22)))
                        (.branch .q 6
                          (.branch .s 5
                            (.branch .q 5
                              (.skip)
                              (.branch .b 2 (.skip) (.branch .t 1 (.skip) (.o 51))))
                            (.branch .t 1
                              (.branch .b 5 (.skip) (.branch .q 5 (.skip) (.g 2)))
                              (.branch .b 3
                                (.branch .q 5 (.skip) (.o 32))
                                (.branch .q 3 (.skip) (.o 65)))))
                          (.branch .s 5 (.branch .t 1 (.skip) (.o 22)) (.o 39))))
                      (.branch .b 5
                        (.branch .b 4
                          (.branch .s 5
                            (.branch .t 1 (.skip) (.o 22))
                            (.branch .b 1 (.branch .t 1 (.skip) (.o 22)) (.o 39)))
                          (.g 1))
                        (.skip)))
                    (.branch .q 7
                      (.branch .q 6
                        (.branch .q 5
                          (.branch .t 1
                            (.branch .b 1
                              (.skip)
                              (.branch .s 7
                                (.branch .b 2 (.skip) (.branch .q 4 (.skip) (.o 50)))
                                (.branch .b 3
                                  (.branch .q 4 (.skip) (.o 30))
                                  (.branch .q 2 (.skip) (.o 64)))))
                            (.o 7))
                          (.o 17))
                        (.o 17))
                      (.o 17)))
                  (.o 9))
                (.branch .s 5
                  (.branch .t 1
                    (.branch .v 1
                      (.branch .q 4
                        (.skip)
                        (.branch .q 6
                          (.branch .b 3 (.skip) (.o 67))
                          (.branch .b 1 (.branch .q 7 (.skip) (.o 25)) (.o 31))))
                      (.o 6))
                    (.o 4))
                  (.o 12)))
              (.o 14))
            (.o 14))
          (.o 14))
        (.o 16)))
    (.branch .s 4
      (.branch .s 2
        (.branch .t 1
          (.branch .v 1
            (.branch .q 1
              (.skip)
              (.branch .q 6
                (.skip)
                (.branch .q 7
                  (.branch .b 3 (.skip) (.branch .s 1 (.skip) (.o 47)))
                  (.branch .b 5
                    (.branch .q 9
                      (.branch .s 1
                        (.branch .b 4 (.skip) (.branch .q 8 (.skip) (.skip)))
                        (.branch .q 8
                          (.branch .b 1 (.skip) (.branch .b 3 (.skip) (.o 47)))
                          (.o 29)))
                      (.o 45))
                    (.skip)))))
            (.o 20))
          (.o 10))
        (.o 8))
      (.o 8))

set_option maxRecDepth 4096 in
private theorem checked : certificate.valid lower upper=true := by decide +kernel

theorem covers (u : Fin 3) (v : Fin 2) (b : Fin 6) (q : Fin 11) (s : Fin 8) (t : Fin 4)
    (slots : b.val+q.val≤11)
    (many : 30≤b.val+2*q.val+3*s.val+4*t.val+5*u.val+6*v.val+(if q.val=10 then 0 else v.val)) :
    (∃ i,fits (last i) b q s t u v) ∨ ∃ i,fits (row i) b q s t u v := by
  let x : Row := ⟨b,q,s,t,u,v⟩
  have lo : Below lower x := by simp [Below,fits,lower,x]
  have hi : Below x upper := ⟨Nat.le_of_lt_succ b.isLt,Nat.le_of_lt_succ q.isLt,Nat.le_of_lt_succ s.isLt,Nat.le_of_lt_succ t.isLt,Nat.le_of_lt_succ u.isLt,Nat.le_of_lt_succ v.isLt⟩
  exact certificate.sound x slots many lower upper checked lo hi

end Census41

namespace Census41
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten Module BoundaryBlocks BoundaryCuts BlockProfiles

theorem convert (r : Row) (p : Profile) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)) :
    Fits r.values p := by
  rcases h with ⟨a,b,c,d,e,f⟩
  intro i
  fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact f

theorem amount (r : Row) : total r.values BlockProfiles.weight=r.weight ∧ total r.values cost=r.price := by
  simp [total,Row.values,Row.weight,Row.price,BlockProfiles.weight,BlockProfiles.cost,Fin.sum_univ_succ,Nat.mul_comm,Nat.add_assoc]

theorem force {c : Code (PackingReduction.V 41) 41 67} (hyp : Hyp 41 67) (I : Finset (Block c))
    (cubes : (counts I 0)≤5) (quints : (counts I 1)≤10) (slots : counts I 0+counts I 1≤11)
    (readers : 30≤counts I 0+2*counts I 1+3*counts I 2+4*counts I 3+5*counts I 4+6*counts I 5+
      (if counts I 1=10 then 0 else counts I 5)) : ∃ i,Fits (last i).values (counts I) := by
  let p := counts I
  have checked (r : Row) (h : fits r (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)) : passes r := by
    obtain ⟨J,_,proof⟩ := realize I _ (convert r p h)
    have test := BoundaryCuts.test c hyp (by rw [finrank_fin_fun]) (by decide) J
    dsimp only at test
    rw [weight_sum proof,cost_sum proof,(amount r).1,(amount r).2] at test
    exact test
  have h2 : p 2<8 := by
    by_contra! too
    exact invalid 0 (checked (row 0) ⟨Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have h3 : p 3<4 := by
    by_contra! too
    exact invalid 1 (checked (row 1) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _,Nat.zero_le _⟩)
  have h4 : p 4<3 := by
    by_contra! too
    exact invalid 2 (checked (row 2) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too,Nat.zero_le _⟩)
  have h5 : p 5<2 := by
    by_contra! too
    exact invalid 3 (checked (row 3) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,too⟩)
  let b : Fin 6 := ⟨p 0,Nat.lt_succ_of_le cubes⟩
  let q : Fin 11 := ⟨p 1,Nat.lt_succ_of_le quints⟩
  let s : Fin 8 := ⟨p 2,h2⟩
  let t : Fin 4 := ⟨p 3,h3⟩
  let u : Fin 3 := ⟨p 4,h4⟩
  let v : Fin 2 := ⟨p 5,h5⟩
  rcases covers u v b q s t slots readers with ⟨i,yes⟩|⟨i,no⟩
  · exact ⟨i,convert _ p yes⟩
  · exact (invalid i (checked _ no)).elim

end Census41

namespace Geometry41
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 BoundaryBlocks BoundaryCuts BlockProfiles
variable {c : Code (PackingReduction.V 41) 41 67}

local instance : DecidableEq (Block c) := Classical.decEq _

theorem mirror (hyp : Hyp 41 67) (I : Finset (Block c)) (p q : Profile)
    (fit : Fits p (counts I)) (inner : Fits q p)
    (surplus : 30≤total p (fun i => i.val+1)) (many : 8≤total q (fun _ => 1))
    (tiny : ∀ i,0<q i → i.val+1≤2)
    (cap : ∀ i j,0<q i → 0<q j → (i=j → 2≤q i) → total p weight≤67+weight i+weight j) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  have inc : Fits q (counts J) := by
    intro i
    change q i≤(classSet c J (weight i)).card
    rw [jr.numbers]; exact inner i
  obtain ⟨T,sub,tr⟩ := realize J q inc
  have low (t) (ht : t∈T) : wt t.val-fee c t.val≤2 := by
    obtain ⟨i,pos,w⟩ := tr.covered t ht
    have f := t.property.1.2.2; have h := tiny i pos
    unfold weight at w; omega
  have pair (a) (ha : a∈T) (b) (hb : b∈T) (diff : a≠b) :
      (∑ x∈J,wt x.val)≤67+wt a.val+wt b.val := by
    obtain ⟨i,pi,wi⟩ := tr.covered a ha
    obtain ⟨j,pj,wj⟩ := tr.covered b hb
    have distinctCount (eq : i=j) : 2≤q i := by
      subst j
      rw [←tr.numbers i]
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,wi⟩,b,Finset.mem_filter.mpr ⟨hb,wj⟩,diff⟩
    rw [weight_sum jr,wi,wj]
    exact cap _ _ pi pj distinctCount
  have size : 67+1-41+3≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact surplus
  have bound := MirrorChecks.mirror c hyp (by rw [finrank_fin_fun]) (by decide) J T sub size low pair
  rw [BlockProfiles.card tr] at bound
  omega

theorem direct (hyp : Hyp 41 67) (I : Finset (Block c)) (p cut : Profile)
    (fit : Fits p (counts I)) (inside : Fits cut p)
    (w : total cut weight+7=67) (h : total cut cost+6≤41) (cubes : cut 0+4≤p 0) : False := by
  classical
  obtain ⟨J,sub,jr⟩ := realize I cut (fun i => (inside i).trans (fit i))
  let T := classSet c (I\J) 3
  have dis : Disjoint T J := Finset.disjoint_left.mpr fun _ h j =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 j
  have rem := BlockProfiles.rest sub jr 0
  change T.card=counts I 0-cut 0 at rem
  have avail := fit 0
  have count : 4≤T.card := by omega
  apply ShortenedCubicFamily.impossible hyp (by decide) J T dis (fun _ hi => (Finset.mem_filter.mp hi).2) count
  · rwa [weight_sum jr]
  · rwa [cost_sum jr]

theorem exclude (hyp : Hyp 41 67) (I : Finset (Block c)) (i : Fin 5) (h : Fits (Census41.last i).values (counts I)) : False := by
  fin_cases i
  · apply mirror hyp I _ ![0,8,0,0,0,0] h <;> decide +kernel
  · apply mirror hyp I _ ![1,7,0,0,0,0] h <;> decide +kernel
  · apply direct hyp I _ ![0,5,5,0,0,0] h <;> decide +kernel
  · apply direct hyp I _ ![1,6,2,0,0,1] h <;> decide +kernel
  · apply direct hyp I _ ![0,6,3,1,0,0] h <;> decide +kernel

end
end Geometry41

namespace Width68
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37
open BoundaryBlocks BoundaryCuts BlockProfiles

theorem boundary : Hyp 41 67 where
  line := by decide
  minimal d p := by have h := Width66.bound d 41 (by decide) p; omega
  earlier k d h p := by
    by_cases early : k<40
    · exact Width66.boundary.earlier k d early p
    · have eq : k=40 := by omega
      subst k
      have floor := (Width66.exact40 d).1 p
      omega

theorem absent41 : ¬Pack 41 68 := by
  intro h
  obtain ⟨c,id⟩ := BoundaryReaders.standard (k:=41) (n:=67) h
  obtain ⟨I,many⟩ := ThirteenSlots.account boundary (by decide) (by decide) id
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits boundary (by decide) I
  have number : 30≤counts I 0+2*counts I 1+3*counts I 2+4*counts I 3+5*counts I 4+6*counts I 5+
      (if counts I 1=10 then 0 else counts I 5) := by
    change 41≤11+counts I 0+2*counts I 1+3*counts I 2+4*counts I 3+5*counts I 4+
      (if counts I 1=10 then 6 else 7)*counts I 5 at many
    by_cases eq : counts I 1=10 <;> simp only [eq,ite_true,ite_false] at * <;> omega
  obtain ⟨i,fit⟩ := Census41.force boundary I cubes quints slots number
  exact Geometry41.exclude boundary I i fit

theorem exact41 (d : ℕ) : Pack 41 d ↔ 69≤d := by
  constructor
  · intro p
    by_contra! fail
    exact absent41 (IndependentFrontier.widen p (by omega))
  · intro bound
    obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 41 (by decide) (by decide)
    have p : Pack 41 69 := ⟨e,p,⟨ae,degree,prod⟩,ap⟩
    exact IndependentFrontier.widen p bound

theorem bound (d : ℕ) : ∀ k,41≤k → Pack k d → 7*k≤4*d+14 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k lo p
    have old := Width66.bound d k (by omega) p
    by_contra! fail
    have eq : 7*k=4*d+15 := by omega
    by_cases low : k≤44
    · have endpoint : k=41 ∧ d=68 := by omega
      obtain ⟨rfl,rfl⟩ := endpoint
      exact absent41 p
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
    have shape : r=7 ∧ k≤s+4 := by omega
    have improved := ih (n-r+1) (by omega) s (by omega) child
    omega

end
end Width68

namespace ExactThrough41
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤41) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  by_cases old : k≤40
  · exact ExactThrough40.optimal_width lo old
  · have eq : k=41 := by omega
    subst k
    exact Width68.exact41 d

theorem lower65 {d : ℕ} (p : Pack 65 d) : 111≤d := by
  have b := Width68.bound d 65 (by decide) p
  omega
end ExactThrough41

#print axioms ThirteenCapacity.no_thirteen
#print axioms MirrorChecks.mirror
#print axioms Geometry41.exclude
#print axioms Width68.absent41
#print axioms ExactThrough41.optimal_width
#print axioms Width68.bound
#print axioms ExactThrough41.lower65

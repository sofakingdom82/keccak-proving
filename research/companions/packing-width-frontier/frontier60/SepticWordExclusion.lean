import SepticWordBridge
import SepticWordCertificate
import QuinticRationalFreedom

namespace SepticWordExclusion
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient ExactBlocks
open HomogeneousWords SepticWordCheck SepticWordBridge
attribute [local instance] Classical.propDecidable

private theorem single {d : Divisor} (w : wt d=7) {x : Fin 256} (h : form 8 x=d.p)
    (s : ∀ u v : Slot,factor (place u) d → factor (place v) d → u=v) : simple x=true := by
  apply (simple_iff x).mpr
  let A := (List.finRange 11).filter (PlaceMaskModel.divides 7 x)
  have size : A.toFinset.card=A.length := List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 11))
  change A.length≤1
  rw [←size]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have passes (i : Fin 11) (ok : i∈A.toFinset) := (PlaceMaskModel.divides_iff w x.isLt h i).mp (List.mem_filter.mp (List.mem_toFinset.mp ok)).2
  exact PlaceMaskModel.inj (s _ _ (passes i hi) (passes j hj))

private theorem off_pencil {q s : Divisor} (wq : wt q=5) (ws : wt s=7) (sep : Apart s q)
    {k : Key} (hq : form 6 (key k)=q.p) {z : Fin 256} (hz : form 8 z=s.p) (l : Line) :
    z.val∉pencil k l := by
  intro inside
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp inside
  have d := row_small l u hu
  have product := HomogeneousWords.mul_form 5 2 _ _ (key_small k) d
  change form 8 (mult k u)=form 6 (key k)*form 3 u at product
  rw [eq,hz,hq] at product
  have bound := memD.mp (bits_mem 2 u)
  have divides : factor q s := of_product product.symm (by change (form 3 u).natDegree≤2 at bound; omega)
  exact Nat.ne_of_gt (show 0<wt q by omega) (both_zero sep divides (factor_self _))

theorem exclude {a b : ℕ} (v : SepticWordBridge.V→ₗ[F] D 7) (inj : Function.Injective v)
    (q : Fin a→Divisor) (s : Fin b→Divisor) (three : 3≤a) (pos : 0<b) (excess : 8<b+2*(a-1))
    (wq : ∀ i,wt (q i)=5) (ws : ∀ i,wt (s i)=7)
    (qq : Pairwise fun i j=>Apart (q i) (q j)) (ss : Pairwise fun i j=>Apart (s i) (s j))
    (sq : ∀ i j,Apart (s i) (q j))
    (dq : ∀ i,2≤finrank F (DivisorIncidence.K v (q i)))
    (ds : ∀ i,1≤finrank F (DivisorIncidence.K v (s i)))
    (shape : 4≤a ∨ (5≤b ∧ ∀ j,∀ u t : Slot,factor (place u) (s j) → factor (place t) (s j) → u=t)) : False := by
  classical
  have free := QuinticRationalFreedom.free v inj q s pos excess wq ws qq ss sq dq ds
  choose k rep using fun i=>key_for (q i) (wq i) (free i)
  choose l line using fun i=>line_for v inj (q i) (wq i) (k i) (rep i) (dq i)
  have ki : Function.Injective k := by
    intro i j e
    by_contra ne
    have same := (rep i).symm.trans ((congrArg (fun z=>form 6 (key z)) e).trans (rep j))
    have co := (qq ne).1
    rw [same] at co
    have dz := natDegree_eq_zero_of_isUnit (isCoprime_self.mp co)
    have sep := (qq ne).2
    have wa := wq i; have wb := wq j
    change (q i).p.natDegree+(q i).e=5 at wa
    change (q j).p.natDegree+(q j).e=5 at wb
    rw [same] at wa
    omega
  let i : Fin a := ⟨0,by omega⟩
  let j : Fin a := ⟨1,by omega⟩
  have ne : k i≠k j := fun e=>by have z := congrArg Fin.val (ki e); change 0=1 at z; contradiction
  let W := grid (k i) (k j) (l i) (l j)
  have ok := of_decide_eq_true (checked (k i) (k j) ne (l i) (l j))
  change W.toFinset.card=16 ∧ (keys W).toFinset.card≤3 ∧ ((keys W).toFinset.card<3 ∨ (available (k i) (k j) (l i) (l j)).toFinset.card<5) at ok
  have full : W.toFinset=words v := Finset.eq_of_subset_of_card_le
    (grid_subset v _ _ _ _ (line i) (line j)) ((count v).trans ok.1.ge)
  have inKeys (t : Fin a) : k t∈(keys W).toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,List.any_eq_true.mpr ⟨l t,List.mem_finRange _,List.all_eq_true.mpr ?_⟩⟩
    intro x hx
    apply List.contains_iff_mem.mpr
    exact List.mem_toFinset.mp (full ▸ line t x hx)
  let keyMap (t : Fin a) : ↥(keys W).toFinset := ⟨_,inKeys t⟩
  have cap := Fintype.card_le_of_injective keyMap (fun x y h=>ki (congrArg Subtype.val h))
  rw [Fintype.card_fin,Fintype.card_coe] at cap
  obtain ⟨_,limit,cases⟩ := ok
  rcases shape with many|⟨five,unique⟩
  · omega
  rcases cases with small|short
  · omega
  have get (t : Fin b) : ∃ z : Fin 256,form 8 z=(s t).p ∧ z.val∈words v := by
    obtain ⟨x,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (ds t)
    have live : enc v x.val≠0 := fun e=>nz (Subtype.ext (inj ((Subtype.ext e).trans (map_zero v).symm)))
    obtain ⟨z,hz⟩ := represent (v x.val).property
    have fac := (DivisorAmbient.membership _ (ws t).le _ live).mp x.property
    have same := factor_eq fac ((ws t).trans (wt_lift live (v x.val).property).symm)
    have rep : form 8 z=enc v x.val := hz
    exact ⟨z,rep.trans (congrArg Divisor.p same).symm,(mem_words v).mpr ⟨z.isLt,x.val,rep.symm⟩⟩
  choose z zrep zw using get
  have zi : Function.Injective z := by
    intro x y eq
    by_contra ne
    have poly := (zrep x).symm.trans ((congrArg (fun t : Fin 256=>form 8 t) eq).trans (zrep y))
    have wx := ws x; have wy := ws y
    change (s x).p.natDegree+(s x).e=7 at wx
    change (s y).p.natDegree+(s y).e=7 at wy
    rw [poly] at wx
    have same : s x=s y := Divisor.ext poly (by omega)
    have fact : factor (s x) (s y) := same ▸ factor_self _
    exact Nat.ne_of_gt (show 0<wt (s x) by rw [ws]; decide) (both_zero (ss ne) (factor_self _) fact)
  let A := (available (k i) (k j) (l i) (l j)).toFinset
  have allowed (t : Fin b) : (z t).val∈A := by
    apply List.mem_toFinset.mpr
    apply List.mem_eraseDups.mpr
    apply List.mem_filter.mpr
    have left := off_pencil (wq i) (ws t) (sq t i) (rep i) (zrep t) (l i)
    have right := off_pencil (wq j) (ws t) (sq t j) (rep j) (zrep t) (l j)
    have isSimple := single (ws t) (zrep t) (unique t)
    exact ⟨List.mem_toFinset.mp (full ▸ zw t),by simp [left,right,isSimple]⟩
  let send (t : Fin b) : A := ⟨_,allowed t⟩
  have bound := Fintype.card_le_of_injective send (fun x y e=>zi (Fin.ext (congrArg Subtype.val e)))
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  change A.card<5 at short
  omega

#print axioms exclude
end
end SepticWordExclusion

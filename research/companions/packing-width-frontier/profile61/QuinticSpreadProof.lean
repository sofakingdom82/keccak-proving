import QuinticSpread
import SepticWordCertificate
import SepticWordBridge

namespace QuinticSpreadProof
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient
open SepticWordCheck HomogeneousWords
attribute [local instance] Classical.propDecidable
open SepticWordBridge QuinticSpread ExactBlocks
theorem line_any (v : V→ₗ[F] D 7) (inj : Function.Injective v) (q : Divisor) (w : wt q=5) (k : Code) (rep : form 6 k.val=q.p)
    (d : 2≤finrank F ((multiples 7 q).comap v)) :
    ∃ l : Line,∀ x∈plane k l,x∈words v := by
  classical
  let K := (multiples 7 q).comap v
  let T := {x : K // x≠0}
  have size : Fintype.card K=2^finrank F K := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv
  have two : 2≤Fintype.card T := by
    change 2≤Fintype.card {x : K // x≠0}
    rw [Fintype.card_subtype_compl,size,Fintype.card_unique]
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤finrank F K from d)
    omega
  let ix := (Fin.castLEEmb two).trans (Fintype.equivFin T).symm.toEmbedding
  have multiplier (i : Fin 2) : ∃ u : Fin 8,q.p*form 3 u=enc v (ix i).val.val := by
    obtain ⟨m,hm⟩ := (ix i).val.property
    have low : m.val∈D 2 := memD.mpr ((memD.mp m.property).trans (by omega))
    obtain ⟨u,hu⟩ := represent low
    exact ⟨u,by change form 3 u=m.val at hu; rw [hu]; exact hm⟩
  choose u hu using multiplier
  have ei : Function.Injective (enc v) := (D 7).subtype_injective.comp inj
  have nz (i : Fin 2) : u i≠0 := by
    intro z
    have h := hu i
    rw [z] at h
    change q.p*val (bits 3 0)=enc v (ix i).val.val at h
    rw [val_zero_bits,mul_zero] at h
    exact (ix i).property (Subtype.ext (ei (h.symm.trans (map_zero _).symm)))
  have diff : u 0≠u 1 := by
    intro eq
    have e := (hu 0).symm.trans (eq ▸ hu 1)
    have j : (0 : Fin 2)=1 := ix.injective (Subtype.ext (Subtype.ext (ei e)))
    contradiction
  obtain ⟨l,all⟩ := pts _ _ (nz 0) (nz 1) diff
  refine ⟨l,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have small := row_small l a ha
  apply (mem_words v).mpr
  refine ⟨mul_bound 5 2 _ _ k.isLt small,?_⟩
  rw [show form 8 (carry 6 k.val a)=q.p*form 3 a from (mul_form 5 2 _ _ k.isLt small).trans (by rw [rep])]
  have inR (i : Fin 2) : q.p*form 3 (u i)∈range (enc v) := ⟨_,(hu i).symm⟩
  rcases all a ha with rfl|h|h|h
  · change q.p*val (bits 3 0)∈_
    rw [val_zero_bits,mul_zero]; exact Submodule.zero_mem _
  · rw [h]; exact inR 0
  · rw [h]; exact inR 1
  · rw [h,HomogeneousWords.sum,mul_add]; exact (range (enc v)).add_mem (inR 0) (inR 1)

private def site (t : Fin 4) : Divisor := if h : t.val<3 then R ⟨t.val,h⟩ else Q

private theorem positive (t : Fin 4) : 0<wt (site t) := by
  unfold site; split <;> simp [wQ]

private theorem divides_site {d : Divisor} {x : Code} (w : wt d=5) (rep : form 6 x=d.p)
    (t : Fin 4) (hit : marked x t=true) : factor (site t) d := by
  by_cases h : t.val<3
  · let j : Fin 3 := ⟨t.val,h⟩
    have ok : PlaceMaskModel.divides 5 x ⟨j.val,by omega⟩=true := by simpa [marked,h,j] using hit
    have fac := (PlaceMaskModel.divides_iff w x.isLt rep ⟨j.val,by omega⟩).mp ok
    change factor (if h : t.val<3 then R ⟨t.val,h⟩ else Q) d
    rw [dite_eq_left h]
    change factor (R j) d
    have same (u : Fin 3) : place (PlaceMaskModel.slots ⟨u.val,by omega⟩)=R u := by fin_cases u <;> rfl
    rwa [same] at fac
  · have ok : ExactSite51.hasFactor 5 2 7 x=true := by simpa [marked,h] using hit
    simp only [ExactSite51.hasFactor,List.any_eq_true,List.mem_range,beq_iff_eq] at ok
    obtain ⟨m,small,eq⟩ := ok
    have prod := HomogeneousWords.mul_form 2 3 7 m (by decide) small
    rw [eq,rep,show form 3 7=Q.p from rfl] at prod
    have deg := memD.mp (bits_mem 3 m)
    change (form 4 m).natDegree≤3 at deg
    rw [site,dite_eq_right h]
    exact of_product prod.symm (by rw [w,wQ]; change (form 4 m).natDegree+2≤5; omega)

/-- Five disjoint quintic planes cannot lie in a four-dimensional family of
binary septics. At least two quintics avoid the three rational points. Their
two planes span the family. Every remaining admissible line is forced through
a common rational or quadratic place whenever two further quintics are possible. -/
theorem exclude (checks : ∀ (a b : Key),a≠b → ∀ l r,testGrid a b l r=true)
    (v : V→ₗ[F] D 7) (inj : Function.Injective v) (q : Fin 5→Divisor)
    (w : ∀ i,wt (q i)=5) (dis : Pairwise fun i j=>Apart (q i) (q j))
    (rank : ∀ i,2≤finrank F ((multiples 7 (q i)).comap v)) : False := by
  classical
  let N := (Finset.univ : Finset (Fin 5)).filter fun i=>∃ j,factor (R j) (q i)
  let U := (Finset.univ : Finset (Fin 5)).filter fun i=>¬∃ j,factor (R j) (q i)
  have sel (i : N) : ∃ j,factor (R j) (q i.val) := (Finset.mem_filter.mp i.property).2
  choose j hit using sel
  have ji : Function.Injective j := by
    intro a b eq
    by_contra ne
    have apart := dis (fun h=>ne (Subtype.ext h))
    exact Nat.ne_of_gt (show 0<wt (R (j a)) by simp) (both_zero apart (hit a) (eq ▸ hit b))
  have bound := Fintype.card_le_of_injective j ji
  rw [Fintype.card_coe,Fintype.card_fin] at bound
  have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 5)))
    (p:=fun i=>∃ j,factor (R j) (q i))
  change N.card+U.card=_ at split
  rw [Finset.card_univ,Fintype.card_fin] at split
  have two : 2≤Fintype.card ↥U := by rw [Fintype.card_coe]; omega
  let ix := (Fin.castLEEmb two).trans (Fintype.equivFin ↥U).symm.toEmbedding
  let a := (ix 0).val
  let b := (ix 1).val
  have ne : a≠b := fun h=> absurd (ix.injective (Subtype.ext h)) (by decide)
  have free (j : Fin 2) (t : Fin 3) : ¬factor (R t) (q (ix j).val) :=
    fun h=>(Finset.mem_filter.mp (ix j).property).2 ⟨t,h⟩
  obtain ⟨ka,ha⟩ := key_for (q a) (w a) (free 0)
  obtain ⟨kb,hb⟩ := key_for (q b) (w b) (free 1)
  have diff {i j : Fin 5} (ne : i≠j) : (q i).p≠(q j).p := by
    intro e
    have wi := w i; have wj := w j
    change (q i).p.natDegree+(q i).e=5 at wi
    change (q j).p.natDegree+(q j).e=5 at wj
    rw [e] at wi
    have eq := Divisor.ext e (show (q i).e=(q j).e by omega)
    exact Nat.ne_of_gt (show 0<wt (q i) by rw [w]; decide)
      (both_zero (dis ne) (factor_self _) (eq ▸ factor_self _))
  have ab : ka≠kb := fun h=>diff ne (ha.symm.trans (h ▸ hb))
  obtain ⟨l,hl⟩ := line_for v inj (q a) (w a) ka ha (rank a)
  obtain ⟨r,hr⟩ := line_for v inj (q b) (w b) kb hb (rank b)
  let G := grid ka kb l r
  have size := (of_decide_eq_true (SepticWordCheck.checked ka kb ab l r)).1
  have full : G.toFinset=words v := Finset.eq_of_subset_of_card_le (grid_subset v _ _ _ _ hl hr)
    ((count v).trans size.ge)
  let E := (Finset.univ : Finset (Fin 5)).filter fun i=>i≠a ∧ i≠b
  have cardE : E.card=3 := by
    have all : ∀ a b : Fin 5,a≠b → ((Finset.univ : Finset (Fin 5)).filter fun i=>i≠a ∧ i≠b).card=3 := by decide
    exact all a b ne
  have pick (i : E) : ∃ k : Code,form 6 k=(q i.val).p :=
    represent (show (q i.val).p∈D 5 from memD.mpr (by have w0 := w i.val; change (q i.val).p.natDegree+(q i.val).e=5 at w0; omega))
  choose k rep using pick
  have ki : Function.Injective k := by
    intro i j h
    by_contra n
    exact diff (fun e=>n (Subtype.ext e)) ((rep i).symm.trans (h ▸ rep j))
  let C := candidates ka kb l r
  have inside (i : E) : k i∈C := by
    have ab := (Finset.mem_filter.mp i.property).2
    have dA : (k i).val≠key ka := fun e=>diff ab.1 ((rep i).symm.trans ((congrArg (form 6) e).trans ha))
    have dB : (k i).val≠key kb := fun e=>diff ab.2 ((rep i).symm.trans ((congrArg (form 6) e).trans hb))
    have nz : (k i).val≠0 := by
      intro e
      have h := rep i
      change form 6 (k i).val=_ at h
      rw [e] at h
      exact (q i.val).nz (h.symm.trans (val_zero_bits 6))
    obtain ⟨line,contained⟩ := line_any v inj (q i.val) (w _) (k i) (rep i) (rank _)
    have le := mask_le (xs:=plane (k i) line) (ys:=G) (fun z h=>List.mem_toFinset.mp (full ▸ contained z h))
    rw [←tabulated] at le
    apply List.mem_filter.mpr
    exact ⟨List.mem_finRange _,by
      simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,beq_iff_eq]
      exact ⟨⟨⟨nz,dA⟩,dB⟩,line,List.mem_finRange _,le⟩⟩
  have tests := checks ka kb ab l r
  change decide (C.length≤1) || (List.finRange 4).any (fun t=>C.all fun k=>marked k t)=true at tests
  simp only [Bool.or_eq_true] at tests
  rcases tests with few|all
  · have lim := of_decide_eq_true few
    let inc (i : E) : ↥C.toFinset := ⟨_,List.mem_toFinset.mpr (inside i)⟩
    have h := Fintype.card_le_of_injective inc (fun x y e=>ki (congrArg Subtype.val e))
    rw [Fintype.card_coe,Fintype.card_coe,cardE] at h
    have cap := List.toFinset_card_le C
    omega
  · obtain ⟨t,_,yes⟩ := List.any_eq_true.mp all
    have one : E.card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      have fac (x : E) := divides_site (w x.val) (rep x) t (List.all_eq_true.mp yes _ (inside x))
      exact Nat.ne_of_gt (positive t) (both_zero (dis ne) (fac ⟨i,hi⟩) (fac ⟨j,hj⟩))
    omega

#print axioms exclude
end
end QuinticSpreadProof

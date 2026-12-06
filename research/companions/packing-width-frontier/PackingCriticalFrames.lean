/-
Rotation-stable spaces and the four-column obstruction in odd binary fields.
sofakingdom82 with Codex, December 2026.
-/

import QuadraticResidual
import Mathlib.FieldTheory.Finite.Basic

namespace FourNormColumns
noncomputable section
open LinearMap Module OddAlgebraRelations QuadraticResidual
variable {k : ℕ} {K : Type} [Field K] [Algebra F K]

def alt {S : Type} [CommRing S] (x y : S×S) := x.1*y.2+x.2*y.1

theorem two (A : Type) [CommRing A] [Algebra F A] : (2:A)=0 := by
  calc (2:A) = algebraMap F A (1+1) := by rw [map_add,map_one]; ring
       _ = 0 := by rw [show (1:F)+1=0 by decide,map_zero]

theorem add_norm {A : Type} [CommRing A] [Algebra F A] (x y : A×A) :
    norm (x.1+y.1) (x.2+y.2)=norm x.1 x.2+norm y.1 y.2+alt x y := by
  unfold norm alt
  linear_combination (x.1*y.1+x.2*y.2)*two A

/-- In the norm reduction, four successive scalar multiples cannot all
lie in the residual image. Only two middle coordinates and their neighbors
are needed for the Hankel obstruction. -/
theorem exclude (W : Submodule F (V k×V k)) (E : V k→ₗ[F] K) (D : K→ₗ[F] V k)
    (closed : ∀ w∈W,rotate w∈W)
    (recovers : ∀ w : W,D (norm (E w.val.1) (E w.val.2))=norm w.val.1 w.val.2)
    (s : K) (nonzero : s≠0) (nontrivial : s≠1)
    (v : K×K) (live : v≠0) (w : Fin 4→W)
    (hit : ∀ j,(E (w j).val.1,E (w j).val.2)=(s^j.val*v.1,s^j.val*v.2)) : False := by
  let R (u : W) : K×K := (E u.val.1,E u.val.2)
  let rot (u : W) : W := ⟨rotate u.val,closed _ u.property⟩
  have rotR (u : W) : R (rot u)=rotate (R u) := by apply Prod.ext; rfl; exact E.map_add ..
  have polar (u z : W) : D (alt (R u) (R z))=alt u.val z.val := by
    have h := recovers (u+z)
    change D (norm (E (u.val.1+z.val.1)) (E (u.val.2+z.val.2)))=norm (u.val.1+z.val.1) (u.val.2+z.val.2) at h
    rw [map_add,map_add,add_norm u.val z.val,add_norm (R u) (R z),map_add,map_add,recovers u,recovers z] at h
    exact add_left_cancel h
  have vanish : alt (R (w 1)) (R (w 2))=0 := by
    change alt (E _,E _) (E _,E _)=0
    rw [hit 1,hit 2]
    unfold alt; norm_num; linear_combination (s^3*v.1*v.2)*two K
  have one : alt (R (w 0)) (R (rot (w 2)))=alt (R (w 1)) (R (rot (w 1))) := by
    rw [rotR,rotR]
    change alt (E _,E _) (rotate (E _,E _))=alt (E _,E _) (rotate (E _,E _))
    rw [hit 0,hit 2,hit 1]
    unfold rotate alt; norm_num; ring
  have two' : alt (R (w 1)) (R (rot (w 3)))=alt (R (w 2)) (R (rot (w 2))) := by
    rw [rotR,rotR]
    change alt (E _,E _) (rotate (E _,E _))=alt (E _,E _) (rotate (E _,E _))
    rw [hit 1,hit 3,hit 2]
    unfold rotate alt; norm_num; ring
  have a := (polar (w 1) (w 2)).symm.trans ((congrArg D vanish).trans D.map_zero)
  have b := (polar (w 0) (rot (w 2))).symm.trans ((congrArg D one).trans (polar (w 1) (rot (w 1))))
  have c := (polar (w 1) (rot (w 3))).symm.trans ((congrArg D two').trans (polar (w 2) (rot (w 2))))
  have finite : ∀ l m n p : F×F,alt m n=0 → alt l (rotate n)=alt m (rotate m) →
      alt m (rotate p)=alt n (rotate n) → m=n := by decide
  let coord (j : Fin 4) (i : Fin k) : F×F := ((w j).val.1 i,(w j).val.2 i)
  have equal (i : Fin k) : coord 1 i=coord 2 i :=
    finite (coord 0 i) _ _ (coord 3 i) (congrFun a i) (congrFun b i) (congrFun c i)
  have same : (w 1).val=(w 2).val := Prod.ext (funext fun i => congrArg Prod.fst (equal i)) (funext fun i => congrArg Prod.snd (equal i))
  have gap := (hit 1).symm.trans ((congrArg (fun x : V k×V k => (E x.1,E x.2)) same).trans (hit 2))
  have fix (x : K) (h : s*x=s^2*x) : x=0 := by
    by_contra nx
    have eq := mul_right_cancel₀ nx h
    rw [pow_two] at eq
    exact nontrivial ((mul_left_cancel₀ nonzero ((mul_one s).trans eq)).symm)
  exact live (Prod.ext (fix _ (by simpa using congrArg Prod.fst gap)) (fix _ (by simpa using congrArg Prod.snd gap)))

#print axioms exclude
end
end FourNormColumns

namespace PairedSubspaces
noncomputable section
open LinearMap Module OddAlgebraRelations
variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
variable (J : X→ₗ[F] X) (cycle : ∀ x,J (J x)=J x+x)

def Stable (S : Submodule F X) := ∀ x∈S,J x∈S

theorem twice (x : X) : x+x=0 := by
  calc x+x = (1+1:F) • x := by rw [add_smul,one_smul]
       _ = 0 := by rw [show (1:F)+1=0 by decide,zero_smul]

include cycle

theorem extend {W S : Submodule F X} (stableW : Stable J W) (stableS : Stable J S)
    (inc : S≤W) {v : X} (hv : v∈W) (outside : v∉S) :
    ∃ T : Submodule F X,Stable J T ∧ T≤W ∧ finrank F T=finrank F S+2 := by
  let C : (F×F)→ₗ[F] X := (LinearMap.fst F F F).smulRight v+(LinearMap.snd F F F).smulRight (J v)
  let L := S.subtype.coprod C
  have rotate (x : F×F) : J (C x)=C (x.2,x.1+x.2) := by
    change J (x.1 • v+x.2 • J v)=x.2 • v+(x.1+x.2) • J v
    rw [map_add,map_smul,map_smul,cycle,add_smul,smul_add]
    abel
  have outJ : J v∉S := by
    intro h
    have both := S.add_mem (stableS _ h) h
    rw [cycle,add_right_comm,twice,zero_add] at both
    exact outside both
  have outSum : v+J v∉S := by
    intro h
    have both := stableS _ h
    rw [map_add,cycle,←add_assoc,twice,zero_add] at both
    exact outside both
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨s,⟨a,b⟩⟩ h
    have z : s.val+(a • v+b • J v)=0 := h
    have mem : a • v+b • J v∈S := by
      have eq : a • v+b • J v= -(s.val) := eq_neg_of_add_eq_zero_left ((add_comm ..).trans z)
      rw [eq]; exact S.neg_mem s.property
    have bits (x : F) : x=0 ∨ x=1 := by revert x; decide
    rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl
    · simp at z
      exact (Submodule.mem_bot F).mpr (Prod.ext z rfl)
    · exact (outJ (by simpa using mem)).elim
    · exact (outside (by simpa using mem)).elim
    · exact (outSum (by simpa using mem)).elim
  refine ⟨range L,?_,?_,?_⟩
  · rintro _ ⟨⟨s,x⟩,rfl⟩
    refine ⟨(⟨J s.val,stableS _ s.property⟩,(x.2,x.1+x.2)),?_⟩
    change J s.val+C (x.2,x.1+x.2)=J (s.val+C x)
    rw [map_add,rotate]
  · rintro _ ⟨⟨s,⟨a,b⟩⟩,rfl⟩
    exact W.add_mem (inc s.property) (W.add_mem (W.smul_mem a hv) (W.smul_mem b (stableW v hv)))
  · rw [finrank_range_of_inj inj,finrank_prod,finrank_prod,finrank_self]

theorem select (W : Submodule F X) (stable : Stable J W) (r : ℕ) (room : 2*r≤finrank F W) :
    ∃ S : Submodule F X,Stable J S ∧ S≤W ∧ finrank F S=2*r := by
  induction r with
  | zero => exact ⟨⊥,fun x h => by rw [(Submodule.mem_bot F).mp h,map_zero]; exact Submodule.zero_mem _,bot_le,by simp⟩
  | succ r ih =>
    obtain ⟨S,st,inc,d⟩ := ih (by omega)
    have outside : ∃ v∈W,v∉S := by
      by_contra! all
      have rev : W≤S := all
      have le := Submodule.finrank_mono rev; omega
    obtain ⟨v,hv,off⟩ := outside
    obtain ⟨T,ht,le,eq⟩ := extend J cycle stable st inc hv off
    exact ⟨T,ht,le,by omega⟩

theorem even (W : Submodule F X) (stable : Stable J W) : finrank F W%2=0 := by
  obtain ⟨S,st,inc,d⟩ := select J cycle W stable (finrank F W/2) (by omega)
  by_contra! odd
  have outside : ∃ v∈W,v∉S := by
    by_contra! all
    have le := Submodule.finrank_mono (show W≤S from all); omega
  obtain ⟨v,hv,off⟩ := outside
  obtain ⟨T,_,le,eq⟩ := extend J cycle stable st inc hv off
  have size := Submodule.finrank_mono le
  omega

#print axioms even
end
end PairedSubspaces

namespace PairedFieldForms
noncomputable section
open LinearMap Module OddAlgebraRelations FourNormColumns
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

def mulForm (f : K→ₗ[F] F) : K→ₗ[F] Module.Dual F K where
  toFun u := f.comp (Algebra.lmul F K u)
  map_add' := by intro u v; ext z; change f ((u+v)*z)=f (u*z)+f (v*z); rw [add_mul,map_add]
  map_smul' := by intro c u; ext z; change f ((c • u)*z)=c • f (u*z); rw [smul_mul_assoc,map_smul]

theorem faithful (f : K→ₗ[F] F) (nonzero : ∃ z,f z≠0) : Function.Injective (mulForm f) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u hu
  apply (Submodule.mem_bot F).mpr
  by_contra nz
  obtain ⟨z,ne⟩ := nonzero
  have eq := LinearMap.congr_fun ((mem_ker.mp hu) : mulForm f u=0) (z/u)
  change f (u*(z/u))=0 at eq
  exact ne (by rwa [show u*(z/u)=z by field_simp] at eq)

/-- Every binary read is a unique field-scalar multiple of any fixed
nonzero read. This version needs no choice of a trace representative. -/
theorem all_reads (f : K→ₗ[F] F) (nonzero : ∃ z,f z≠0) (g : K→ₗ[F] F) :
    ∃ s : K,∀ x,g x=f (s*x) := by
  have dims : finrank F K=finrank F (Module.Dual F K) := (Subspace.dual_finrank_eq ..).symm
  obtain ⟨s,eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp (faithful f nonzero) g
  exact ⟨s,fun x => (LinearMap.congr_fun eq x).symm⟩

def pairForm (f : K→ₗ[F] F) : (K×K)→ₗ[F] Module.Dual F (K×K) where
  toFun u := (mulForm f u.2).coprod (mulForm f u.1)
  map_add' := by intro u v; apply LinearMap.ext; intro z; change f ((u.2+v.2)*z.1)+f ((u.1+v.1)*z.2)=(f (u.2*z.1)+f (u.1*z.2))+(f (v.2*z.1)+f (v.1*z.2)); simp only [add_mul,map_add]; abel
  map_smul' := by
    intro c u; apply LinearMap.ext; intro z
    change f ((c • u.2)*z.1)+f ((c • u.1)*z.2)=c • (f (u.2*z.1)+f (u.1*z.2))
    rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,smul_add]

theorem value (f : K→ₗ[F] F) (u z : K×K) : pairForm f u z=f (alt u z) := by
  change f (u.2*z.1)+f (u.1*z.2)=f (u.1*z.2+u.2*z.1)
  rw [map_add,add_comm]

theorem injective (f : K→ₗ[F] F) (nonzero : ∃ z,f z≠0) : Function.Injective (pairForm f) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u hu
  have vanish (v : K×K) : f (alt u v)=0 := (value f u v).symm.trans (LinearMap.congr_fun (mem_ker.mp hu) v)
  apply (Submodule.mem_bot F).mpr
  apply Prod.ext
  · apply (faithful f nonzero).eq_iff.mp
    ext x
    simpa [alt,mulForm] using vanish (0,x)
  · apply (faithful f nonzero).eq_iff.mp
    ext x
    simpa [alt,mulForm] using vanish (x,0)

def orth (f : K→ₗ[F] F) (U : Submodule F (K×K)) := U.dualAnnihilator.comap (pairForm f)

theorem orth_dim (f : K→ₗ[F] F) (nonzero : ∃ z,f z≠0) (U : Submodule F (K×K)) :
    finrank F (orth f U)+finrank F U≤2*finrank F K := by
  let V := orth f U
  let P := ((pairForm f).comp V.subtype).codRestrict U.dualAnnihilator (fun x => x.property)
  have inj : Function.Injective P := fun _ _ h => Subtype.ext (injective f nonzero (congrArg Subtype.val h))
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [finrank_prod] at sum
  change finrank F V+finrank F U≤2*finrank F K
  omega

#print axioms orth_dim
end
end PairedFieldForms

namespace PairedProgression
noncomputable section
open Module Submodule LinearMap OddAlgebraRelations PairedSubspaces
variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

/-- In a subspace stable under a binary order-three operator, one extra pair
of dimensions is enough to force a run of successive scalar multiples. -/
theorem build (J : X→ₗ[F] X) (cycle : ∀ x,J (J x)=J x+x)
    (T : X≃ₗ[F]X) (commute : ∀ x,T (J x)=J (T x)) (n : ℕ) (S : Submodule F X)
    (stable : Stable J S) (dim : finrank F S=2*(n+1))
    (growth : finrank F ↥(S ⊔ S.map T.toLinearMap)=2*(n+2))
    (unstable : ∀ (V : Submodule F X),Stable J V → 0 < finrank F V → finrank F V ≤ 2*(n+1) →
      ¬ V.map T.toLinearMap ≤ V) :
    ∃ x : X,x≠0 ∧ ∀ j,j ≤ n → (T^[j]) x∈S := by
  induction n generalizing S with
  | zero =>
    obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank F S)
    refine ⟨v.val,fun h => hv (Subtype.ext h),?_⟩
    intro j zero
    obtain rfl : j=0 := by omega
    exact v.property
  | succ n ih =>
    let H := S ⊓ S.comap T.toLinearMap
    have st : Stable J H := by
      intro x hx
      refine ⟨stable _ hx.1,?_⟩
      change T (J x)∈S
      rw [commute]; exact stable _ hx.2
    have mapped : H.map T.toLinearMap=S.map T.toLinearMap ⊓ S := by
      change (S ⊓ S.comap T.toLinearMap).map T.toLinearMap=_
      rw [Submodule.map_inf _ T.injective,Submodule.map_comap_eq_of_surjective T.surjective]
    have dimH : finrank F H=2*(n+1) := by
      have d := Submodule.finrank_sup_add_finrank_inf_eq S (S.map T.toLinearMap)
      have image := T.finrank_map_eq S
      have eq := T.finrank_map_eq H
      rw [mapped,inf_comm] at eq
      omega
    let P := H ⊔ H.map T.toLinearMap
    have upper : P≤S := sup_le inf_le_left (mapped ▸ inf_le_right)
    have stableP : Stable J P := by
      intro x hx
      obtain ⟨u,hu,v,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem _ ((le_sup_left : H≤P) (st _ hu))
        ((le_sup_right : H.map T.toLinearMap≤P) (show J (T w)∈H.map T.toLinearMap from ⟨J w,st _ hw,commute w⟩))
    have gap : finrank F H < finrank F P := by
      by_contra! le
      have equal := Submodule.eq_of_le_of_finrank_le (le_sup_left : H≤P) le
      exact unstable H st (by omega) (by omega) ((le_sup_right : H.map T.toLinearMap≤P).trans equal.symm.le)
    have par := PairedSubspaces.even J cycle P stableP
    have le := Submodule.finrank_mono upper
    have count : finrank F P=2*(n+2) := by omega
    obtain ⟨x,nx,run⟩ := ih H st dimH count (fun V sv pos small => unstable V sv pos (by omega))
    refine ⟨x,nx,?_⟩
    intro j hj
    by_cases early : j ≤ n
    · exact (run j early).1
    · obtain rfl : j=n+1 := by omega
      rw [Function.iterate_succ_apply']
      exact (run n le_rfl).2
#print axioms build
end
end PairedProgression

namespace NormReadKernels
noncomputable section
open LinearMap Module OddAlgebraRelations QuadraticResidual FourNormColumns PairedFieldForms
variable {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

structure Frame (k : ℕ) (K : Type) [Field K] [Algebra F K] where
  W : Submodule F (V k×V k)
  E : V k→ₗ[F] K
  D : K→ₗ[F] V k
  closed : ∀ w∈W,rotate w∈W
  inject : Function.Injective ((E.prodMap E).comp W.subtype)
  normLaw : ∀ w : W,D (norm (E w.val.1) (E w.val.2))=norm w.val.1 w.val.2

variable (c : Frame k K)
def R := (c.E.prodMap c.E).comp c.W.subtype
def U := range (R c)
def bit (i : Fin k) := ((LinearMap.proj i : V k→ₗ[F] F).prodMap (LinearMap.proj i)).comp c.W.subtype
def read (i : Fin k) := (LinearMap.proj i).comp c.D
def H (i : Fin k) := (ker (bit c i)).map (R c)
def Active (i : Fin k) := ∃ w : c.W,bit c i w≠0
def J {A : Type} [AddCommGroup A] [Module F A] : (A×A)→ₗ[F] A×A :=
  (LinearMap.snd F A A).prod (LinearMap.fst F A A+LinearMap.snd F A A)
theorem j_apply {A : Type} [AddCommGroup A] [Module F A] (x : A×A) : J x=rotate x := rfl
theorem cycle {A : Type} [AddCommGroup A] [Module F A] (x : A×A) : J (J x)=J x+x := by
  apply Prod.ext <;> simp [J] <;> abel

def rot (x : c.W) : c.W := ⟨rotate x.val,c.closed _ x.property⟩
theorem rotR (w : c.W) : R c (rot c w)=J (R c w) := by apply Prod.ext; rfl; exact c.E.map_add ..
theorem stableU : PairedSubspaces.Stable J (U c) := by
  rintro _ ⟨w,rfl⟩; exact ⟨rot c w,rotR c w⟩

theorem hSub (i : Fin k) : H c i≤U c := by rintro _ ⟨w,_,rfl⟩; exact ⟨w,rfl⟩
theorem stableH (i : Fin k) : PairedSubspaces.Stable J (H c i) := by
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨rot c w,?_,rotR c w⟩
  have zero : bit c i w=0 := hw
  change ((w.val.2 i),(w.val.1 i+w.val.2 i))=0
  have l : w.val.1 i=0 := congrArg Prod.fst zero
  have r : w.val.2 i=0 := congrArg Prod.snd zero
  simp [l,r]

theorem value_norm (i : Fin k) (w : c.W) :
    read c i (norm (R c w).1 (R c w).2)=norm (bit c i w).1 (bit c i w).2 :=
  congrFun (c.normLaw w) i

theorem anis (x : F×F) : norm x.1 x.2=0 ↔ x=0 := by revert x; decide

theorem visible {i : Fin k} (live : Active c i) : ∃ z,read c i z≠0 := by
  obtain ⟨w,nz⟩ := live
  exact ⟨_,fun h => nz ((anis _).mp ((value_norm c i w).symm.trans h))⟩

theorem polar (i : Fin k) (x y : c.W) : read c i (alt (R c x) (R c y))=alt (bit c i x) (bit c i y) := by
  have z := value_norm c i (x+y)
  rw [map_add,map_add] at z
  change read c i (norm ((R c x).1+(R c y).1) ((R c x).2+(R c y).2))=
    norm ((bit c i x).1+(bit c i y).1) ((bit c i x).2+(bit c i y).2) at z
  rw [FourNormColumns.add_norm (R c x) (R c y),FourNormColumns.add_norm (bit c i x) (bit c i y),
    map_add,map_add,value_norm,value_norm] at z
  exact add_left_cancel z

theorem kernel_orth (i : Fin k) : H c i≤orth (read c i) (U c) := by
  rintro _ ⟨x,hx,rfl⟩
  apply ((U c).mem_dualAnnihilator _).mpr
  rintro _ ⟨y,rfl⟩
  rw [PairedFieldForms.value,polar,show bit c i x=0 from hx]
  simp [alt]

theorem dimU : finrank F (U c)=finrank F c.W := finrank_range_of_inj c.inject
theorem dimH (i : Fin k) : finrank F (H c i)=finrank F (ker (bit c i)) := by
  let P := (R c).comp (ker (bit c i)).subtype
  have inj : Function.Injective P := fun _ _ h => Subtype.ext (c.inject h)
  have h := finrank_range_of_inj inj
  change finrank F (range ((R c).comp (ker (bit c i)).subtype))=_ at h
  rwa [LinearMap.range_comp,Submodule.range_subtype] at h

theorem sharp (i : Fin k) (live : Active c i) (size : finrank F c.W=finrank F K+1) :
    H c i=orth (read c i) (U c) ∧ finrank F (H c i)+1=finrank F K := by
  have low := (bit c i).finrank_range_add_finrank_ker
  have rank := Submodule.finrank_le (range (bit c i))
  rw [finrank_prod,finrank_self] at rank
  have inc := kernel_orth c i
  have high := orth_dim (read c i) (visible c live) (U c)
  have le := Submodule.finrank_mono inc
  have h := dimH c i
  rw [dimU,size] at high
  exact ⟨Submodule.eq_of_le_of_finrank_le inc (by omega),by omega⟩
#print axioms sharp
end
end NormReadKernels

namespace NormRatioRigidity
noncomputable section
open Module LinearMap OddAlgebraRelations QuadraticResidual FourNormColumns PairedFieldForms NormReadKernels
variable {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

def scale (s : K) (ns : s≠0) : (K×K)≃ₗ[F]K×K :=
  let e := LinearEquiv.ofBijective (Algebra.lmul F K s)
    ⟨fun _ _ h => mul_left_cancel₀ ns h,fun y => ⟨y/s,by change s*(y/s)=y; field_simp⟩⟩
  e.prodCongr e

theorem scale_apply (s : K) (ns : s≠0) (v : K×K) : scale s ns v=(s*v.1,s*v.2) := rfl

theorem scale_power (s : K) (ns : s≠0) (v : K×K) (j : ℕ) :
    ((scale s ns)^[j]) v=(s^j*v.1,s^j*v.2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,scale_apply,pow_succ]; apply Prod.ext <;> dsimp <;> ring

theorem stable_sum {J : (K×K)→ₗ[F] K×K} {A B : Submodule F (K×K)}
    (a : PairedSubspaces.Stable J A) (b : PairedSubspaces.Stable J B) : PairedSubspaces.Stable J (A⊔B) := by
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ ((le_sup_left : A≤A⊔B) (a _ hv)) ((le_sup_right : B≤A⊔B) (b _ hw))

/-- If the ratio of two active coordinate reads generates the residual field,
a critical frame contains the four multiples excluded by the binary norm. -/
theorem exclude (c : Frame k K) (i j : Fin k) (li : Active c i) (lj : Active c j)
    (s : K) (ns : s≠0) (ne : s≠1) (ratio : ∀ x,read c j x=read c i (s*x))
    (m : ℕ) (many : 2≤m) (d : finrank F K=2*m+3) (size : finrank F c.W=finrank F K+1)
    (noInvariant : ∀ V : Submodule F (K×K),0 < finrank F V → finrank F V < finrank F K →
      ¬V.map (scale s ns).toLinearMap ≤ V) : False := by
  let T := scale s ns
  let A := H c j
  let B := H c i
  have hi := sharp c i li size
  have hj := sharp c j lj size
  have trans : A.map T.toLinearMap=B := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [show B=orth (read c i) (U c) from hi.1]
      rintro _ ⟨x,hx,rfl⟩
      apply ((U c).mem_dualAnnihilator _).mpr
      intro z hz
      rw [PairedFieldForms.value]
      have hx' : x∈orth (read c j) (U c) := hj.1 ▸ hx
      have val := ((U c).mem_dualAnnihilator _).mp hx' z hz
      rw [PairedFieldForms.value,ratio] at val
      change read c i (alt (s*x.1,s*x.2) z)=0
      rwa [show alt (s*x.1,s*x.2) z=s*alt x z by unfold alt; ring]
    · rw [T.finrank_map_eq]
      change finrank F (H c i)≤finrank F (H c j); omega
  let S := A⊔B
  have stS := stable_sum (stableH c j) (stableH c i)
  have ev := PairedSubspaces.even J cycle S stS
  have inc : S≤U c := sup_le (hSub c j) (hSub c i)
  have strict : finrank F A < finrank F S := by
    by_contra! le
    have equal := Submodule.eq_of_le_of_finrank_le (le_sup_left : A≤S) le
    have h : finrank F A+1=finrank F K := hj.2
    apply noInvariant A (by omega) (by omega)
    rw [trans]
    exact (le_sup_right : B≤S).trans equal.symm.le
  have nA : finrank F A=2*(m+1) := by change finrank F (H c j)=_; omega
  have lim := Submodule.finrank_mono inc
  rw [dimU,size] at lim
  have nS : finrank F S=2*(m+2) := by omega
  have commute (x : K×K) : T (J x)=J (T x) := by
    apply Prod.ext; rfl; change s*(x.1+x.2)=s*x.1+s*x.2; ring
  obtain ⟨x,nx,run⟩ := PairedProgression.build J cycle T commute m A (stableH c j) nA
    (by rw [trans]; exact nS) (fun V _ pos small => noInvariant V pos (by omega))
  have inU (u : Fin 4) : (T^[u.val]) x∈U c := by
    by_cases le : u.val≤2
    · exact hSub c j (run _ (by omega))
    · have eq : u.val=3 := by omega
      rw [eq,show 3=2+1 by decide,Function.iterate_succ_apply']
      apply hSub c i
      change _∈B
      rw [←trans]
      exact ⟨_,run 2 many,rfl⟩
  choose w hit using inU
  apply FourNormColumns.exclude c.W c.E c.D c.closed c.normLaw s ns ne x nx w
  intro u
  exact (hit u).trans (scale_power s ns x u.val)
#print axioms exclude
end
end NormRatioRigidity

namespace NormReadSpan
noncomputable section
open Module LinearMap OddAlgebraRelations QuadraticResidual NormReadKernels
variable {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

/-- A family of reads lying in an m-dimensional space of scalar ratios can
separate at most 2m binary dimensions in the paired-input space. -/
theorem bound (c : Frame k K) (f : K→ₗ[F] F) (B : Submodule F K)
    (cover : ∀ i,Active c i → ∃ s∈B,∀ x,read c i x=f (s*x)) :
    finrank F c.W≤2*finrank F B := by
  classical
  let I := {i : Fin k // Active c i}
  choose s mem agreement using (fun i : I => cover i.val i.property)
  let row (i : I) : B := ⟨s i,mem i⟩
  obtain ⟨ι,p,pinj,sp,ind⟩ := exists_linearIndependent' F row
  letI : Fintype ι := Fintype.ofInjective p pinj
  let pull := LinearMap.pi fun j => bit c (p j).val
  have inj : Function.Injective pull := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hx
    let z := norm (R c w).1 (R c w).2
    let eval := (f.comp (Algebra.lmul F K z)).comp B.subtype
    have hit (j : ι) : eval (row (p j))=0 := by
      have zero : bit c (p j).val w=0 := congrFun (mem_ker.mp hx) j
      change f (z*s (p j))=0
      rw [mul_comm,←agreement]
      exact (value_norm c _ w).trans ((anis _).mpr zero)
    have kills : Submodule.span F (Set.range (row ∘ p))≤ker eval := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩; exact hit j
    rw [sp] at kills
    have all (i : Fin k) : bit c i w=0 := by
      by_contra nonz
      let t : I := ⟨i,⟨w,nonz⟩⟩
      have z0 : eval (row t)=0 := kills (Submodule.subset_span (Set.mem_range_self t))
      change f (z*s t)=0 at z0
      rw [mul_comm,←agreement t] at z0
      exact nonz ((anis _).mp ((value_norm c t.val w).symm.trans z0))
    exact (Submodule.mem_bot F).mpr (Subtype.ext (Prod.ext
      (funext fun i => congrArg Prod.fst (all i)) (funext fun i => congrArg Prod.snd (all i))))
  have size := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at size
  simp only [finrank_prod,finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul] at size
  have cap := ind.fintype_card_le_finrank
  omega

#print axioms bound
end
end NormReadSpan

namespace FrobeniusReadRatios
noncomputable section
open LinearMap Module OddAlgebraRelations Polynomial
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

def fixed (K : Type) [Field K] [Algebra F K] (r : ℕ) : Submodule F K where
  carrier := {x | x^(2^r)=x}
  zero_mem' := zero_pow (by positivity)
  add_mem' := by
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
    intro x y hx hy
    exact (add_pow_char_pow x y 2 r).trans (congrArg₂ (·+·) hx hy)
  smul_mem' := by
    intro c x hx
    have bits (c : F) : c=0 ∨ c=1 := by revert c; decide
    rcases bits c with rfl|rfl
    · simp [Set.mem_setOf_eq]
    · simpa using hx

theorem dim_fixed (r : ℕ) (pos : 0 < r) : finrank F (fixed K r)≤r := by
  classical
  let B := fixed K r
  letI : Fintype B := Fintype.ofEquiv _ (Module.finBasis F B).equivFun.toEquiv.symm
  let points := Finset.univ.image (fun z : B => z.val)
  let p : K[X] := X^(2^r)-X
  have many : 1 < 2^r := Nat.one_lt_two_pow (by omega)
  have deg : p.natDegree=2^r := natDegree_sub_eq_left_of_natDegree_lt (by simp [many]) |>.trans (by simp)
  have nz : p≠0 := fun h => by rw [h,natDegree_zero] at deg; omega
  have roots : points.val ⊆ p.roots := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (show z∈points from hz)
    apply (mem_roots nz).mpr
    change eval u.val (X^(2^r)-X)=0
    simp only [eval_sub,eval_pow,eval_X,show u.val^(2^r)=u.val from u.property,sub_self]
  have cap := Polynomial.card_le_degree_of_subset_roots roots
  have card : points.card=2^(finrank F B) := by
    rw [show points.card=(Finset.univ : Finset B).card from Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using Fintype.card_congr (Module.finBasis F B).equivFun.toEquiv
  rw [card,deg] at cap
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

theorem union_bound (p q : ℕ) (pos : 0 < p) (pos' : 0 < q) :
    finrank F ↥(fixed K p ⊔ fixed K q)+1≤p+q := by
  have common : (1 : K)∈(fixed K p ⊓ fixed K q) := ⟨one_pow _,one_pow _⟩
  have low : 0 < finrank F ↥(fixed K p ⊓ fixed K q) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨1,common⟩,fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (fixed K p) (fixed K q)
  have a := dim_fixed (K:=K) p pos; have b := dim_fixed (K:=K) q pos'
  omega

theorem scalar_fixed {s : K} (ns : s≠0) (S : Submodule F K) (invariant : ∀ x∈S,s*x∈S)
    (r : ℕ) (div : (2^(Nat.gcd (finrank F K) (finrank F S))-1)∣(2^r-1)) :
    s∈fixed K r := by
  have left := SmallFieldProducts.stabilizes S ns invariant
  have right := SmallFieldProducts.stabilizes (⊤ : Submodule F K) ns (fun _ _ => Submodule.mem_top)
  rw [finrank_top] at right
  have g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one right) (orderOf_dvd_of_pow_eq_one left)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at g
  have pow : s^(2^r-1)=1 := orderOf_dvd_iff_pow_eq_one.mp (g.trans div)
  change s^(2^r)=s
  calc s^(2^r)=s^(2^r-1+1) := by congr 1; have : 0 < 2^r := pow_pos (by decide) _; omega
       _ = s := by rw [pow_succ,pow,one_mul]

#print axioms scalar_fixed
end
end FrobeniusReadRatios

namespace PrimeNormDescent
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit QuadraticResidual NormReadKernels
variable {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem some_bit (c : Frame k K) (w : c.W) (nz : w≠0) : ∃ i,bit c i w≠0 := by
  by_contra! none
  apply nz
  apply Subtype.ext
  exact Prod.ext (funext fun i => congrArg Prod.fst (none i)) (funext fun i => congrArg Prod.snd (none i))

private theorem kernel_word {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (f : X→ₗ[F] F×F) (room : 2 < finrank F X) : ∃ v : X,v≠0 ∧ f v=0 := by
  have rank := f.finrank_range_add_finrank_ker
  have cap : finrank F (range f)≤2 := calc
    _ ≤ finrank F (F×F) := Submodule.finrank_le _
    _ = 2 := by rw [finrank_prod,finrank_self]
  have positive : 0 < finrank F (ker f) := by omega
  obtain ⟨v,nv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp positive
  exact ⟨v.val,fun h => nv (Subtype.ext h),v.property⟩

theorem two_reads (c : Frame k K) (room : 2 < finrank F c.W) :
    ∃ i j,Active c i ∧ Active c j ∧ read c i≠read c j := by
  obtain ⟨w,nw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank F c.W)
  obtain ⟨i,ni⟩ := some_bit c w nw
  obtain ⟨v,nv,off⟩ := kernel_word (bit c i) room
  obtain ⟨j,nj⟩ := some_bit c v nv
  refine ⟨i,j,⟨w,ni⟩,⟨v,nj⟩,?_⟩
  intro eq
  have fi := value_norm c i v
  have fj := value_norm c j v
  have zero := (anis (bit c i v)).mpr off
  have same := LinearMap.congr_fun eq (norm (R c v).1 (R c v).2)
  exact nj ((anis (bit c j v)).mp (fj.symm.trans (same.symm.trans (fi.trans zero))))

theorem no_invariant {s : K} (ns : s≠0)
    (generates : ∀ S : Submodule F K,0 < finrank F S → finrank F S < finrank F K → ¬∀ z∈S,s*z∈S)
    (V : Submodule F (K×K)) (pos : 0 < finrank F V) (proper : finrank F V < finrank F K) :
    ¬V.map (NormRatioRigidity.scale s ns).toLinearMap ≤ V := by
  classical
  intro stable
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  have nz : v.val≠0 := fun h => hv (Subtype.ext h)
  let f : (K×K)→ₗ[F] K := if v.val.1=0 then LinearMap.snd F K K else LinearMap.fst F K K
  have seen : f v.val≠0 := by
    by_cases h : v.val.1=0
    · have n : v.val.2≠0 := fun y => nz (Prod.ext h y)
      simpa [f,h] using n
    · simpa [f,h] using h
  let P := f.comp V.subtype
  have above : 0 < finrank F (range P) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨P v,⟨v,rfl⟩⟩,fun h => seen (congrArg Subtype.val h)⟩
  have low := P.finrank_range_le
  apply generates (range P) above (by omega)
  rintro z ⟨x,rfl⟩
  let y := NormRatioRigidity.scale s ns x.val
  have inside : y∈V := stable ⟨x.val,x.property,rfl⟩
  refine ⟨⟨y,inside⟩,?_⟩
  by_cases h : v.val.1=0 <;> simp [P,f,h,y,NormRatioRigidity.scale_apply]

theorem frame {m : ℕ} (c : Frame k K) (dm : finrank F K=2*m+3) (many : 2≤m)
    (prime : (finrank F K).Prime) (size : finrank F c.W=finrank F K+1) : False := by
  obtain ⟨i,j,li,lj,ne⟩ := two_reads c (by omega)
  obtain ⟨s,eq⟩ := PairedFieldForms.all_reads (read c i) (visible c li) (read c j)
  have ns : s≠0 := by
    intro h
    obtain ⟨z,nz⟩ := visible c lj
    exact nz (by rw [eq,h,zero_mul,map_zero])
  have nt : s≠1 := by
    intro h; apply ne; ext x; rw [eq,h,one_mul]
  apply NormRatioRigidity.exclude c i j li lj s ns nt eq m many dm size
  exact no_invariant ns (fun S positive proper closed => nt (PrimeProductDimension.scalar prime positive proper ns closed))

/-- A violation of the half-dimension bound supplies a rotation-stable
critical frame of exactly one dimension more than the field. -/
theorem by_frame {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    (t : A) (root : t*t+t+1=0) (odd : finrank F K%2=1)
    (forbidden : ∀ c : Frame k K,finrank F c.W=finrank F K+1 → False)
    (pack : PackA k (A×K)) : 2*k≤finrank F A+finrank F K := by
  by_contra! bad
  obtain ⟨e,d,law⟩ := pack
  let P := (LinearMap.fst F A K).comp e
  let E := (LinearMap.snd F A K).comp e
  let L := d.comp (LinearMap.inl F A K)
  let D := d.comp (LinearMap.inr F A K)
  have joint (x y : V k) : L (P x*P y)+D (E x*E y)=x*y := by
    change d (P x*P y,0)+d (0,E x*E y)=_
    rw [←map_add]
    apply Eq.trans _ (law x y)
    apply congrArg d
    exact Prod.ext (add_zero _) (zero_add _)
  obtain ⟨W,room,closed,inj,works⟩ := QuadraticResidual.reduce t root P E L D joint
  let r := (finrank F K+1)/2
  have target : 2*r=finrank F K+1 := by dsimp [r]; omega
  have stable : PairedSubspaces.Stable (J (A:=V k)) W := fun w hw => closed w hw
  obtain ⟨S,st,inc,dimension⟩ := PairedSubspaces.select (J (A:=V k)) (cycle (A:=V k)) W stable r (by omega)
  have restricted : Function.Injective ((E.prodMap E).comp S.subtype) := by
    intro x y eq
    let a : W := ⟨x.val,inc x.property⟩
    let b : W := ⟨y.val,inc y.property⟩
    exact Subtype.ext (congrArg (fun v : W => v.val) (inj (show ((E.prodMap E).comp W.subtype) a=((E.prodMap E).comp W.subtype) b from eq)))
  let c : Frame k K := ⟨S,E,D,st,restricted,fun w => works ⟨w.val,inc w.property⟩⟩
  exact forbidden c (dimension.trans target)

/-- Any binary algebra with a quadratic scalar can accompany a single odd
prime-degree field of degree at least seven without increasing the critical
product capacity above half the total binary dimension. -/
theorem bound {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]
    (t : A) (root : t*t+t+1=0) (prime : (finrank F K).Prime) (big : 7≤finrank F K)
    (pack : PackA k (A×K)) : 2*k≤finrank F A+finrank F K := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  exact by_frame t root odd (fun c sz => frame c (m:=(finrank F K-3)/2) (by omega) (by omega) prime sz) pack

#print axioms bound
end
end PrimeNormDescent

namespace CompositeNormDescent
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit QuadraticResidual NormReadKernels FrobeniusReadRatios
variable {k : ℕ} {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem frame {m p q : ℕ} (c : Frame k K) (dim : finrank F K=2*m+3)
    (many : 2≤m) (size : finrank F c.W=finrank F K+1)
    (hp : 0 < p) (hq : 0 < q) (thin : p+q≤m+2)
    (proper : ∀ t : Fin (2*m+3),0 < t.val →
      (2^(Nat.gcd (2*m+3) t.val)-1)∣(2^p-1) ∨ (2^(Nat.gcd (2*m+3) t.val)-1)∣(2^q-1)) : False := by
  classical
  obtain ⟨i,_,li,_,_⟩ := PrimeNormDescent.two_reads c (by omega)
  let B := fixed K p ⊔ fixed K q
  have cap := union_bound (K:=K) p q hp hq
  change finrank F B+1≤p+q at cap
  have existsOutside : ∃ j,Active c j ∧ ∃ s : K,s∉B ∧ ∀ x,read c j x=read c i (s*x) := by
    by_contra! none
    have low := NormReadSpan.bound c (read c i) B (fun j live => by
      obtain ⟨s,eq⟩ := PairedFieldForms.all_reads (read c i) (visible c li) (read c j)
      have hit : s∈B := by
        by_contra outside
        obtain ⟨x,ne⟩ := none j live s outside
        exact ne (eq x)
      exact ⟨s,hit,eq⟩)
    omega
  obtain ⟨j,lj,s,out,eq⟩ := existsOutside
  have ns : s≠0 := fun z => out (z ▸ B.zero_mem)
  have nt : s≠1 := fun z => out (z ▸ (le_sup_left : fixed K p≤B) (show (1:K)∈fixed K p from one_pow _))
  apply NormRatioRigidity.exclude c i j li lj s ns nt eq m many dim size
  apply PrimeNormDescent.no_invariant ns
  intro S positive small stable
  let t : Fin (2*m+3) := ⟨finrank F S,dim ▸ small⟩
  rcases proper t positive with left|right
  · apply out
    exact (le_sup_left : fixed K p≤B) (scalar_fixed ns S stable p (by simpa only [dim] using left))
  · apply out
    exact (le_sup_right : fixed K q≤B) (scalar_fixed ns S stable q (by simpa only [dim] using right))

theorem small (c : Frame k K) (d : finrank F K=9 ∨ finrank F K=15 ∨ finrank F K=21)
    (size : finrank F c.W=finrank F K+1) : False := by
  rcases d with n|n|n
  · exact frame (m:=3) (p:=1) (q:=3) c n (by decide) size (by decide) (by decide) (by decide) (by decide +kernel)
  · exact frame (m:=6) (p:=3) (q:=5) c n (by decide) size (by decide) (by decide) (by decide) (by decide +kernel)
  · exact frame (m:=9) (p:=3) (q:=7) c n (by decide) size (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms small
end
end CompositeNormDescent

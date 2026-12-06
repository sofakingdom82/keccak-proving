/-
Exact binary polynomial packing widths through 37 channels.
sofakingdom82 and Codex, December 2026.

For 34, 35, 36 and 37 channels the minimum widths are 55, 57, 59 and 61.
One explicit construction gives width 2k−13 for every 34 ≤ k ≤ 64.
At 64 the checked lower and upper bounds are respectively 108 and 115.
The lower bound is StrictSeven.bound in PackingWidth33.lean.

PR 34 supplied the finite local readers and the old larger-width family.
PR 134 supplied the two-channel projective construction and the witnesses
below 34. PRs 52, 58 and 61 explored the finite linked-center model.
https://github.com/MuncleUscles/keccak-proving/pull/34
https://github.com/MuncleUscles/keccak-proving/pull/52
https://github.com/MuncleUscles/keccak-proving/pull/58
https://github.com/MuncleUscles/keccak-proving/pull/61
https://github.com/MuncleUscles/keccak-proving/pull/134
-/
import PackingWidth33
import SmallFamilyArtifact

open _root_.B_ded67fd8e5b0723c6e85f0fa4388b416edbe80d1ac0f524d2c9bef6201b4f8bb

namespace DeepProjective
noncomputable section
open _root_.B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50
open LinkedCRT Polynomial Finset LinearMap
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
variable (g : ι→P) (e : ι→(α→F)→ₗ[F] P) (top : (α→F)→ₗ[F] P)

open ProjectiveAssembly (modulus encodeWithTop)

theorem gap (mon : ∀ i,(g i).Monic) (totalSize : 3≤total g)
    (gap : ∀ i u,(e i u).natDegree+3≤(g i).natDegree) (u : α→F) :
    (encode g e u).natDegree ≤ total g-3 := by
  change ((∑ i,(mulLeft F (other g i)).comp (e i)) u).natDegree≤_
  rw [LinearMap.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  change (other g i*e i u).natDegree≤_
  have sum := Finset.sum_erase_add Finset.univ (fun j => (g j).natDegree) (Finset.mem_univ i)
  have size := gap i u
  have outer : (other g i).natDegree+(g i).natDegree=total g := by
    rw [other,natDegree_prod_of_monic _ _ (fun j _ => mon j)]
    exact sum
  exact natDegree_mul_le.trans (by omega)

theorem assemble (mon : ∀ i,(g i).Monic) (cop : Pairwise fun i j => IsCoprime (g i) (g j))
    (size : 3≤total g) (localGap : ∀ i u,(e i u).natDegree+3≤(g i).natDegree)
    (short : ∀ u,(top u).natDegree≤2) :
    (∀ u,(encodeWithTop g e top u).natDegree≤total g+2) ∧
    (∀ i u v,readAt g cop i (encodeWithTop g e top u*encodeWithTop g e top v)=(e i u*e i v) %ₘ g i) ∧
    (∀ u v,(encodeWithTop g e top u*encodeWithTop g e top v) /ₘ (modulus g)^2=top u*top v) := by
  let G := modulus g
  let N := total g
  let A := encode g e
  let E := encodeWithTop g e top
  have mg : G.Monic := monic_prod_of_monic _ _ (fun i _ => mon i)
  have nd : G.natDegree=N := natDegree_prod_of_monic _ _ (fun i _ => mon i)
  have far (u) : (A u).natDegree≤N-3 := gap g e mon size localGap u
  have scale (u) : (G*top u).natDegree≤N+2 := natDegree_mul_le.trans (by rw [nd]; have b := short u; omega)
  have shape (u) : E u=A u+G*top u := rfl
  refine ⟨?_,?_,?_⟩
  · intro u
    change (E u).natDegree≤N+2
    rw [shape]
    exact natDegree_add_le_of_degree_le ((far u).trans (by omega)) (scale u)
  · intro i u v
    let q := A u*top v+top u*A v+G*(top u*top v)
    have eq : E u*E v=A u*A v+G*q := by rw [shape,shape]; dsimp [q]; ring
    have zero : readAt g cop i (G*q)=0 := by
      change ((localInverse g cop i)^2*(G*q)) %ₘ g i=0
      apply (modByMonic_eq_zero_iff_dvd (mon i)).mpr
      have divides : g i∣G := Finset.dvd_prod_of_mem g (Finset.mem_univ i)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left divides _) _
    change readAt g cop i (E u*E v)=_
    rw [eq,map_add,zero,add_zero]
    exact localProduct g e mon cop i u v
  · intro u v
    let l := A u*A v + A u*(G*top v) + (G*top u)*A v
    have eq : E u*E v=l+G^2*(top u*top v) := by rw [shape,shape]; dsimp [l]; ring
    have a := far u; have b := far v; have x := scale u; have y := scale v
    have n : 3≤N := size
    have low : l.natDegree≤2*N-1 := by
      dsimp only [l]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_mul_le.trans (by omega)
        · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega)
    have n2 : (G^2).natDegree=2*N := by rw [natDegree_pow,nd]
    have zero : l /ₘ (G^2)=0 := (divByMonic_eq_zero_iff (mg.pow 2)).mpr (degree_lt_degree (by omega))
    change (E u*E v) /ₘ G^2=_
    rw [eq,add_divByMonic,zero,zero_add,mul_divByMonic_cancel_left _ (mg.pow 2)]

end
end DeepProjective

namespace WidePlaces
noncomputable section
open _root_.B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50
open LinkedBits PackingBits Polynomial Finset

def places : Array Place := #[
  ⟨5,32,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,51,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,37,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,41,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,47,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,55,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,59,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,61,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨7,173,#[3,11,16,22],#[10,6,11,6,7,7,3],0⟩,
  ⟨7,181,#[1,13,24,26],#[1,0,12,13,13,9,14],0⟩,
  ⟨5,49,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨4,31,#[1,2],#[1,0,2,0],0⟩,
  ⟨6,67,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,73,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,87,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,91,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,97,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,103,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,109,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨8,283,#[6,9,14,18],#[7,11,10,5,11,10,5,11],0⟩,
  ⟨8,285,#[6,9,14,18],#[7,10,11,5,10,11,5,10],0⟩]
def t (i : Fin 21) := places[i.val]!
def bezout : Array ℕ := #[0xd6c073a1d231b2f0103070c0b1209101f3f0301111905131d6d0d0907050b0f1314090b15170f08,0x72e0b6c1a3101021c3b0e11192a070a0d121f0c19181f4e1c4b0e0d1314151607040b0e0d08,0xb56084d1237163f060b183d13281c3904091b081e13092c030e111c14190203191e0706,0x1dd0010a10390d120e170b1408111e37122f0f04030212430b2e0203111a1b100c0d,0xf6e1dc2040f1b20070a1324152e02051229180b0a0d15500c371d100f081f14,0xf5e0d421225060d172a1b2c050e1e29133c0c0709080a3d0c2f07061f18,0x1aa9086f0508070c1c330304123d1336153a0d061017083f184f0b0a,0x10c1abb112c09160b121825123b0d140f10150a05040a37020f,0x5086ee7201d7d2a6f260d0665323e1b08053f0400005a57,0x6ff230755b36110e6b226d36180d793029121d027514,0x18890c451a331f3c1021060b0c150f1603040502,0x32a0db20b22082b0f32051a03080e210106,0x36d518670c0b38271b1617101a1d3433,0x25881b64020313183a2304051116,0x1e6124bf0a0d1c172d342720,0x1c6337f003022e31131e,0x1e571d5e08091011,0x1a4d18430f0e,0x21ec3293,0x7b7a,0x0]
def masks : Array ℕ := #[0x6ff,0x3ff,0xeff,0xbff,0x13ff,0x803ff,0x1bff,0x33ff,0x813ff,0x3bff,0x73ff,0x833ff,0x7bff,0xf3ff,0x873ff,0xfbff,0x1f3ff,0x8f3ff,0x1fbff,0x3f3ff,0x9f3ff,0x3fbff,0x7f3ff,0xbf3ff,0x7fbff,0xbfbff,0xff3ff,0x1bf3ff,0xffbff,0x1bfbff,0x1ff3ff]
def mask (k : ℕ) := masks.getD (k-34) 0
def selected (k : ℕ) := Finset.univ.filter (fun i : Fin 21 => (mask k).testBit i.val)
def width (k : ℕ) := 2*k-13

theorem good : ∀ i,Good (t i) := by decide +kernel
theorem small : ∀ i,∀ j : Fin (arity (t i)),
    (word (col (t i) j)).toNat < 2^((t i).degree-2) := by decide +kernel
theorem noDelta : ∀ i,(t i).delta=0 := by decide
theorem three : ∀ i,3≤(t i).degree := by decide

def cert (i j : Fin 21) := ((bezout.getD i.val 0) >>> (16*(j.val-i.val-1))) % 65536
theorem bitBez : ∀ i j : Fin 21,i<j → (i=8 → j≠10) →
    times ((cert i j)%256) (t i).code ^^^ times ((cert i j)/256) (t j).code=1 := by decide +kernel

theorem copOrdered (i j : Fin 21) (lt : i<j) (ok : i=8 → j≠10) :
    IsCoprime (atom (t i).code) (atom (t j).code) :=
  coprimeOfBits _ _ _ _ (bitBez i j lt ok)

theorem props (i) : (atom (t i).code).Monic ∧ (atom (t i).code).natDegree=(t i).degree :=
  leading _ _ (good i).2.1 (good i).2.2.1

theorem gap (i) (u) : (localE (t i) u).natDegree+3≤(t i).degree := by
  have d := three i
  by_cases z : localE (t i) u=0
  · simpa only [z,natDegree_zero,Nat.zero_add] using d
  have deg : (localE (t i) u).degree < (((t i).degree-2 : ℕ) : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro n hn
    have exp : localE (t i) u=∑ j,u j • atom (col (t i) j) := by
      simp [localE,LinearMap.sum_apply,LinearMap.smulRight_apply]
    rw [exp,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    change u j • (atom (col (t i) j)).coeff n=0
    have low := smallDegree _ _ (small i j)
    simp [(degree_lt_iff_coeff_zero _ _).mp low n hn]
  rw [degree_eq_natDegree z] at deg
  have below : (localE (t i) u).natDegree < (t i).degree-2 := WithBot.coe_lt_coe.mp deg
  omega

theorem recover (i) (u v) :
    localP (t i) ((localE (t i) u*localE (t i) v) %ₘ atom (t i).code)=u*v := by
  have zero : deltaVec (t i)=0 := by
    funext j
    change scalar ((BitVec.ofNat _ (t i).delta).getLsbD j.val)=0
    rw [noDelta]; simp [scalar]
  simpa only [zero,smul_zero,add_zero] using correct _ (good i) u v

def Census (k : ℕ) := (3+∑ i∈selected k,arity (t i))=k ∧
    (∑ i∈selected k,(t i).degree)+3=width k ∧ 3≤∑ i∈selected k,(t i).degree
    ∧ ¬((8 : Fin 21)∈selected k ∧ (10 : Fin 21)∈selected k)
instance (k) : Decidable (Census k) := by unfold Census; infer_instance
theorem census : ∀ j : Fin 31,Census (j.val+34) := by decide +kernel

theorem cop {k} (ok : Census k) (i j : ↥(selected k)) (ne : i≠j) :
    IsCoprime (atom (t i.val).code) (atom (t j.val).code) := by
  have forward {a b : ↥(selected k)} (lt : a.val<b.val) :
      IsCoprime (atom (t a.val).code) (atom (t b.val).code) := by
    apply copOrdered _ _ lt
    intro h₁ h₂
    exact ok.2.2.2 ⟨h₁ ▸ a.property,h₂ ▸ b.property⟩
  rcases lt_or_gt_of_ne (fun h => ne (Subtype.ext h)) with lt|gt
  · exact forward lt
  · exact (forward gt).symm

end
end WidePlaces

namespace WideFamily
noncomputable section
open _root_.B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50
open Polynomial LinearMap Finset LinkedBits PackingBits WidePlaces
open LinkedRange (Packing)
abbrev F := ZMod 2
abbrev P := Polynomial F

def reindex {α β : Type} (s : α→β) : (β→F) →ₗ[F] (α→F) :=
  LinearMap.pi fun i => LinearMap.proj (s i)

theorem assemble (k : ℕ) (ok : Census k) : Packing k (width k) := by
  classical
  let S := ↥(selected k)
  let g (i : S) := atom (t i.val).code
  let m (i : S) := arity (t i.val)
  let α := Fin 3 ⊕ LinkedAssembly.Channels m
  let finite (i : S) : (α→F) →ₗ[F] P :=
    (localE (t i.val)).comp (reindex (fun j => Sum.inr ⟨i,j⟩))
  let atInf : (α→F) →ₗ[F] (Fin 3→F) := reindex Sum.inl
  let top : (α→F) →ₗ[F] P := (localE (t 0)).comp atInf
  have mon (i : S) : (g i).Monic := (props i.val).1
  have sep : Pairwise fun i j : S => IsCoprime (g i) (g j) :=
    fun i j ne => cop ok i j ne
  have finiteGap (i : S) (x : α→F) : (finite i x).natDegree+3≤(g i).natDegree := by
    rw [(props i.val).2]; exact gap i.val _
  have infGap (x : α→F) : (top x).natDegree≤2 := by
    have gap := gap 0 (atInf x)
    change (top x).natDegree+3≤5 at gap
    omega
  have n : LinkedCRT.total g=∑ i∈selected k,(t i).degree := by
    change (∑ i : S,(atom (t i.val).code).natDegree)=_
    simp only [(props _).2]
    exact Finset.sum_coe_sort (selected k) (fun i => (t i).degree)
  have w : LinkedCRT.total g+3=width k := n ▸ ok.2.1
  have size : 3≤LinkedCRT.total g := n ▸ ok.2.2.1
  let E := ProjectiveAssembly.encodeWithTop g finite top
  obtain ⟨bound,atPlace,atTop⟩ := DeepProjective.assemble g finite top mon sep size finiteGap infGap
  let pTop : P →ₗ[F] (Fin 3→F) :=
    (localP (t 0)).comp ((modByMonicHom (atom (t 0).code)).comp (divByMonicHom (ProjectiveAssembly.modulus g ^ 2)))
  let pFin (i : S) : P →ₗ[F] (Fin (m i)→F) :=
    (localP (t i.val)).comp (LinkedCRT.readAt g sep i)
  let D : P →ₗ[F] (α→F) := LinearMap.pi fun s => match s with
    | Sum.inl j => (LinearMap.proj j).comp pTop
    | Sum.inr ⟨i,j⟩ => (LinearMap.proj j).comp (pFin i)
  have prod (x y : α→F) (s : α) : D (E x*E y) s=x s*y s := by
    rcases s with j|⟨i,j⟩
    · have h := congrArg (fun q : P => localP (t 0) (q %ₘ atom (t 0).code) j) (atTop x y)
      have ans := congrFun (recover 0 (atInf x) (atInf y)) j
      exact h.trans ans
    · have h := congrArg (fun q : P => localP (t i.val) q j) (atPlace i x y)
      have ans := congrFun (recover i.val (reindex (fun j => Sum.inr ⟨i,j⟩) x)
        (reindex (fun j => Sum.inr ⟨i,j⟩) y)) j
      exact h.trans ans
  have number : Fintype.card α=k := by
    change Fintype.card (Fin 3 ⊕ (Σ i : S,Fin (m i)))=_
    rw [Fintype.card_sum,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change 3+∑ i : S,arity (t i.val)=_
    rw [Finset.sum_coe_sort (selected k) (fun i => arity (t i))]
    exact ok.1
  let f : α ≃ Fin k := (Fintype.equivFin _).trans (finCongr number)
  let ee := E.comp (reindex f)
  let pp := (reindex f.symm).comp D
  refine ⟨ee,pp,ee.map_add,pp.map_add,?_,?_⟩
  · intro a j hj
    have b := bound (reindex f a)
    change (ee a).natDegree≤LinkedCRT.total g+2 at b
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro a b j
    have h := prod (reindex f a) (reindex f b) (f.symm j)
    change D (ee a*ee b) (f.symm j)=a j*b j
    change D (ee a*ee b) (f.symm j)=a (f (f.symm j))*b (f (f.symm j)) at h
    simpa only [f.apply_symm_apply] using h

theorem upper (k : ℕ) (lo : 34≤k) (hi : k≤64) : Packing k (width k) := by
  let j : Fin 31 := ⟨k-34,by omega⟩
  have ok := census j
  have eq : j.val+34=k := by dsimp [j]; omega
  exact assemble k (eq ▸ ok)

end
end WideFamily

namespace ProjectiveUpper
open _root_.B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedRange

def width (k : ℕ) := if k≤33 then CombinedUpper.coveredWidth k else 2*k-13

theorem combine (early : ∀ k,8≤k → k≤64 → Packing k (CombinedUpper.coveredWidth k))
    (late : ∀ k,34≤k → k≤64 → Packing k (2*k-13)) :
    ∀ k,8≤k → k≤64 → Packing k (width k) := by
  intro k lo hi
  unfold width
  split_ifs with bound
  · exact early k lo hi
  · exact late k (by omega) hi

theorem family : ∀ k,8≤k → k≤64 → Packing k (width k) :=
  combine CombinedUpper.family WideFamily.upper

end ProjectiveUpper


namespace ExactPackingWidth
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedRange

theorem convert {k d : ℕ} (h : Packing k d) : Pack k d := by
  obtain ⟨e,p,ae,ap,bound,prod⟩ := h
  exact ⟨e,p,⟨ae,bound,prod⟩,ap⟩

theorem optimal_width {k d : ℕ} (lo : 8≤k) (hi : k≤37) :
    Pack k d ↔ ProjectiveUpper.width k≤d := by
  constructor
  · intro p
    unfold ProjectiveUpper.width
    split_ifs with early
    · unfold CombinedUpper.coveredWidth
      split_ifs with small
      · have h := Packing37.slim_rate _ _ p; omega
      · have cases : k=30 ∨ k=31 ∨ k=32 ∨ k=33 := by omega
        rcases cases with rfl|rfl|rfl|rfl
        · have h := Packing37.slim_rate _ _ p; omega
        · exact (IndependentFrontier.exact31 d).1 p
        · exact (IndependentFrontier.exact32 d).1 p
        · exact (Width53.exact33 d).1 p
    · have h := StrictSeven.bound d k (by omega) p
      omega
  · intro enough
    exact IndependentFrontier.widen (convert (ProjectiveUpper.family k lo (by omega))) enough

theorem exact37 (d : ℕ) : Pack 37 d ↔ 61≤d := optimal_width (by decide) (by decide)

theorem bounds64 : (∀ d,Pack 64 d → 108≤d) ∧ Pack 64 115 :=
  ⟨fun _ h => IndependentFrontier.width64 h,convert (ProjectiveUpper.family 64 (by decide) (by decide))⟩

end ExactPackingWidth

#print axioms ProjectiveUpper.family
#print axioms ExactPackingWidth.optimal_width
#print axioms ExactPackingWidth.exact37
#print axioms ExactPackingWidth.bounds64

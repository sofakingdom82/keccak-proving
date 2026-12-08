import PlaneWords49
import FourQuinticCubic

namespace BinaryPlaneBasis
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial FourQuinticCubic
open PlaneWords49 (points firstPair lastPoint)

def word {m : ℕ} (p : D m) := (Classical.choose (represent p.property)).val
theorem bound {m : ℕ} (p : D m) : word p<2^(m+1) := (Classical.choose (represent p.property)).isLt
theorem decode {m : ℕ} (p : D m) : val (bits (m+1) (word p))=p.val := Classical.choose_spec (represent p.property)
theorem injective {m : ℕ} : Function.Injective (@word m) := by
  intro p q eq
  exact Subtype.ext ((decode p).symm.trans ((eq ▸ decode q) : val (bits (m+1) (word p))=q.val))

theorem bit {m : ℕ} (p : D m) (i : ℕ) : (word p).testBit i=decide (p.val.coeff i≠0) := by
  by_cases h : i<m+1
  · have eq := congrArg (fun f : P => f.coeff i) (decode p)
    simp only [coeff_bits,if_pos h] at eq
    cases e : (word p).testBit i <;> simp_all
    rw [←eq]; decide
  · have bz := Nat.testBit_lt_two_pow ((bound p).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1 ≤ i)))
    rw [bz,coeff_eq_zero_of_natDegree_lt (by have := memD.mp p.property; omega : p.val.natDegree < i)]
    decide

theorem zero {m : ℕ} : word (0 : D m)=0 := by
  apply Nat.eq_of_testBit_eq
  intro i; rw [bit]; simp

theorem add {m : ℕ} (p q : D m) : word (p+q)=word p ^^^ word q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,bit,bit,bit]
  change decide ((p.val+q.val).coeff i≠0)=_
  rw [coeff_add]
  exact (by decide : ∀ x y : F,decide (x+y≠0)=(decide (x≠0) ^^ decide (y≠0))) _ _

/-- Seven nonzero words of a checked relation plane have a unique ordered
greedy basis. The two comparisons are precisely those used by the finite census. -/
theorem canonical {m : ℕ} (v : Space→ₗ[F] D m) (inj : Function.Injective v) :
    ∃ a b c : ℕ,a<2^(m+1) ∧ b<2^(m+1) ∧ c<2^(m+1) ∧ firstPair a b=true ∧ lastPoint a b c=true ∧
      ∀ x : Space,x≠0 ↔ word (v x)∈points a b c := by
  classical
  let f (x : Space) := word (v x)
  have fi : Function.Injective f := injective.comp inj
  have f0 : f 0=0 := by dsimp [f]; rw [map_zero,zero]
  have fa (x y : Space) : f (x+y)=f x ^^^ f y := by dsimp [f]; rw [map_add,add]
  have n : Fintype.card Space=8 := by simp [Space,F,ZMod.card]
  let S := (Finset.univ : Finset Space).erase 0
  have cs : S.card=7 := by simp [S,n]
  have choose_min (T : Finset Space) (ne : T.Nonempty) :
      ∃ a∈T,∀ x∈T,f a≤f x := by
    obtain ⟨x,hx,mn⟩ := T.exists_min_image f ne
    exact ⟨x,hx,mn⟩
  obtain ⟨x,hx,mx⟩ := choose_min S (Finset.card_pos.mp (by omega))
  let T := S.erase x
  have ct : T.card=6 := by rw [Finset.card_erase_of_mem hx,cs]
  obtain ⟨y,hy,my⟩ := choose_min T (Finset.card_pos.mp (by omega))
  have xx : x≠0 := (Finset.mem_erase.mp hx).1
  have yy : y≠0 ∧ y≠x := ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1,(Finset.mem_erase.mp hy).1⟩
  have zz (x : Space) : x+x=0 := by ext i; exact (by decide : ∀ x : F,x+x=0) _
  have xy : x+y∈T.erase y := by
    simp only [T,S,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    constructor
    · exact fun e => xx (add_right_cancel (b:=y) (e.trans (zero_add y).symm))
    constructor
    · exact fun e => yy.1 (add_left_cancel (a:=x) (e.trans (add_zero x).symm))
    · intro e
      exact yy.2 (add_left_cancel (a:=x) (e.trans (zz x).symm))
  let U := (T.erase y).erase (x+y)
  have cu : U.card=4 := by rw [Finset.card_erase_of_mem xy,Finset.card_erase_of_mem hy,ct]
  obtain ⟨z,hz,mz⟩ := choose_min U (Finset.card_pos.mp (by omega))
  let H := ({0,x,y,x+y} : Finset Space)
  have outside (t : Space) : t∈U ↔ t∉H := by simp [U,T,S,H]; tauto
  have zoff := (outside z).mp hz
  have nz : z≠0 := by intro h; exact zoff (by simp [H,h])
  have shifts (t : Space) (ht : t∈H) : t+z∈U := by
    apply (outside _).mpr
    intro yes
    have hclosed : ∀ a∈H,∀ b∈H,a+b∈H := by
      intro a ha b hb
      simp [H] at ha hb
      rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
        simp [H,add_assoc,zz,add_left_comm,add_comm]
    have both := hclosed t ht (t+z) yes
    rw [←add_assoc,zz,zero_add] at both
    exact zoff both
  have strict {x y : Space} (le : f x≤f y) (ne : x≠y) : f x<f y := lt_of_le_of_ne le (fun e => ne (fi e))
  have positive : 0<f x := by exact Nat.pos_of_ne_zero (fun e => xx (fi (e.trans f0.symm)))
  have first : firstPair (f x) (f y)=true := by
    have one := strict (mx y (Finset.mem_erase.mp hy).2) yy.2.symm
    have two := strict (my (x+y) (Finset.mem_erase.mp xy).2) (Finset.mem_erase.mp xy).1.symm
    simpa [firstPair,←fa] using (show (0<f x ∧ f x<f y) ∧ f y<f (x+y) from ⟨⟨positive,one⟩,two⟩)
  have more (t : Space) (inH : t∈H) (non : t≠0) : f z<f (t+z) := strict (mz _ (shifts t inH))
    (fun e => non (add_right_cancel (b:=z) (e.symm.trans (zero_add z).symm)))
  have uz := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2)
  have last : lastPoint (f x) (f y) (f z)=true := by
    have one := strict (my _ uz.2) uz.1.symm
    have two := more x (by simp [H]) xx
    have three := more y (by simp [H]) yy.1
    have four := more (x+y) (by simp [H]) (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp xy).2).2).1
    simp [lastPoint,←fa]; tauto
  let W := ({x,y,z,x+y,x+z,y+z,(x+y)+z} : Finset Space)
  have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp xy).2).2).1
  have zx := shifts x (by simp [H])
  have zy := shifts y (by simp [H])
  have zxy := shifts (x+y) (by simp [H])
  have disz (t : Space) (ht : t∈U) : t≠0 ∧ t≠x ∧ t≠y ∧ t≠x+y := by
    have h := (outside t).mp ht; simpa [H] using h
  have xz := disz _ zx
  have yz := disz _ zy
  have xyz := disz _ zxy
  have oz := disz _ hz
  have left_ne : x+y≠x ∧ x+y≠y := ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp xy).2).1,(Finset.mem_erase.mp xy).1⟩
  have size : W.card=7 := by
    simp [W,Finset.card_insert_of_notMem,xx,yy.2,Ne.symm yy.2,oz, xz, yz, xyz, left_ne,
      Ne.symm oz.2.1, Ne.symm oz.2.2.1, Ne.symm left_ne.1, Ne.symm left_ne.2,
      Ne.symm xz.2.1,Ne.symm yz.2.1,Ne.symm xyz.2.1,Ne.symm xz.2.2.1,Ne.symm yz.2.2.1,Ne.symm xyz.2.2.1,
      Ne.symm xz.2.2.2,Ne.symm yz.2.2.2,Ne.symm xyz.2.2.2,yy.1,hx0]
  have sub : W⊆S := by
    intro t ht
    simp [W] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [S,xx,yy.1,nz,hx0,xz.1,yz.1,xyz.1]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨f x,f y,f z,bound _,bound _,bound _,first,last,?_⟩
  intro t
  have ht : t≠0 ↔ t∈W := by rw [eq]; simp [S]
  change t≠0 ↔ f t∈points (f x) (f y) (f z)
  rw [ht]
  simp [W,points,←fa,fi.eq_iff]
end
end BinaryPlaneBasis

import CubicChecks51
import SepticFrobenius51

namespace SepticCapacity51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap
open SepticWords51 (R read prod)
open SepticFrobenius51 (top)
open CubicChecks51 (plane Y reply zeroAt bad)

private def bit (b : Bool) : F := if b then 1 else 0
private theorem bit_inj : Function.Injective bit := by decide +kernel
private theorem bit_and : ∀ a b,bit (a && b)=bit a*bit b := by decide +kernel
private theorem square : ∀ a : F,a*a=a := by decide +kernel

private theorem exhaust {X A : Type} [Fintype X] (enc : X→A) (inject : Function.Injective enc)
    (value : Fin 128→A) (I : Finset (Fin 128)) (card : Fintype.card X=I.card)
    (repr : ∀ x,∃ w∈I,value w=enc x) : ∀ w∈I,∃ x,enc x=value w := by
  classical
  choose word inside code using repr
  let f (x : X) : ↥I := ⟨word x,inside x⟩
  have fi : Function.Injective f := by
    intro x y eq
    have same : word x=word y := congrArg Subtype.val eq
    exact inject ((code x).symm.trans ((congrArg value same).trans (code y)))
  have onto := ((Fintype.bijective_iff_injective_and_card f).2 ⟨fi,by rwa [Fintype.card_coe]⟩).2
  intro w hw
  obtain ⟨x,h⟩ := onto ⟨w,hw⟩
  have same : word x=w := congrArg Subtype.val h
  exact ⟨x,(code x).symm.trans (congrArg value same)⟩

private theorem member (i : Fin 4) (s : Fin 3) (x : Fin 128) : x∈Y i s ↔ zeroAt i s x=true := by
  simp [Y]

private theorem zeroAt_iff (i : Fin 4) (s : Fin 3) (x : Nat) :
    zeroAt i s x=true ↔ ∀ j : Fin 3,(prod i (plane s j) x).testBit 6=false := by simp [zeroAt,List.all_eq_true]

private theorem raw {i : Fin 4} (reader : R i→ₗ[F] F) (t : Fin 128)
    (rep : ∀ y,reader y=top i (read i t*y)) (x y : Nat) (ly : y<128) :
    reader (read i x*read i y)=bit (reply i t x y) := by
  rw [rep,←SepticWords51.product _ _ _ ly,←SepticWords51.product _ _ _ (SepticWords51.bounded _ _ _ ly),SepticFrobenius51.coeff]
  rfl

attribute [local irreducible] CubicChecks51.Y CubicChecks51.zeroAt CubicChecks51.reply CubicChecks51.bad
  CubicChecks51.plane SepticWords51.read SepticWords51.prod SepticFrobenius51.top

theorem exclude (i : Fin 4) (s : Fin 3) (E : V 4→ₗ[F] R i) (D : R i→ₗ[F] V 4)
    (law : ∀ x y,D (E x*E y)=x*y)
    (checks : ∀ j x,top i (read i (plane s j)*E x)=0) : False := by
  classical
  have inj : Function.Injective E := by
    intro x y eq
    have same : x*x=y*y := (law x x).symm.trans (eq ▸ law y y)
    funext j
    have atj := congrFun same j
    change x j*x j=y j*y j at atj
    rwa [square,square] at atj
  have repr (x : V 4) : ∃ w∈Y i s,read i w.val=E x := by
    obtain ⟨w,code⟩ := SepticWords51.onto i (E x)
    refine ⟨w,(member i s w).mpr ((zeroAt_iff i s w.val).mpr ?_),code⟩
    intro j
    have h := checks j x
    rw [←code,←SepticWords51.product _ _ _ w.isLt,SepticFrobenius51.coeff] at h
    cases e : (prod i (plane s j) w.val).testBit 6 with
    | false => rfl
    | true => rw [e] at h; exact (one_ne_zero h).elim
  have card : Fintype.card (V 4)=(Y i s).card := by
    rw [CubicChecks51.size]
    change Fintype.card (Fin 4→ZMod 2)=16
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]; decide
  have all := exhaust E inj (fun w : Fin 128 => read i w.val) (Y i s) card repr
  have lift (x : Nat) (low : x<128) (inside : zeroAt i s x=true) : ∃ v : V 4,E v=read i x :=
    all ⟨x,low⟩ ((member i s _).mpr inside)
  obtain ⟨pos,low,inside⟩ := CubicChecks51.obstructed i s
  obtain ⟨v,hv⟩ := lift _ low inside
  have null : v=0 := by
    funext j
    let reader := (LinearMap.proj j).comp D
    obtain ⟨t,rep⟩ := SepticFrobenius51.represents i reader
    have eval (r u : V 4) (x y : Nat) (ry : y<128) (rx : E r=read i x) (uy : E u=read i y) :
        bit (reply i t x y)=r j*u j := by
      rw [←raw reader t rep x y ry,←rx,←uy]
      exact congrFun (law r u) j
    have bval := eval v v _ _ low hv hv
    rw [square] at bval
    change v j=0
    rw [←bval]
    cases e : reply i t (bad i s) (bad i s) with
    | false => rfl
    | true =>
      obtain ⟨bx,by',ix,iy,contrast⟩ := CubicChecks51.conflict i s t e
      obtain ⟨x,hx⟩ := lift _ bx ix
      obtain ⟨y,hy⟩ := lift _ by' iy
      exact (contrast (bit_inj (by rw [bit_and,eval x x _ _ bx hx hx,eval y y _ _ by' hy hy,
          eval x y _ _ by' hx hy,square,square]))).elim
  have same : read i (bad i s)=read i 0 := by rw [←hv,null,map_zero,SepticWords51.read_zero]
  have := SepticWords51.read_inj i low (by decide) same
  omega

#print axioms exclude
end
end SepticCapacity51

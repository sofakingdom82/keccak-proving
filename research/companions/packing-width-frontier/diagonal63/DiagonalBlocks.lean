import Frontier56
import Width112
import Boundary52

namespace DiagonalBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k s : ℕ}
variable (c : Code U m n)

/-- The shortening inequalities needed to classify tight divisors. -/
structure Geometry (k n s : ℕ) : Prop where
  gap : n+3≤2*k
  size : 2*(2*s+1)≤n
  smallIndex : s≤10
  bound : ∀ w e j,0<w → w≤n → e+j=k → Pack j (n-w+1) →
    w+1≤2*e ∧ (2*e=w+1 → w≤2*s+1)

theorem geometry {off lower : ℕ} (line : 2*k=n+1+off) (gap : n+3≤2*k)
    (size : 2*(2*s+1)≤n) (index : s≤10) (cutoff : k≤lower+s+1)
    (minimal : ∀ d,Pack k d → n+1≤d)
    (previous : ∀ j d,j<k → Pack j d → 2*j+1≤d+off)
    (strict : ∀ j d,j<lower → Pack j d → 2*j+2≤d+off) : Geometry k n s where
  gap := gap
  size := size
  smallIndex := index
  bound w e j pos low dims pack := by
    have drop : j<k := by
      by_contra! no
      have eq : j=k := by omega
      rw [eq] at pack
      have h := minimal _ pack
      omega
    have h := previous _ _ drop pack
    refine ⟨by omega,?_⟩
    intro eq
    by_cases hit : j<lower
    · have z := strict _ _ hit pack; omega
    · omega

private theorem estimates (hyp : Geometry k n s) (dim : finrank F U=k) (a : Divisor)
    (pos : 0<wt a) (low : wt a≤n) :
    wt a+1≤2*fee c a ∧ (2*fee c a=wt a+1 → wt a≤2*s+1) := by
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank F (space c a)=finrank F U at dims
  exact hyp.bound _ _ _ pos low (dims.trans dim) (pack_after_cut c a.p a.nz (wt a))

theorem cut (hyp : Geometry k n s) (dim : finrank F U=k) (a : Divisor) (pos : 0<wt a) (low : wt a≤n) :
    wt a+1≤2*fee c a := (estimates c hyp dim a pos low).1

theorem small (hyp : Geometry k n s) (dim : finrank F U=k) {a : Divisor} (h : Tight c a) : wt a≤2*s+1 :=
  (estimates c hyp dim a h.1 h.2.1).2 h.2.2

theorem extend {a : Divisor} (h : Tight c a) :
    ∃ b,Maximal c b ∧ factor a b := by
  classical
  let good (j : ℕ) := ∃ b,Tight c b ∧ factor a b ∧ wt b+j=n
  have ex : ∃ j,good j := ⟨n-wt a,a,h,factor_self _,by have := h.2.1; omega⟩
  obtain ⟨b,t,ab,wb⟩ := Nat.find_spec ex
  refine ⟨b,⟨t,?_⟩,ab⟩
  intro d td bd
  have cand : good (n-wt d) := ⟨d,td,factor_trans ab bd,by have := td.2.1; omega⟩
  have pick := Nat.find_min' ex cand
  exact factor_eq bd (by have := td.2.1; have := factor_wt bd; omega)

theorem separate (hyp : Geometry k n s) (dim : finrank F U=k) {a b : Divisor}
    (ha : Maximal c a) (hb : Maximal c b) (ne : a≠b) : Apart a b := by
  apply apart_of_zero
  by_contra! pos
  have wa := DiagonalBlocks.small c hyp dim ha.1
  have wb := DiagonalBlocks.small c hyp dim hb.1
  have line := hyp.gap
  have room := hyp.size
  have size := weight_sum a b
  have lm := factor_wt (meet_left a b)
  have rm := factor_wt (meet_right a b)
  have p := ha.1.1
  have gt := DiagonalBlocks.cut c hyp dim (meet a b) (by omega) (by omega)
  have jt := DiagonalBlocks.cut c hyp dim (join a b) (by omega) (by omega)
  have incl : space c a ⊔ space c b ≤ space c (meet a b) :=
    sup_le (space_anti c (meet_left a b) (by omega)) (space_anti c (meet_right a b) (by omega))
  have cheaper := codim_anti incl
  have sum := codim_sum (space c a) (space c b)
  rw [←space_join c (by omega : wt a≤n) (by omega : wt b≤n) (by omega)] at sum
  change fee c (meet a b)≤_ at cheaper
  change _+fee c (join a b)=fee c a+fee c b at sum
  have ea := ha.1.2.2; have eb := hb.1.2.2
  have tight : Tight c (join a b) := ⟨by omega,by omega,by omega⟩
  have left : factor a (join a b) := ⟨dvd_lcm_left _ _,le_max_left _ _⟩
  have right : factor b (join a b) := ⟨dvd_lcm_right _ _,le_max_right _ _⟩
  exact ne ((ha.2 _ tight left).trans (hb.2 _ tight right).symm)

theorem reader (hyp : Geometry k n s) (dim : finrank F U=k) (i : Fin m) :
    ∃ (r : ℕ) (g : P) (s : Support c i g r),
    r=0 ∨ ∃ b, Maximal c b ∧ factor (lift g r s.nonzero) b := by
  let r := width (c.read i) n n
  have rank := rank_cap c i
  change r+2*finrank F U≤2*(n+1)+1 at rank
  have line := hyp.gap
  have room := hyp.size
  have low : r≤n := by omega
  obtain ⟨g,s⟩ := exists_support c i (r:=r) rfl low
  let a := lift g r s.nonzero
  have w : wt a=r := wt_lift _ s.degree
  refine ⟨r,g,s,?_⟩
  by_cases z : r=0
  · exact Or.inl z
  have hi : 2*fee c a≤r+1 := by change 2*cost c g (wt a)≤r+1; rw [w]; exact s.price
  have p := DiagonalBlocks.cut c hyp dim a (by omega) (by omega)
  exact Or.inr (DiagonalBlocks.extend c (⟨by omega,by omega,by omega⟩ : Tight c a))

end
end DiagonalBlocks

namespace DiagonalReaders
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks LinearMap Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
variable {k n s : ℕ}

theorem locate (c : Full k n) (hyp : DiagonalBlocks.Geometry k n s) (id : c.bits=LinearMap.id) (i : Fin k) : ∃ b, Uses c i b := by
  have dim : finrank F (V k)=k := finrank_fin_fun ..
  obtain ⟨r,g,s,zero|⟨b,live,f⟩⟩ := DiagonalBlocks.reader c hyp dim i
  · have w : wt (lift g r s.nonzero)=0 := (wt_lift _ s.degree).trans zero
    have u := factor_eq (unit_divides (lift g r s.nonzero)) (wunit.trans w.symm)
    have nx : (c.enc (1 : V k):P)≠0 := by
      intro h
      have z : (1:V k)=0 := c.enc_inj (by rw [map_zero]; exact Subtype.ext h)
      exact zero_ne_one ((congrFun z i).symm : (0:F)=1)
    let v := lift (c.enc (1:V k):P) n nx
    have f : factor (lift g r s.nonzero) (mulD v v) := u ▸ unit_divides _
    have contradiction := kills_square c s nx f
    rw [id] at contradiction
    exact (one_ne_zero (show (1:F)=0 from contradiction)).elim
  · exact ⟨⟨b,live⟩,r,g,s,f⟩

end
end DiagonalReaders

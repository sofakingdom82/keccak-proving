import OriginalWidth51

namespace EdgeBlocks
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks
local instance : GCDMonoid P := EuclideanDomain.gcdMonoid P
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k : ℕ}
variable (c : Code U m n)

/-- Equality in the uniform dimension bound, above the diagonal boundary. -/
structure Edge (k n : ℕ) : Prop where
  rate : 7*k=4*(n+1)+4
  gap : n+16≤2*k
  size : 14≤n

private theorem cost_bound (e : Edge k n) (dim : finrank Apolar.F U=k) (a : Divisor) (low : wt a≤n) :
    4*wt a≤7*fee c a ∨ wt a+2≤2*fee c a := by
  have dims := (space c a).finrank_quotient_add_finrank
  change fee c a+finrank Apolar.F (space c a)=finrank Apolar.F U at dims
  have child := pack_after_cut c a.p a.nz (wt a)
  change Pack (finrank Apolar.F (space c a)) (n-wt a+1) at child
  by_cases large : 51≤finrank Apolar.F (space c a)
  · have h := OriginalWidth51.uniform _ _ large child
    have rate := e.rate
    omega
  · have h := Boundary51.boundary.earlier _ _ (by omega) child
    have gap := e.gap
    omega

theorem cut (e : Edge k n) (dim : finrank Apolar.F U=k) (a : Divisor) (pos : 0<wt a) (low : wt a≤n) :
    wt a+1≤2*fee c a := by
  rcases cost_bound c e dim a low with h|h <;> omega

theorem small (e : Edge k n) (dim : finrank Apolar.F U=k) {a : Divisor} (h : Tight c a) : wt a≤7 := by
  obtain ⟨_,low,eq⟩ := h
  rcases cost_bound c e dim a low with left|right <;> omega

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

theorem separate (hyp : Edge k n) (dim : finrank F U=k) {a b : Divisor}
    (ha : Maximal c a) (hb : Maximal c b) (ne : a≠b) : Apart a b := by
  apply apart_of_zero
  by_contra! pos
  have wa := EdgeBlocks.small c hyp dim ha.1
  have wb := EdgeBlocks.small c hyp dim hb.1
  have line := hyp.gap
  have room := hyp.size
  have size := weight_sum a b
  have lm := factor_wt (meet_left a b)
  have rm := factor_wt (meet_right a b)
  have p := ha.1.1
  have gt := EdgeBlocks.cut c hyp dim (meet a b) (by omega) (by omega)
  have jt := EdgeBlocks.cut c hyp dim (join a b) (by omega) (by omega)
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

theorem reader (hyp : Edge k n) (dim : finrank F U=k) (i : Fin m) :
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
  have p := EdgeBlocks.cut c hyp dim a (by omega) (by omega)
  exact Or.inr (EdgeBlocks.extend c (⟨by omega,by omega,by omega⟩ : Tight c a))

end
end EdgeBlocks

namespace EdgeReaders
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks LinearMap Finset
open NonicFactors (Clear)
open BoundaryReaders (Full Uses)
variable {k n : ℕ}

theorem locate (c : Full k n) (hyp : EdgeBlocks.Edge k n) (id : c.bits=LinearMap.id) (i : Fin k) : ∃ b, Uses c i b := by
  have dim : finrank F (V k)=k := finrank_fin_fun ..
  obtain ⟨r,g,s,zero|⟨b,live,f⟩⟩ := EdgeBlocks.reader c hyp dim i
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
end EdgeReaders

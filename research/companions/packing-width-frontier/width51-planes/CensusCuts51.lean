import MirrorAt51
namespace CensusCuts51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}

def Pass (w h : ℕ) := (w≤87 → 51≤88-w+h ∧ 255≤3*(88-w)+8+5*h ∧
    (0<w → 102≤88-w+13+2*h) ∧ (51≤33+h → 102≤88-w+12+2*h)) ∧ (87<w → 51≤h)

instance (w h : ℕ) : Decidable (Pass w h) := by unfold Pass; infer_instance

theorem test (hyp : Hyp 51 87) (c : Code U m 87) (dim : finrank F U=51) (I : Finset (BoundaryBlocks.Block c)) :
    let w := ∑ b∈I,wt b.val
    let h := ∑ b∈I,fee c b.val
    Pass w h := by
  classical
  have range : 51≤61 := by decide
  dsimp only
  obtain ⟨p,weight,_,div⟩ := product c hyp dim range I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) 87 nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  constructor
  · intro low
    have wp : wt p≤87 := by omega
    have embed : S≤space c p := by
      intro x hx
      by_cases nx : (c.enc x:P)=0
      · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
        rw [x0]; exact Submodule.zero_mem _
      have f := force x hx nx
      apply (mem_space c p wp x).2
      have d := memD.mp (c.enc x).property
      exact ⟨f.1,by have ex := f.2; change p.e≤87-(c.enc x:P).natDegree at ex; omega⟩
    have le := Submodule.finrank_mono embed
    have child := pack_after_cut c p.p p.nz (wt p)
    change Pack (finrank F (space c p)) (87-wt p+1) at child
    have a := input_width child
    have b := slim_rate _ _ child
    have below := Submodule.finrank_le (space c p)
    have drop (positive : 0<wt p) : finrank F (space c p)<51 := by
      by_contra! ge
      have eq : finrank F (space c p)=51 := by omega
      rw [eq] at child
      have minWidth := hyp.minimal _ child
      omega
    refine ⟨by omega,by omega,?_,?_⟩
    · intro pos
      have best := hyp.earlier _ _ (drop (by omega)) child
      omega
    · intro hfee
      by_cases small : finrank F (space c p)≤33
      · have best := Tight55.previous small child
        omega
      · by_cases positive : 0<wt p
        · have best := hyp.earlier _ _ (drop positive) child
          omega
        · omega
  · intro high
    have van : S=⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      apply (Submodule.mem_bot F).mpr
      apply c.enc_inj
      rw [map_zero]
      apply Subtype.ext
      by_contra nz
      have lim := factor_wt (force x hx nz)
      rw [wt_lift _ (c.enc x).property] at lim
      omega
    rw [van,finrank_bot] at ds
    rw [van] at cs
    omega

theorem sampled (hyp : Hyp 51 87) {c : Code U m 87} (dim : finrank F U=51) (I : Finset (Block c))
    (p : Profile 16) (fit : Fits p (counts I)) : Pass (total p weight) (total p cost) := by
  obtain ⟨J,_,h⟩ := realize I p fit
  simpa only [weight_sum h,cost_sum h] using test hyp c dim J

#print axioms sampled
end
end CensusCuts51

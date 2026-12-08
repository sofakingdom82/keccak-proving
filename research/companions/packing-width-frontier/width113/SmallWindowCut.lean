import SecondWitness

namespace SmallWindowCut
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Polynomial Packing37 ExactBlocks BlockCapacity
open NineQuintics RelativeCuts BoundaryBlocks
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m n k s : ℕ}
variable (c : Code U m n)


open CountProfiles BoundaryCuts

theorem test (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k) (I : Finset (BoundaryBlocks.Block c))
    (low : (∑ b∈I,wt b.val)≤n) : 3*k≤2*(n+1-(∑ b∈I,wt b.val))+3+3*(∑ b∈I,fee c b.val) := by
  classical
  obtain ⟨p,weight,_,div⟩ := DiagonalCut.product c hyp dim I
  obtain ⟨S,cs,inc⟩ := AwayCounts.family (U:=U) I (fun b => space c b.val)
  change codim S≤∑ b∈I,fee c b.val at cs
  have ds := S.finrank_quotient_add_finrank
  change codim S+finrank F S=finrank F U at ds
  have force (x : U) (hx : x∈S) (nz : (c.enc x:P)≠0) : factor p (lift (c.enc x:P) n nz) :=
    div _ (fun b hb => member_factor c b.property.1.2.1 nz (inc b hb hx))
  have wp : wt p≤n := by omega
  have embed : S≤space c p := by
    intro x hx
    by_cases nx : (c.enc x:P)=0
    · have x0 : x=0 := by apply c.enc_inj; rw [map_zero]; exact Subtype.ext nx
      rw [x0]; exact Submodule.zero_mem _
    have f := force x hx nx
    apply (mem_space c p wp x).2
    have d := memD.mp (c.enc x).property
    exact ⟨f.1,by have ex := f.2; change p.e≤n-(c.enc x:P).natDegree at ex; omega⟩
  have le := Submodule.finrank_mono embed
  have child := pack_after_cut c p.p p.nz (wt p)
  change Pack (finrank F (space c p)) (n-wt p+1) at child
  have h := Packing37.first _ _ child
  omega

theorem sampled (hyp : DiagonalBlocks.Geometry k n s) (dim : finrank F U=k)
    (I : Finset (BoundaryBlocks.Block c)) (p : Profile s) (fit : Fits p (counts I)) (low : total p weight≤n) :
    3*k≤2*(n+1-total p weight)+3+3*total p cost := by
  obtain ⟨J,_,jr⟩ := realize I p fit
  have h := test c hyp dim J (by rwa [weight_sum jr])
  rwa [weight_sum jr,cost_sum jr] at h

#print axioms sampled
end
end SmallWindowCut

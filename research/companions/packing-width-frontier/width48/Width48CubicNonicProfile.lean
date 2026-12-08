import CubicNonicSelection
import CubicNonicSites
import CubicNonicPlane

namespace Width48CubicNonicProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37
open BoundaryBlocks BoundaryReaders BoundaryCuts
variable {c : Full 48 81}

theorem exclude (hyp : Hyp 48 81) (id : c.bits=LinearMap.id) (I : Finset (BoundaryBlocks.Block c))
    (bits : BoundaryBlocks.Block c→Finset (Fin 48)) (covers : 48=∑ b∈I,(bits b).card)
    (use : ∀ b,∀ i∈bits b,Uses c i b)
    (shape : ∀ b∈I,wt b.val=1 ∨ wt b.val=3 ∨ wt b.val=5 ∨ wt b.val=7 ∨ wt b.val=9)
    (three : (classSet c I 3).card=1) (five : (classSet c I 5).card=4)
    (seven : (classSet c I 7).card=8) (nine : (classSet c I 9).card=1) : False := by
  obtain ⟨J,_,weight,room,big⟩ := CubicNonicSelection.choose I three five seven nine
  obtain ⟨M,sub,e,assign⟩ := CubicNonicCounts.full hyp id I bits covers use shape three five seven nine
  obtain ⟨q,j,r,s,wq,fq,pq,wj,wr,ws,cr,cs,rs,left,right⟩ :=
    CubicNonicSites.sites hyp sub big e assign shape three nine
  exact CubicNonicPlane.exclude J hyp weight room.ge q j wq fq pq wj r s wr ws cr cs rs left right

#print axioms exclude
end
end Width48CubicNonicProfile

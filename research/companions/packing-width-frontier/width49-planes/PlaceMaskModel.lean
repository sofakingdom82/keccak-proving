import HomogeneousWords
import BinaryPlaneBasis
import MarkedPlane49

namespace PlaceMaskModel
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts BoundaryBlocks BoundarySlots
open HomogeneousWords (form carry)
abbrev Site := Fin 11
def slots : Site→Slot :=
  ![.inl 0,.inl 1,.inl 2,.inr (.inl 0),.inr (.inl 1),
    .inr (.inr 0),.inr (.inr 1),.inr (.inr 2),.inr (.inr 3),.inr (.inr 4),.inr (.inr 5)]
def degrees : Site→Nat := ![1,1,1,3,3,5,5,5,5,5,5]
def words : Site→Nat := ![2,3,1,11,13,37,41,47,55,59,61]
theorem inj : Function.Injective slots := by decide +kernel
theorem onto (s : Slot) : ∃ j,slots j=s := by
  rcases s with i|i|i <;> fin_cases i <;> decide +kernel
theorem weight (i : Site) : wt (place (slots i))=degrees i := by
  fin_cases i
  · exact wR 0
  · exact wR 1
  · exact wR 2
  · exact wC 0
  · exact wC 1
  · exact wH 0
  · exact wH 1
  · exact wH 2
  · exact wH 3
  · exact wH 4
  · exact wH 5
theorem value (i : Site) : (place (slots i)).p=form (degrees i+1) (words i) := by fin_cases i <;> rfl
theorem small (i : Site) : words i<2^(degrees i+1) := by revert i; decide +kernel

def divides (d p : Nat) (j : Site) : Bool :=
  degrees j≤d && (List.range (2^(d-degrees j+1))).any (fun q => carry (degrees j+1) (words j) q==p)

theorem divides_iff {b : Divisor} {d p : Nat} (w : wt b=d) (size : p<2^(d+1)) (eq : form (d+1) p=b.p)
    (j : Site) : divides d p j=true ↔ factor (place (slots j)) b := by
  simp only [divides,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨le,q,qs,same⟩
    have lift := HomogeneousWords.mul_form (degrees j) (d-degrees j) (words j) q (small j) qs
    rw [same,show degrees j+(d-degrees j)+1=d+1 by omega,eq,←value] at lift
    apply of_product lift.symm
    have degree := memD.mp (bits_mem (d-degrees j) q)
    rw [weight,w]; change (form (d-degrees j+1) q).natDegree≤d-degrees j at degree; omega
  · intro dv
    obtain ⟨r,prod,_⟩ := LowSepticPlaces44.complement dv
    have sizes := congrArg wt prod
    rw [w,wt_mul,weight] at sizes
    have er : r.p∈D (d-degrees j) := memD.mpr (by have : r.p.natDegree+r.e=wt r := rfl; omega)
    obtain ⟨q,qs⟩ := represent er
    have mul := HomogeneousWords.mul_form (degrees j) (d-degrees j) (words j) q (small j) q.isLt
    rw [show degrees j+(d-degrees j)+1=d+1 by omega,←value] at mul
    change form (d+1) (carry (degrees j+1) (words j) q)=(place (slots j)).p*val (bits (d-degrees j+1) q) at mul
    rw [qs] at mul
    have ep : b.p=(place (slots j)).p*r.p := congrArg Divisor.p prod
    have limit := HomogeneousWords.mul_bound (degrees j) (d-degrees j) (words j) q (small j) q.isLt
    rw [show degrees j+(d-degrees j)+1=d+1 by omega] at limit
    exact ⟨by omega,q,q.isLt,HomogeneousWords.inj limit size (mul.trans (ep.symm.trans eq.symm))⟩

/-- At a single-mark block the catalogue identifies the corresponding slot. -/
def sole (d p : Nat) (j : Site) : Bool :=
  divides d p j && (List.finRange 11).all (fun i => !divides d p i || i==j)

theorem sole_of {b : Divisor} {d p : Nat} (w : wt b=d) (size : p<2^(d+1)) (eq : form (d+1) p=b.p)
    (j : Site) (hit : factor (place (slots j)) b)
    (unique : ∀ s t : Slot,factor (place s) b → factor (place t) b → s=t) : sole d p j=true := by
  simp only [sole,Bool.and_eq_true,List.all_eq_true]
  refine ⟨(divides_iff w size eq j).mpr hit,?_⟩
  intro i _
  by_cases h : divides d p i=true
  · have same := inj (unique _ _ ((divides_iff w size eq i).mp h) hit)
    simp [same]
  · simp [Bool.eq_false_iff.mpr h]

end
end PlaceMaskModel

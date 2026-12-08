import EdgeZeros

namespace EdgeProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Polynomial Module LinearMap Packing37 BoundaryBlocks BoundaryCuts CountProfiles
variable {k n : ℕ} {c : Code (V k) k n}

def Bad (k n : ℕ) (p : Profile 3) (r : ℕ) := n+1-k+r≤total p (fun i => i.val+1) ∧
  ¬(total p (fun i => (2^(r-(i.val+1))-1)*weight i)≤(2^r-1)*(total p weight-(n+2)))
instance (k n : ℕ) (p : Profile 3) (r : ℕ) : Decidable (Bad k n p r) := by unfold Bad; infer_instance

theorem exclude (hyp : EdgeBlocks.Edge k n) (I : Finset (Block c)) (p : Profile 3) (fit : Fits p (counts I)) (r : ℕ) (bad : Bad k n p r) : False := by
  obtain ⟨J,_,jr⟩ := realize I p fit
  have size : n+1-k+r≤∑ t∈J,(wt t.val-fee c t.val) := by rw [deficit_sum jr]; exact bad.1
  have bound := EdgeZeros.count c hyp (by rw [finrank_fin_fun]) J r size
  have total := jr.sum (fun t => (2^(r-(wt t.val-fee c t.val))-1)*wt t.val)
    (fun i => (2^(r-(i.val+1))-1)*weight i) (by
      intro i b _ wb
      have eq := b.property.1.2.2
      have diff : wt b.val-fee c b.val=i.val+1 := by unfold weight at wb; omega
      rw [diff,wb])
  rw [total,weight_sum jr] at bound
  exact bad.2 bound

#print axioms exclude
end
end EdgeProfile

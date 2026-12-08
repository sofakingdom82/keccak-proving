import DivisorIncidence

namespace ComplementProfile
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module LinearMap Polynomial Packing37 BoundaryBlocks BoundaryCuts BoundaryReaders CountProfiles
open NineQuintics RelativeCuts DivisorAmbient

theorem exclude {k n s m r : ℕ} {c : Full k n} (hyp : DiagonalBlocks.Geometry k n s)
    (I : Finset (Block c)) (p q : Profile s) (fit : Fits p (counts I)) (inner : Fits q p) (a : Fin s)
    (has : 0<p a) (low : weight a≤m) (eligible : ∀ i,0<q i → i≠a ∧ weight i≤m ∧ m<2*weight i)
    (weightEq : total p weight=n+m+2) (many : m<total p (fun _=>1))
    (room : n+1-k+r≤total p (fun j=>j.val+1))
    (excess : 2^r-2^(r-(a.val+1))<total q (fun i=>2^(r-(i.val+1))-2^(m+1-(weight i+weight a)))) : False := by
  classical
  obtain ⟨J,_,jr⟩ := realize I p fit
  obtain ⟨T,sub,tr⟩ := realize J q (fun i=>by change q i≤(classSet c J (weight i)).card; rw [jr.numbers]; exact inner i)
  have cnt := jr.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cnt
  obtain ⟨v,inj,ranks⟩ := DiagonalParameters.parameters (m:=m) hyp r J
    (by rw [weight_sum jr,weightEq]) (by rw [deficit_sum jr]; exact room) (by omega)
  obtain ⟨A,ha⟩ := Finset.card_pos.mp ((jr.numbers a).symm ▸ has)
  obtain ⟨inA,wa⟩ := Finset.mem_filter.mp ha
  let K (b : Block c) := DivisorIncidence.K v b.val
  have sep {x y : Block c} (ne : x≠y) := DiagonalBlocks.separate c hyp (by rw [finrank_fin_fun]) x.property y.property (fun e=>ne (Subtype.ext e))
  have target (t : T) : t.val≠A ∧ wt t.val.val≤m ∧ m<2*wt t.val.val := by
    obtain ⟨i,pos,w⟩ := tr.covered t.val t.property
    obtain ⟨ne,lo,hi⟩ := eligible i pos
    refine ⟨?_,w ▸ lo,w ▸ hi⟩
    intro eq
    rw [eq,wa] at w
    apply ne; apply Fin.ext; unfold weight at w; omega
  have dis : Pairwise fun x y : T=>K x.val⊓K y.val=⊥ := by
    intro x y ne
    apply DivisorIncidence.incompatible v inj (sep (fun e=>ne (Subtype.ext e))) (target x).2.1 (target y).2.1
    have h := (target x).2.2; have h' := (target y).2.2; omega
  have rank {i : Fin s} {b : Block c} (inJ : b∈J) (w : wt b.val=weight i) (l : wt b.val≤m) :
      r-(i.val+1)≤finrank F (K b) := by
    have h := ranks ⟨b,inJ⟩ l
    change r-(wt b.val-fee c b.val)≤finrank F (K b) at h
    have e := b.property.1.2.2
    change 2*fee c b.val=wt b.val+1 at e
    unfold weight at w; omega
  let term (b : Block c) := 2^finrank F (K b)-2^finrank F ↥(K b⊓K A)
  have cap := KernelComplement.budget (K A) (fun t : T=>K t.val) dis
  change (∑ t : T,term t.val)≤2^r-2^finrank F (K A) at cap
  rw [Finset.sum_coe_sort T term] at cap
  let price (b : Block c) := 2^(r-(wt b.val-fee c b.val))-2^(m+1-(wt b.val+weight a))
  have atPrice (i : Fin s) (b : Block c) (w : wt b.val=weight i) : price b=2^(r-(i.val+1))-2^(m+1-(weight i+weight a)) := by
    have e := b.property.1.2.2
    change 2*fee c b.val=wt b.val+1 at e
    have h : wt b.val-fee c b.val=i.val+1 := by unfold weight at w; omega
    dsimp [price]; rw [h,w]
  have le : (∑ b∈T,price b)≤∑ b∈T,term b := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨i,pos,w⟩ := tr.covered b hb
    have bnd := target ⟨b,hb⟩
    have left := rank (sub hb) w bnd.2.1
    have right := DivisorIncidence.intersection_bound v inj (sep bnd.1) bnd.2.1 (wa ▸ low)
    change finrank F ↥(K b⊓K A)≤_ at right
    rw [wa,w] at right
    rw [atPrice i b w]
    have l := Nat.pow_le_pow_right (by decide : 0<2) left
    have u := Nat.pow_le_pow_right (by decide : 0<2) right
    dsimp only [term]; omega
  rw [tr.sum _ _ (fun i b _ w=>atPrice i b w)] at le
  have anchor := Nat.pow_le_pow_right (by decide : 0<2) (rank inA wa (wa ▸ low))
  omega

#print axioms exclude
end
end ComplementProfile

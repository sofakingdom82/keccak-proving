import PackingWidth42

namespace PrimeQuinticSites
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Polynomial

private theorem top_coeff : ∀ i : Fin 6,digit (quintic i) 5≠0 := by decide

theorem degree (i : Fin 6) : (H i).p.natDegree=5 := by
  have low := le_natDegree_of_ne_zero (p:=val (quintic i)) (n:=5) (by rw [coeff_val]; exact top_coeff i)
  have weight := wH i
  change (H i).p.natDegree+(H i).e=5 at weight
  change 5≤(H i).p.natDegree at low
  omega

theorem finite (i : Fin 6) : (H i).e=0 := by
  have weight := wH i
  change (H i).p.natDegree+(H i).e=5 at weight
  rw [degree] at weight
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem nonsplit : ∀ (i : Fin 6) (x : Fin 8) (y : Fin 32),∃ t : Fin 7,
    digit (quintic i) t≠digit (prod (bits 3 x) (bits 5 y)) t := by decide +kernel

theorem prime (i : Fin 6) : Irreducible (H i).p := by
  by_contra no
  have deg := degree i
  obtain ⟨a,b,eq,_,_,_,_,apos,ordered,total⟩ :=
    LargeFactorShapes.ordered (H i).nz (by omega) no
  obtain ⟨x,hx⟩ := represent (p:=a) (s:=2) (memD.mpr (by omega))
  obtain ⟨y,hy⟩ := represent (p:=b) (s:=4) (memD.mpr (by omega))
  obtain ⟨t,ne⟩ := nonsplit i x y
  apply ne
  rw [←coeff_val,←coeff_val,val_prod,hx,hy,←eq]
  rfl

#print axioms prime
end
end PrimeQuinticSites

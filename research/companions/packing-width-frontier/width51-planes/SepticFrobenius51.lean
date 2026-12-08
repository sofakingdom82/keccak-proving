import SepticWords51

namespace SepticFrobenius51
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Packing37 Module LinearMap NineQuintics RelativeCuts
open HomogeneousWords (form carry)
open SepticWords51 (catalog modulus R read prod)

def top (i : Fin 4) : R i→ₗ[F] F := (lcoeff F 6).comp (AdjoinRoot.modByMonicHom (SepticWords51.mon i))

theorem coeff (i : Fin 4) (x : Nat) : top i (read i x)=(if x.testBit 6 then 1 else 0) := by
  change ((AdjoinRoot.modByMonicHom (SepticWords51.mon i)) (AdjoinRoot.mk (modulus i) (form 7 x))).coeff 6=_
  rw [AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff (SepticWords51.mon i)).mpr (degree_lt_degree (by
    have d : (form 7 x).natDegree≤6 := memD.mp (bits_mem 6 x)
    rw [SepticWords51.degree]; omega))]
  change (val (bits 7 x)).coeff 6=_
  rw [coeff_bits,if_pos (by decide : 6<7)]

private theorem dual_witness : ∀ (i : Fin 4) (s : Fin 128),s.val≠0 →
    ∃ j : Fin 7,(prod i s (2^j.val)).testBit 6=true := by decide +kernel

theorem represents (i : Fin 4) (f : R i→ₗ[F] F) : ∃ s : Fin 128,∀ y,f y=top i (read i s*y) := by
  letI : FiniteDimensional F (R i) := (SepticWords51.mon i).finite_adjoinRoot
  let L : R i→ₗ[F] Module.Dual F (R i) := {
    toFun := fun u => (top i).comp (Algebra.lmul F (R i) u)
    map_add' := by intro u v; ext z; change top i ((u+v)*z)=top i (u*z)+top i (v*z); rw [add_mul,map_add]
    map_smul' := by intro c u; ext z; change top i ((c • u)*z)=c • top i (u*z); rw [smul_mul_assoc,map_smul] }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    apply (Submodule.mem_bot F).mpr
    obtain ⟨s,rfl⟩ := SepticWords51.onto i u
    by_contra ne
    have nz : s.val≠0 := fun h => ne (by rw [h,SepticWords51.read_zero])
    obtain ⟨j,hj⟩ := dual_witness i s nz
    have eq := LinearMap.congr_fun (show L (read i s)=0 from hu) (read i (2^j.val))
    have bound : ∀ k : Fin 7,2^k.val<128 := by decide
    change top i (read i s*read i (2^j.val))=0 at eq
    rw [←SepticWords51.product i _ _ (bound j),coeff,hj] at eq
    exact one_ne_zero eq
  have dims : finrank F (R i)=finrank F (Module.Dual F (R i)) := Subspace.dual_finrank_eq.symm
  obtain ⟨u,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj f
  obtain ⟨s,rfl⟩ := SepticWords51.onto i u
  exact ⟨s,fun y => (LinearMap.congr_fun h y).symm⟩

def cofactor (i : Fin 4) (j : Fin 2) := (![![21,49],![19,11],![31,11],![25,11]] : Fin 4→Fin 2→Nat) i j
def other (i : Fin 4) (j : Fin 2) := (![![11,7],![11,19],![11,31],![11,25]] : Fin 4→Fin 2→Nat) i j
def coDegree (i : Fin 4) (j : Fin 2) := (![![4,5],![4,3],![4,3],![4,3]] : Fin 4→Fin 2→Nat) i j

private theorem factors : ∀ (i : Fin 4) (j : Fin 2),
    carry 7 (cofactor i j) (other i j)=catalog i ∧ catalog i<256 ∧ other i j<128 ∧
    cofactor i j<2^(coDegree i j+1) ∧ (cofactor i j).testBit (coDegree i j)=true ∧
    0<coDegree i j ∧ coDegree i j<7 := by decide +kernel

theorem co_degree (i : Fin 4) (j : Fin 2) : (form 7 (cofactor i j)).natDegree=coDegree i j := by
  obtain ⟨_,_,_,lo,hit,_,deg⟩ := factors i j
  let d := coDegree i j
  have bound : (form (d+1) (cofactor i j)).natDegree≤d := memD.mp (bits_mem d _)
  have h := HomogeneousWords.pad (n:=d+1) (m:=7) (by omega) lo
  rw [h]
  refine le_antisymm bound (le_natDegree_of_ne_zero ?_)
  change (val (bits (d+1) (cofactor i j))).coeff d≠0
  rw [coeff_bits,if_pos (by omega : d<d+1),hit]; decide

theorem co_nz (i : Fin 4) (j : Fin 2) : form 7 (cofactor i j)≠0 := by
  intro h
  have d := co_degree i j
  rw [h,natDegree_zero] at d
  have pos := (factors i j).2.2.2.2.2.1
  omega

def piece (i : Fin 4) (j : Fin 2) : Divisor := ⟨form 7 (cofactor i j),0,co_nz i j⟩

theorem piece_weight (i : Fin 4) (j : Fin 2) : 0<wt (piece i j) ∧ wt (piece i j)<7 := by
  change 0<(form 7 (cofactor i j)).natDegree+0 ∧ (form 7 (cofactor i j)).natDegree+0<7
  simpa only [co_degree,Nat.add_zero] using (factors i j).2.2.2.2.2

theorem piece_factor (i : Fin 4) (j : Fin 2) {z : Divisor} (hz : modulus i=z.p) : factor (piece i j) z := by
  obtain ⟨eq,sz,ot,_⟩ := factors i j
  have h := HomogeneousWords.product 7 7 (cofactor i j) (other i j) ot
  rw [eq,HomogeneousWords.pad (n:=8) (m:=14) (by decide) sz] at h
  exact ⟨⟨form 7 (other i j),hz.symm.trans h⟩,Nat.zero_le _⟩

set_option maxRecDepth 32768 in
private theorem scalar_cases : ∀ (i : Fin 4) (s : Fin 128),
    (∃ t : Fin 128,prod i s t=1) ∨ (∃ j : Fin 2,prod i s (cofactor i j)=0) := by decide +kernel

/-- A primitive functional on any of the four septic quotients is a unit
multiple of its top-coefficient functional. -/
theorem normalize (i : Fin 4) (f : R i→ₗ[F] F)
    (live : ∀ j : Fin 2,∃ y : R i,f (read i (cofactor i j)*y)≠0) :
    ∃ s t : R i,s*t=1 ∧ ∀ y,f y=top i (s*y) := by
  obtain ⟨s,rep⟩ := represents i f
  rcases scalar_cases i s with ⟨t,h⟩|⟨j,h⟩
  · refine ⟨read i s,read i t,?_,rep⟩
    rw [←SepticWords51.product _ _ _ t.isLt,h,SepticWords51.read_one]
  · obtain ⟨y,ny⟩ := live j
    have low : ∀ (i : Fin 4) (j : Fin 2),cofactor i j<128 := by decide +kernel
    exact (ny (by rw [rep,←mul_assoc,←SepticWords51.product _ _ _ (low i j),h,SepticWords51.read_zero,zero_mul,map_zero])).elim

#print axioms normalize
end
end SepticFrobenius51

import PackingProjectiveRelations

namespace PolynomialRelations
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Packing37 Module LinearMap Polynomial DivisorAmbient
open BlockCapacity NineQuintics RelativeCuts ProjectiveCheckLift ProjectiveRelations ProjectiveRelationDrop
variable {ι : Type} [Fintype ι] (b : ι→Divisor)

def multiply (n : ℕ) {m : ℕ} (t : D m) : D n→ₗ[F] D (n+m) where
  toFun x := ⟨t.val*x.val,memD.mpr (by
    have dt := memD.mp t.property
    have dx := memD.mp x.property
    have prod := natDegree_mul_le (p:=t.val) (q:=x.val); omega)⟩
  map_add' x y := Subtype.ext (mul_add ..)
  map_smul' s x := Subtype.ext (mul_smul_comm ..)

theorem preserves {n m : ℕ} (a : Divisor) (small : wt a≤n) (t : D m) {x : D n}
    (hx : x∈multiples n a) : multiply n t x∈multiples (n+m) a := by
  obtain ⟨p,hp⟩ := hx
  have value : a.p*p.val=x.val := hp
  let q : D (n+m-wt a) := ⟨t.val*p.val,memD.mpr (by
    have dt := memD.mp t.property
    have dp := memD.mp p.property
    have prod := natDegree_mul_le (p:=t.val) (q:=p.val); omega)⟩
  refine ⟨q,?_⟩
  change a.p*(t.val*p.val)=t.val*x.val
  rw [←value]; ring

def atLocal {n m : ℕ} (a : Divisor) (small : wt a≤n) (t : D m) (H : Local (n+m) a) : Local n a :=
  ⟨H.val.comp (multiply n t),((multiples n a).mem_dualAnnihilator _).mpr (fun x hx =>
    ((multiples (n+m) a).mem_dualAnnihilator _).mp H.property _ (preserves a small t hx))⟩

def parameterize {n m : ℕ} (small : ∀ i,wt (b i)≤n) (H : Relations b (n+m)) :
    D m→ₗ[F] Relations b n where
  toFun t := ⟨fun i => atLocal (b i) (small i) t (H.val i), by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    have eq := LinearMap.congr_fun (show sumLocal b (n+m) H.val=0 from H.property) (multiply n t x)
    rw [sum_value] at eq ⊢; exact eq⟩
  map_add' t u := by
    apply Subtype.ext; funext i; apply Subtype.ext; apply LinearMap.ext; intro x
    change (H.val i).val (multiply n (t+u) x)=(H.val i).val (multiply n t x)+(H.val i).val (multiply n u x)
    rw [←map_add]; congr 1; apply Subtype.ext; exact add_mul ..
  map_smul' s t := by
    apply Subtype.ext; funext i; apply Subtype.ext; apply LinearMap.ext; intro x
    change (H.val i).val (multiply n (s • t) x)=s • (H.val i).val (multiply n t x)
    rw [←map_smul]; congr 1; apply Subtype.ext; exact smul_mul_assoc ..

theorem vanishes {n m : ℕ} (small : ∀ i,wt (b i)≤n) (H : Relations b (n+m)) (t : D m) (i : ι)
    (size : wt (b i)≤m) (hit : t∈multiples m (b i)) : (parameterize b small H t).val i=0 := by
  apply Subtype.ext; apply LinearMap.ext; intro x
  apply ((multiples (n+m) (b i)).mem_dualAnnihilator _).mp (H.val i).property
  obtain ⟨p,hp⟩ := hit
  have value : (b i).p*p.val=t.val := hp
  let u : D (n+m-wt (b i)) := ⟨p.val*x.val,memD.mpr (by
    have dp := memD.mp p.property; have dx := memD.mp x.property
    have prod := natDegree_mul_le (p:=p.val) (q:=x.val); omega)⟩
  refine ⟨u,?_⟩
  change (b i).p*(p.val*x.val)=t.val*x.val
  rw [←value,mul_assoc]

#print axioms parameterize
end
end PolynomialRelations

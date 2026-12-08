import HyperplaneFieldShare

namespace HyperplaneFieldShare
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit
variable {k : ℕ} {Q R : Type} [Field Q] [Algebra F Q] [FiniteDimensional F Q]
    [CommRing R] [Algebra F R]
variable (E : V k→ₗ[F] Q) (P : V k→ₗ[F] R) (D : Q→ₗ[F] V k) (L : R→ₗ[F] V k)
    (law : ∀ x y,D (E x*E y)+L (P x*P y)=x*y)

include law in
theorem count [DecidableEq Q] (hyper : finrank F (range E)+1=finrank F Q) (f g : silent L)
    (nf : f≠0) (ng : g≠0) (diff : f≠g) : (Finset.univ.filter fun i => E (unit i)≠0).card≤3 := by
  classical
  have bits (x : F) : x=0 ∨ x=1 := by revert x; decide
  have dim : finrank F (range E).dualAnnihilator=1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq (range E)
    omega
  let sig (i : Fin k) := (f.val (unit i), g.val (unit i))
  have nonzero (i : Fin k) (live : E (unit i)≠0) : sig i≠0 := by
    intro bad
    have zf : f.val (unit i)=0 := congrArg Prod.fst bad
    have zg : g.val (unit i)=0 := congrArg Prod.snd bad
    let u : (range E).dualAnnihilator := ⟨_,blocked E P D L law f i zf⟩
    let v : (range E).dualAnnihilator := ⟨_,blocked E P D L law g i zg⟩
    have eq : u=v := line_eq dim (fun z => active E P D L law f nf i live (congrArg Subtype.val z))
      (fun z => active E P D L law g ng i live (congrArg Subtype.val z))
    apply diff; apply Subtype.ext; apply LinearMap.ext; intro x
    let q := E x*E 1
    have h := LinearMap.congr_fun (congrArg Subtype.val eq) (q/E (unit i))
    change f.val (D (E (unit i)*(q/E (unit i))))=g.val (D (E (unit i)*(q/E (unit i)))) at h
    rw [mul_comm,div_mul_cancel₀ _ live] at h
    simpa using (read E P D L law f x 1).symm.trans (h.trans (read E P D L law g x 1))
  have inj (i j : Fin k) (li : E (unit i)≠0) (lj : E (unit j)≠0) (same : sig i=sig j) : i=j := by
    by_contra ne
    have a : f.val (unit i)=f.val (unit j) := congrArg Prod.fst same
    have b : g.val (unit i)=g.val (unit j) := congrArg Prod.snd same
    have group : E (unit i)=E (unit j) := by
      by_cases fi : f.val (unit i)=0
      · exact same_column E P D L law hyper f nf i j fi (a ▸ fi) li lj
      by_cases gi : g.val (unit i)=0
      · exact same_column E P D L law hyper g ng i j gi (b ▸ gi) li lj
      have nz : f-g≠0 := sub_ne_zero.mpr diff
      have eq : f.val (unit i)-g.val (unit i)=0 := by rw [(bits _).resolve_left fi,(bits _).resolve_left gi,sub_self]
      exact same_column E P D L law hyper (f-g) nz i j eq (by change f.val (unit j)-g.val (unit j)=0; rwa [←a,←b]) li lj
    have collapse (m : silent L) : m.val (unit i)=0 := by
      have xx := read E P D L law m (unit i) (unit i)
      have xy := read E P D L law m (unit i) (unit j)
      rw [←group] at xy
      have ui : unit i*unit i=unit i := by
        funext t; by_cases h : t=i
        · subst t; simp [unit]
        · simp [unit,h,Ne.symm h]
      have uj : unit i*unit j=0 := by
        ext t; by_cases h : t=i
        · subst t; simp [unit,ne,Ne.symm ne]
        · simp [unit,h,Ne.symm h]
      rw [ui] at xx; rw [uj,map_zero] at xy
      exact xx.symm.trans xy
    apply nonzero i li
    exact Prod.ext (collapse f) (collapse g)
  let S := Finset.univ.filter fun i => E (unit i)≠0
  have card : S.card=(S.image sig).card := (Finset.card_image_of_injOn (by
    intro i hi j hj eq; exact inj i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 eq)).symm
  have sub : S.image sig ⊆ Finset.univ.erase (0 : F×F) := by
    rintro _ hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨nonzero i (Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩
  have total : (Finset.univ.erase (0 : F×F)).card=3 := by decide
  exact card.le.trans ((Finset.card_le_card sub).trans total.le)
#print axioms count
end
end HyperplaneFieldShare

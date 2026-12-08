import SexticPair50

namespace SexticSingular50
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable {a : ℕ} (small : a=1 ∨ a=2) (p : FiveEvidence50.Data K H W a 3)

private theorem first_zero {U : Submodule F (K×H)} (h : OnlySecond U) : first U=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.mem_bot F).mpr (h x hx)

include small in
theorem singular_side {i r : Fin 3} (ne : i≠r) (reg : Regular (p.T r)) (sing : ¬Regular (p.T i))
    (live : p.T i≠⊥) :
    p.fee i≤1 ∧ finrank F (second (p.T i))=2 ∧ finrank F (second (rest p.T i))=2 := by
  let U := p.T i
  let V := rest p.T i
  have rv : Regular V := reg_mono (other p.T ne.symm) reg
  have cross := part_cross p.T p.D p.M p.cross i
  have bounds := regular_bounds U V p.D p.M cross rv
  have dk := p.dk
  have dh := p.dh
  rcases axes U sing with fst|snd
  · obtain ⟨x,hx,nz,z⟩ := zero_or_first U fst live
    have upper := singular U V p.D p.M cross hx nz z
    have eq : second U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (fst x hx))
    rw [eq,finrank_bot] at bounds
    have hi : a<finrank F (first U)+finrank F (first V) := p.firstHigh.trans_le (size_first p.T i)
    have mono : finrank F (first U)≤finrank F U := Submodule.finrank_map_le _ _
    omega
  · obtain ⟨x,hx,nz,z⟩ := zero_or_second U snd live
    have upper := singular_snd U V p.D p.M cross hx nz z
    rw [first_zero snd,finrank_bot] at bounds
    have hi : 3<finrank F (second U)+finrank F (second V) := p.secondHigh.trans_le (size_second p.T i)
    have mono : finrank F (second U)≤finrank F U := Submodule.finrank_map_le _ _
    have du : finrank F (second U)=2 := by omega
    have dv : finrank F (second V)=2 := by omega
    obtain ⟨t,tn,line⟩ := QuadraticAxis50.plane (second U) (second V) (ker p.M) du dv (by omega) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      simpa [snd x hx] using cross x hx y hy)
    exact ⟨p.line i snd t tn (fun x hx => line _ ⟨x,hx,rfl⟩),du,dv⟩

include small in
theorem at_most_one {i j r : Fin 3} (ij : i≠j) (ir : i≠r) (jr : j≠r) (reg : Regular (p.T r))
    (si : ¬Regular (p.T i)) (sj : ¬Regular (p.T j)) (li : p.T i≠⊥) (lj : p.T j≠⊥) : False := by
  obtain ⟨_,di,ei⟩ := singular_side small p ir reg si li
  obtain ⟨_,dj,ej⟩ := singular_side small p jr reg sj lj
  have inc {u v : Fin 3} (ne : u≠v) : second (p.T u)≤second (rest p.T v) :=
    Submodule.map_mono (other p.T ne)
  have eq := Submodule.eq_of_le_of_finrank_eq (inc ij) (di.trans ej.symm)
  have u : second (p.T r)≤second (p.T i) := eq ▸ inc jr.symm
  have v := inc ir.symm
  have pos : 0<finrank F (second (p.T r)) := by
    apply Submodule.one_le_finrank_iff.mpr
    obtain ⟨x,hx,_,nz⟩ := reg
    intro h
    exact nz ((Submodule.mem_bot F).mp (h ▸ (show x.2∈second (p.T r) from ⟨x,hx,rfl⟩)))
  have lo := Submodule.finrank_mono (le_inf u v)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (second (p.T i)) (second (rest p.T i))
  have hi := p.secondHigh
  rw [←partition p.T i] at hi
  change 3<finrank F (((p.T i)⊔rest p.T i : Submodule F (K×H)).map (LinearMap.snd F K H)) at hi
  rw [Submodule.map_sup] at hi
  change 3<finrank F (second (p.T i)⊔second (rest p.T i) : Submodule F H) at hi
  omega

include small in
theorem all_axes (sing : ∀ i,¬Regular (p.T i)) : False := by
  classical
  have dk := p.dk
  have dh := p.dh
  have firstPair (i j : Fin 3) (ne : i≠j) (ui : OnlyFirst (p.T i)) (uj : OnlyFirst (p.T j)) :
      p.fee i+p.fee j≤a := by
    have ri := p.rank i; have rj := p.rank j
    by_cases zi : p.T i=⊥
    · rw [zi,finrank_bot] at ri; have := (p.axis j).1 uj; omega
    by_cases zj : p.T j=⊥
    · rw [zj,finrank_bot] at rj; have := (p.axis i).1 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_first (p.T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_first (p.T j) uj zj
    have bi := singular _ _ p.D p.M (p.cross j i ne.symm) hy ny zy
    have bj := singular _ _ p.D p.M (p.cross i j ne) hx nx zx
    rw [SingularImagePrices.first_eq ui] at bi; rw [SingularImagePrices.first_eq uj] at bj; omega
  have secondPair (i j : Fin 3) (ne : i≠j) (ui : OnlySecond (p.T i)) (uj : OnlySecond (p.T j)) :
      p.fee i+p.fee j≤4 := by
    have ri := p.rank i; have rj := p.rank j
    by_cases zi : p.T i=⊥
    · rw [zi,finrank_bot] at ri; have := (p.axis j).2 uj; omega
    by_cases zj : p.T j=⊥
    · rw [zj,finrank_bot] at rj; have := (p.axis i).2 ui; omega
    obtain ⟨x,hx,nx,zx⟩ := zero_or_second (p.T i) ui zi
    obtain ⟨y,hy,ny,zy⟩ := zero_or_second (p.T j) uj zj
    have bi := singular_snd _ _ p.D p.M (p.cross j i ne.symm) hy ny zy
    have bj := singular_snd _ _ p.D p.M (p.cross i j ne) hx nx zx
    rw [SingularImagePrices.second_eq ui] at bi; rw [SingularImagePrices.second_eq uj] at bj; omega
  have total := p.total
  rw [Fin.sum_univ_three] at total
  have a0 := p.axis 0; have a1 := p.axis 1; have a2 := p.axis 2
  have p01 := firstPair 0 1 (by decide); have p02 := firstPair 0 2 (by decide); have p12 := firstPair 1 2 (by decide)
  have q01 := secondPair 0 1 (by decide); have q02 := secondPair 0 2 (by decide); have q12 := secondPair 1 2 (by decide)
  rcases axes (p.T 0) (sing 0) with h0|h0 <;> rcases axes (p.T 1) (sing 1) with h1|h1 <;>
    rcases axes (p.T 2) (sing 2) with h2|h2
  · have := p01 h0 h1; have := p02 h0 h2; have := p12 h1 h2; omega
  · have := p01 h0 h1; have := a2.2 h2; omega
  · have := p02 h0 h2; have := a1.2 h1; omega
  · have := q12 h1 h2; have := a0.1 h0; omega
  · have := p12 h1 h2; have := a0.2 h0; omega
  · have := q02 h0 h2; have := a1.1 h1; omega
  · have := q01 h0 h1; have := a2.1 h2; omega
  · have h := p.firstHigh
    change a<finrank F (((p.T 0⊔p.T 1)⊔p.T 2 : Submodule F (K×H)).map (LinearMap.fst F K H)) at h
    rw [Submodule.map_sup,Submodule.map_sup,show (p.T 0).map (LinearMap.fst F K H)=⊥ from first_zero h0,
      show (p.T 1).map (LinearMap.fst F K H)=⊥ from first_zero h1,
      show (p.T 2).map (LinearMap.fst F K H)=⊥ from first_zero h2,sup_idem,sup_idem,finrank_bot] at h
    omega


#print axioms all_axes
end
end SexticSingular50

import StrongEvidence51
import SexticSingular50

namespace SexticAxes51
noncomputable section
open Module LinearMap OddAlgebraRelations TwoAxisRanks TwoAxisPartitions ThreeImagePartitions
variable {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
variable (p : StrongEvidence51.Strong K H W 3 3)

theorem constrained {i r : Fin 3} (ne : i≠r) (reg : Regular (p.T r)) (sing : ¬Regular (p.T i)) (live : p.T i≠⊥) :
    p.fee i≤1 ∧ ((finrank F (first (p.T i))=2 ∧ finrank F (first (rest p.T i))=2) ∨
      (finrank F (second (p.T i))=2 ∧ finrank F (second (rest p.T i))=2)) := by
  let U := p.T i
  let V := rest p.T i
  have rv : Regular V := reg_mono (other p.T ne.symm) reg
  have cr := part_cross p.T p.D p.M p.cross i
  have bounds := regular_bounds U V p.D p.M cr rv
  have dk := p.dk; have dh := p.dh
  rcases axes U sing with fst|snd
  · obtain ⟨x,hx,nx,z⟩ := zero_or_first U fst live
    have upper := singular U V p.D p.M cr hx nx z
    have eq : second U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (fst x hx))
    rw [eq,finrank_bot] at bounds
    have hi : 3<finrank F (first U)+finrank F (first V) := p.firstHigh.trans_le (size_first p.T i)
    have fs := SingularImagePrices.first_eq fst
    have du : finrank F (first U)=2 := by omega
    have dv : finrank F (first V)=2 := by omega
    obtain ⟨u,un,line⟩ := QuadraticAxis50.plane (first U) (first V) (ker p.D) du dv (by omega) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa [fst x hx] using cr x hx y hy)
    exact ⟨p.firstLine i fst u un (fun x hx => line _ ⟨x,hx,rfl⟩),Or.inl ⟨du,dv⟩⟩
  · obtain ⟨x,hx,nx,z⟩ := zero_or_second U snd live
    have upper := singular_snd U V p.D p.M cr hx nx z
    have eq : first U=⊥ := eq_bot_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_bot F).mpr (snd x hx))
    rw [eq,finrank_bot] at bounds
    have hi : 3<finrank F (second U)+finrank F (second V) := p.secondHigh.trans_le (size_second p.T i)
    have fs := SingularImagePrices.second_eq snd
    have du : finrank F (second U)=2 := by omega
    have dv : finrank F (second V)=2 := by omega
    obtain ⟨u,un,line⟩ := QuadraticAxis50.plane (second U) (second V) (ker p.M) du dv (by omega) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simpa [snd x hx] using cr x hx y hy)
    exact ⟨p.line i snd u un (fun x hx => line _ ⟨x,hx,rfl⟩),Or.inr ⟨du,dv⟩⟩

private theorem same_axis {B : Type} [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    (f : K×H→ₗ[F] B) {i j r : Fin 3} (ij : i≠j) (ir : i≠r) (jr : j≠r)
    (di : finrank F ((p.T i).map f)=2) (ei : finrank F ((rest p.T i).map f)=2)
    (ej : finrank F ((rest p.T j).map f)=2)
    (positive : 0<finrank F ((p.T r).map f)) (high : 3<finrank F ((all p.T).map f)) : False := by
  have inc {u v : Fin 3} (ne : u≠v) : (p.T u).map f≤(rest p.T v).map f := Submodule.map_mono (other p.T ne)
  have eq := Submodule.eq_of_le_of_finrank_eq (inc ij) (di.trans ej.symm)
  have u : (p.T r).map f≤(p.T i).map f := eq ▸ inc jr.symm
  have lo := Submodule.finrank_mono (le_inf u (inc ir.symm))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq ((p.T i).map f) ((rest p.T i).map f)
  rw [←partition p.T i,Submodule.map_sup] at high
  omega

private theorem joint_size (T : Submodule F (K×H)) : finrank F T≤finrank F (first T)+finrank F (second T) := by
  let f := (((LinearMap.fst F K H).comp T.subtype).codRestrict (first T) (fun x => ⟨x.val,x.property,rfl⟩)).prod
    (((LinearMap.snd F K H).comp T.subtype).codRestrict (second T) (fun x => ⟨x.val,x.property,rfl⟩))
  have inj : Function.Injective f := fun x y h => Subtype.ext (Prod.ext
    (congrArg (fun z : first T×second T => z.1.val) h) (congrArg (fun z : first T×second T => z.2.val) h))
  simpa only [finrank_prod] using finrank_le_finrank_of_injective inj

theorem two_singular {i j r : Fin 3} (ij : i≠j) (ir : i≠r) (jr : j≠r) (reg : Regular (p.T r))
    (si : ¬Regular (p.T i)) (sj : ¬Regular (p.T j)) (li : p.T i≠⊥) (lj : p.T j≠⊥) : p.fee r≤4 := by
  obtain ⟨_,oi⟩ := constrained p ir reg si li
  obtain ⟨_,oj⟩ := constrained p jr reg sj lj
  obtain ⟨x,hx,nx,ny⟩ := reg
  have pos (U : Submodule F (K×H)) {B : Type} [AddCommGroup B] [Module F B] [FiniteDimensional F B]
      (f : K×H→ₗ[F] B) (mem : x∈U) (nz : f x≠0) : 0<finrank F (U.map f) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h; exact nz ((Submodule.mem_bot F).mp (h ▸ (show f x∈U.map f from ⟨x,mem,rfl⟩)))
  have lim := joint_size (p.T r)
  have fee := p.rank r
  have fk (j : Fin 3) (rj : r≠j) : finrank F (first (p.T r))≤finrank F (first (rest p.T j)) :=
    Submodule.finrank_mono (Submodule.map_mono (other p.T rj))
  have fh (j : Fin 3) (rj : r≠j) : finrank F (second (p.T r))≤finrank F (second (rest p.T j)) :=
    Submodule.finrank_mono (Submodule.map_mono (other p.T rj))
  rcases oi with ⟨di,ei⟩|⟨di,ei⟩ <;> rcases oj with ⟨dj,ej⟩|⟨dj,ej⟩
  · exact (same_axis p (LinearMap.fst F K H) ij ir jr di ei ej (pos _ _ hx nx) p.firstHigh).elim
  · have := fk i ir.symm; have := fh j jr.symm; omega
  · have := fh i ir.symm; have := fk j jr.symm; omega
  · exact (same_axis p (LinearMap.snd F K H) ij ir jr di ei ej (pos _ _ hx ny) p.secondHigh).elim

#print axioms two_singular
end
end SexticAxes51

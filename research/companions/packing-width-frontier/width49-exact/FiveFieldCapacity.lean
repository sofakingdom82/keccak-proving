import RegularImagePrices
import FiveSepticColumns
import GroupSepticPrices

namespace FiveFieldCapacity
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FiveSepticColumns
open TwoAxisRanks TwoAxisPartitions
open IsolatedSeptic (I)
variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]

/-- An even field of degree two or four, a quartic and three septic fields
cannot support the critical packing one channel above their group bound. -/
theorem exclude {a k : ℕ} (small : a=1 ∨ a=2) (dk : finrank F (K (.inl 0))=2*a)
    (dh : finrank F (K (.inl 1))=4) (seven : ∀ j,finrank F (K (.inr j))=7)
    (size : k=a+13) : ¬PackA k ((i : I)→K i) := by
  classical
  rintro ⟨U,B,law⟩
  let A := even U 0
  let C := even U 1
  let P := odd U
  let D := evenRead B 0
  let M := evenRead B 1
  let L := oddRead B
  let E := A.prod C
  let N := D.coprod M
  have works (x y : V k) : D (A x*A y)+M (C x*C y)+L (P x*P y)=x*y := recover U B law x y
  have combined (x y : V k) : N (E x*E y)+L (P x*P y)=x*y := works x y
  obtain ⟨pick,only⟩ := assign U B law dk (b:=2) dh small (Or.inr rfl) seven (by omega)
  let T := AlgebraGroupImages.image E pick
  let fee := GroupSepticPrices.fee pick
  have sep (i j : Fin 3) (ne : i≠j) (x) (hx : x∈T i) (y) (hy : y∈T j) :
      D (x.1*y.1)+M (x.2*y.2)=0 := AlgebraGroupImages.cross E P N L combined pick only ne hx hy
  have rk (i : Fin 3) : fee i≤finrank F (T i) := by
    have h := AlgebraGroupImages.price E P N L combined pick only i 3 (FiveSepticCaps.single seven i)
    change finrank F (AlgebraGroupImages.group pick i)-3≤finrank F (AlgebraGroupImages.image E pick i)
    omega
  have ax (i : Fin 3) : (OnlyFirst (T i) → fee i≤a) ∧ (OnlySecond (T i) → fee i≤2) :=
    GroupSepticPrices.axis P L pick only A C D M works i dk (b:=2) dh (seven i)
  have dprod : finrank F (K (.inl 0)×K (.inl 1))=2*(a+2) := by rw [finrank_prod,dk,dh]; omega
  have cap (i : Fin 3) : fee i≤a+2 := by
    obtain ⟨u,hu⟩ := EvenDegreeScalar.field_root _ dk
    obtain ⟨v,hv⟩ := EvenDegreeScalar.field_root (K (.inl 1)) (s:=2) dh
    exact GroupSepticPrices.cap E P N L combined pick only i dprod ⟨(u,v),Prod.ext hu hv⟩ (seven i)
  have total := GroupSepticPrices.covers pick
  change k≤9+∑ i,fee i at total
  have kbd := FactorRankBounds.bounds A (C.prod P) D (M.coprod L) (n:=12)
    (fun x y => by change D _+(M _+L _)=_; rw [←add_assoc]; exact works x y) (FiveSepticCaps.four_cap seven 1 (d:=2) dh (Or.inr rfl))
  have hbd := FactorRankBounds.bounds C (A.prod P) M (D.coprod L) (n:=a+10)
    (fun x y => by change M _+(D _+L _)=_; rw [add_left_comm,←add_assoc]; exact works x y)
    (FiveSepticCaps.four_cap seven 0 dk small)
  have rd := D.finrank_range_add_finrank_ker
  have rm := M.finrank_range_add_finrank_ker
  rw [dk] at rd; rw [dh] at rm
  by_cases reg : ∃ i,Regular (T i)
  · have big := FactorRankBounds.bounds E P N L combined (FiveSepticCaps.triple seven)
    have rn := N.finrank_range_add_finrank_ker
    rw [dprod] at rn
    have sub : range E≤ThreeImagePartitions.all T := AlgebraGroupImages.spans E pick
    have firstSub : range A≤first (ThreeImagePartitions.all T) := by
      have h := Submodule.map_mono (f:=LinearMap.fst F _ _) sub
      rw [←range_comp] at h; exact h
    have secondSub : range C≤second (ThreeImagePartitions.all T) := by
      have h := Submodule.map_mono (f:=LinearMap.snd F _ _) sub
      rw [←range_comp] at h; exact h
    have rt := Submodule.finrank_mono sub
    have ra := Submodule.finrank_mono firstSub
    have rc := Submodule.finrank_mono secondSub
    have result := RegularImagePrices.bound T D M sep small dh (by omega) (by omega) (by change finrank F (ker N)≤_; omega)
      (by omega) (by omega) (by omega) fee rk cap reg
    omega
  · have result := SingularImagePrices.bound T D M sep (a:=a) (b:=2) (by omega) (by decide)
      (by omega) (by omega) fee rk ax (fun i h => reg ⟨i,h⟩)
    omega

#print axioms exclude
end
end FiveFieldCapacity

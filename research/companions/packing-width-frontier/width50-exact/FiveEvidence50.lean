import FiveOddColumns50
import GroupProjectionRank
import QuadraticAxis50
import RegularImagePrices

namespace FiveEvidence50
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FiveSepticColumns
open TwoAxisRanks TwoAxisPartitions
open IsolatedSeptic (I)

structure Data (K H W : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W] (a b : ℕ) where
  T : Fin 3→Submodule F (K×H)
  D : K→ₗ[F] W
  M : H→ₗ[F] W
  fee : Fin 3→ℕ
  cross : ∀ i j : Fin 3,i≠j → ∀ x∈T i,∀ y∈T j,D (x.1*y.1)+M (x.2*y.2)=0
  dk : finrank F (ker D)<a
  dh : finrank F (ker M)<b
  thin : finrank F (ker (D.coprod M))≤a+b-1
  joint : a+b+2≤finrank F (ThreeImagePartitions.all T)
  firstHigh : a<finrank F (first (ThreeImagePartitions.all T))
  secondHigh : b<finrank F (second (ThreeImagePartitions.all T))
  rank : ∀ i,fee i≤finrank F (T i)
  axis : ∀ i,(OnlyFirst (T i) → fee i≤a) ∧ (OnlySecond (T i) → fee i≤b)
  cap : ∀ i,fee i≤a+b
  line : ∀ i,OnlySecond (T i) → ∀ h : H,h≠0 → (∀ x∈T i,h⁻¹*x.2∈QuadraticAxis50.quadratic H) → fee i≤1
  total : a+b+2≤∑ i,fee i

variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
theorem necessary {a b k : ℕ} (small : a=1 ∨ a=2) (other : b=2 ∨ b=3)
    (dk : finrank F (K (.inl 0))=2*a) (dh : finrank F (K (.inl 1))=2*b)
    (g : Fin 3→ℕ) (degrees : ∀ j,finrank F (K (.inr j))=2*g j+1) (opt : ∀ j,g j=3 ∨ g j=4)
    (size : k=a+b+(∑ j,g j)+2) (pack : PackA k ((i : I)→K i)) :
    Nonempty (Data (K (.inl 0)) (K (.inl 1)) (V k) a b) := by
  classical
  obtain ⟨U,B,law⟩ := pack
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
  obtain ⟨pick,only⟩ := FiveOddColumns50.assign U B law dk dh (by omega) (by omega) g degrees opt size
  let T := AlgebraGroupImages.image E pick
  let fee := OddGroupPrices50.fee pick g
  have sep (i j : Fin 3) (ne : i≠j) (x) (hx : x∈T i) (y) (hy : y∈T j) :
      D (x.1*y.1)+M (x.2*y.2)=0 := AlgebraGroupImages.cross E P N L combined pick only ne hx hy
  have rk (i : Fin 3) : fee i≤finrank F (T i) := by
    have h := AlgebraGroupImages.price E P N L combined pick only i (g i) (OddCaps50.single (degrees i) (by have := opt i; omega))
    change finrank F (AlgebraGroupImages.group pick i)-g i≤finrank F (AlgebraGroupImages.image E pick i)
    omega
  have ax (i : Fin 3) : (OnlyFirst (T i) → fee i≤a) ∧ (OnlySecond (T i) → fee i≤b) :=
    OddGroupPrices50.axis P L pick only g A C D M works i dk dh (degrees i) (opt i)
  have dprod : finrank F (K (.inl 0)×K (.inl 1))=2*(a+b) := by rw [finrank_prod,dk,dh]; omega
  have cap (i : Fin 3) : fee i≤a+b := by
    obtain ⟨u,hu⟩ := EvenDegreeScalar.field_root _ dk
    obtain ⟨v,hv⟩ := EvenDegreeScalar.field_root (K (.inl 1)) (s:=b) dh
    exact OddGroupPrices50.cap E P N L combined pick only g i dprod ⟨(u,v),Prod.ext hu hv⟩ (degrees i) (opt i)
  have total := OddGroupPrices50.covers pick g
  change k≤(∑ j,g j)+∑ i,fee i at total
  have cb := OddCaps50.four_cap g degrees opt 1 dh (by omega)
  have ca := OddCaps50.four_cap g degrees opt 0 dk (by omega)
  have kbd := FactorRankBounds.bounds A (C.prod P) D (M.coprod L) (n:=(∑ j,g j)+b+1)
    (fun x y => by change D _+(M _+L _)=_; rw [←add_assoc]; exact works x y)
    (by rwa [show (∑ j,g j)+b+1+1=(∑ j,g j)+b+2 by omega])
  have hbd := FactorRankBounds.bounds C (A.prod P) M (D.coprod L) (n:=(∑ j,g j)+a+1)
    (fun x y => by change M _+(D _+L _)=_; rw [add_left_comm,←add_assoc]; exact works x y)
    (by rwa [show (∑ j,g j)+a+1+1=(∑ j,g j)+a+2 by omega])
  have rd := D.finrank_range_add_finrank_ker
  have rm := M.finrank_range_add_finrank_ker
  rw [dk] at rd; rw [dh] at rm
  have big := FactorRankBounds.bounds E P N L combined (n:=(∑ j,g j)+1)
    (by rw [show (∑ j,g j)+1+1=(∑ j,g j)+2 by omega]; exact OddCaps50.triple g degrees opt)
  have extra := GroupProjectionRank.bound E P N L combined pick only g (fun j => OddCaps50.single (degrees j) (by have := opt j; omega))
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
  exact ⟨⟨T,D,M,fee,sep,by omega,by omega,by change finrank F (ker N)≤_; omega,
    by omega,by omega,by omega,rk,ax,cap,
    fun j => QuadraticAxis50.price A C P D M L works dh pick only g j (degrees j) (opt j),by omega⟩⟩

theorem quartic {K H W : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W]
    {a : ℕ} (small : a=1 ∨ a=2) (deg : finrank F H=4) (p : Data K H W a 2) : False := by
  have total := p.total
  by_cases live : ∃ i,Regular (p.T i)
  · have thin := p.thin
    have joint := p.joint
    have lim := RegularImagePrices.bound p.T p.D p.M p.cross small deg p.dk p.dh (by omega)
      (by omega) p.firstHigh p.secondHigh p.fee p.rank p.cap live
    omega
  · have lim := SingularImagePrices.bound p.T p.D p.M p.cross (a:=a) (b:=2) (by omega) (by decide)
      p.dk p.dh p.fee p.rank p.axis (fun i h => live ⟨i,h⟩)
    omega

#print axioms necessary
#print axioms quartic
end
end FiveEvidence50

import ScaledPrices51
import FiveOddColumns51
import GroupProjectionRank
import QuadraticAxis51
import RegularImagePrices

namespace StrongEvidence51
noncomputable section
open Module LinearMap OddAlgebraRelations LocalAlgebraSplit FiveSepticColumns
open TwoAxisRanks TwoAxisPartitions
open IsolatedSeptic (I)

open FiveEvidence50 (Data)

/-- Group prices when the two shared coordinates restrict to a single
scaled four-dimensional algebra, or only its first quadratic plane. -/
structure Strong (K H W : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    [Field H] [Algebra F H] [FiniteDimensional F H] [AddCommGroup W] [Module F W] (a b : ℕ)
    extends Data K H W a b where
  scaled : ∀ i (S : Subalgebra F (K×H)),finrank F S=4 → (∃ t : S,t*t+t+1=0) → ∀ u : (K×H)ˣ,
    (∀ x∈T i,(↑u⁻¹:K×H)*x∈S) → fee i≤2
  firstLine : ∀ i,OnlyFirst (T i) → ∀ u : K,u≠0 →
    (∀ x∈T i,u⁻¹*x.1∈QuadraticAxis50.quadratic K) → fee i≤1

variable {K : I→Type} [∀ j,Field (K j)] [∀ j,Algebra F (K j)] [∀ j,FiniteDimensional F (K j)]
theorem necessary {a b k : ℕ} (small : 1≤a ∧ a≤4) (other : 1≤b ∧ b≤4)
    (dk : finrank F (K (.inl 0))=2*a) (dh : finrank F (K (.inl 1))=2*b)
    (g : Fin 3→ℕ) (degrees : ∀ j,finrank F (K (.inr j))=2*g j+1) (opt : ∀ j,g j=3 ∨ g j=4 ∨ g j=5)
    (size : k=a+b+(∑ j,g j)+2) (pack : PackA k ((i : I)→K i)) :
    Nonempty (Strong (K (.inl 0)) (K (.inl 1)) (V k) a b) := by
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
  obtain ⟨pick,only⟩ := FiveOddColumns51.assign U B law dk dh (by omega) (by omega) g degrees opt size
  let T := AlgebraGroupImages.image E pick
  let fee := OddGroupPrices51.fee pick g
  have sep (i j : Fin 3) (ne : i≠j) (x) (hx : x∈T i) (y) (hy : y∈T j) :
      D (x.1*y.1)+M (x.2*y.2)=0 := AlgebraGroupImages.cross E P N L combined pick only ne hx hy
  have rk (i : Fin 3) : fee i≤finrank F (T i) := by
    have h := AlgebraGroupImages.price E P N L combined pick only i (g i) (OddCaps51.single (degrees i) (by have := opt i; omega))
    change finrank F (AlgebraGroupImages.group pick i)-g i≤finrank F (AlgebraGroupImages.image E pick i)
    omega
  have ax (i : Fin 3) : (OnlyFirst (T i) → fee i≤a) ∧ (OnlySecond (T i) → fee i≤b) :=
    OddGroupPrices51.axis P L pick only g A C D M works i dk dh (degrees i) (opt i)
  have dprod : finrank F (K (.inl 0)×K (.inl 1))=2*(a+b) := by rw [finrank_prod,dk,dh]; omega
  have cap (i : Fin 3) : fee i≤a+b := by
    obtain ⟨u,hu⟩ := EvenDegreeScalar.field_root _ dk
    obtain ⟨v,hv⟩ := EvenDegreeScalar.field_root (K (.inl 1)) (s:=b) dh
    exact OddGroupPrices51.cap E P N L combined pick only g i dprod ⟨(u,v),Prod.ext hu hv⟩ (degrees i) (opt i)
  have total := OddGroupPrices51.covers pick g
  change k≤(∑ j,g j)+∑ i,fee i at total
  have cb := OddCaps51.four_cap g degrees opt 1 dh (by omega)
  have ca := OddCaps51.four_cap g degrees opt 0 dk (by omega)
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
    (by rw [show (∑ j,g j)+1+1=(∑ j,g j)+2 by omega]; exact OddCaps51.triple g degrees opt)
  have extra := GroupProjectionRank.bound E P N L combined pick only g (fun j => OddCaps51.single (degrees j) (by have := opt j; omega))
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
  refine ⟨⟨⟨T,D,M,fee,sep,by omega,by omega,by change finrank F (ker N)≤_; omega,
    by omega,by omega,by omega,rk,ax,cap,
    fun j => QuadraticAxis51.price A C P D M L works dh pick only g j (degrees j) (opt j),by omega⟩,?_,?_⟩⟩
  · intro j S dim root u inside
    exact ScaledPrices51.bound E P N L combined pick only g j (degrees j) (opt j) S dim root u inside
  · intro j silent u un line
    apply QuadraticAxis51.price C A P M D L (fun x y => by rw [add_comm (M _) (D _)]; exact works x y)
      dk pick only g j (degrees j) (opt j) _ u un
    · rintro _ ⟨x,hx,rfl⟩; exact line _ ⟨x,hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩; exact silent _ ⟨x,hx,rfl⟩

#print axioms necessary
end
end StrongEvidence51

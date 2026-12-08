import SlotCases51Part26
import SlotCases51Part13
import SlotCases51Part7
import SlotCases51Part2
import SlotCases51Part1
import PossiblePlanes51
import AvailableSites51
namespace SlotFilter51
open FrontierPlane51 (key)
open ProfileReduction51 (retained)
open PossiblePlanes51 (param Found)
open PlaneOccupancy51 (large)
open CountProfiles (total)

private theorem row1 {a b c : Nat} (ha : a<128) (hb : b<128) (hc : c<128)
    (listed : FrontierPlane51.p5_0_4_2 a b c=true)
    (fit : AvailableSites51.Fits 5 a b c 0 4 2) :
    PlaneWords50.fivePlane a b c=true := by
  simp only [FrontierPlane51.p5_0_4_2,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=10 ∧ c=35 := by omega
    exact (omit1_6_10_35 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=10 ∧ c=49 := by omega
    exact (omit1_6_10_49 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=18 ∧ c=41 := by omega
    decide +kernel
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=24 ∧ c=35 := by omega
    exact (omit1_6_24_35 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=24 ∧ c=41 := by omega
    exact (omit1_6_24_41 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=18 ∧ c=37 := by omega
    decide +kernel
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=20 ∧ c=35 := by omega
    exact (omit1_10_20_35 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=20 ∧ c=37 := by omega
    exact (omit1_10_20_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=18 ∧ c=37 := by omega
    decide +kernel
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=20 ∧ c=35 := by omega
    exact (omit1_12_20_35 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=20 ∧ c=37 := by omega
    exact (omit1_12_20_37 fit).elim
private theorem row2 {a b c : Nat} (ha : a<128) (hb : b<128) (hc : c<128)
    (listed : FrontierPlane51.p5_0_4_1 a b c=true)
    (fit : AvailableSites51.Fits 5 a b c 0 4 1) :
    False := by
  simp only [FrontierPlane51.p5_0_4_1,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with eq|eq|eq
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=18 ∧ c=41 := by omega
    exact (omit2_6_18_41 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=18 ∧ c=37 := by omega
    exact (omit2_10_18_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=18 ∧ c=37 := by omega
    exact (omit2_12_18_37 fit).elim
private theorem row7 {a b c : Nat} (ha : a<128) (hb : b<128) (hc : c<128)
    (listed : FrontierPlane51.p6_0_6_1 a b c=true)
    (fit : AvailableSites51.Fits 6 a b c 0 6 1) :
    False := by
  simp only [FrontierPlane51.p6_0_6_1,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=36 ∧ c=94 := by omega
    exact (omit7_1_36_94 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=40 ∧ c=70 := by omega
    exact (omit7_1_40_70 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=54 ∧ c=76 := by omega
    exact (omit7_1_54_76 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=60 ∧ c=82 := by omega
    exact (omit7_1_60_82 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=41 ∧ c=89 := by omega
    exact (omit7_6_41_89 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=6 ∧ b=59 ∧ c=74 := by omega
    exact (omit7_6_59_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=7 ∧ b=34 ∧ c=89 := by omega
    exact (omit7_7_34_89 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=7 ∧ b=48 ∧ c=74 := by omega
    exact (omit7_7_48_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=35 ∧ c=71 := by omega
    exact (omit7_10_35_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=37 ∧ c=83 := by omega
    exact (omit7_10_37_83 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=49 ∧ c=64 := by omega
    exact (omit7_10_49_64 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=10 ∧ b=55 ∧ c=70 := by omega
    exact (omit7_10_55_70 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=35 ∧ c=85 := by omega
    exact (omit7_12_35_85 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=37 ∧ c=83 := by omega
    exact (omit7_12_37_83 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=49 ∧ c=82 := by omega
    exact (omit7_12_49_82 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=12 ∧ b=55 ∧ c=70 := by omega
    exact (omit7_12_55_70 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=41 ∧ c=71 := by omega
    exact (omit7_18_41_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=47 ∧ c=64 := by omega
    exact (omit7_18_47_64 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=19 ∧ b=40 ∧ c=74 := by omega
    exact (omit7_19_40_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=19 ∧ b=47 ∧ c=74 := by omega
    exact (omit7_19_47_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=24 ∧ b=37 ∧ c=70 := by omega
    exact (omit7_24_37_70 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=24 ∧ b=41 ∧ c=71 := by omega
    exact (omit7_24_41_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=24 ∧ b=47 ∧ c=74 := by omega
    exact (omit7_24_47_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=24 ∧ b=47 ∧ c=77 := by omega
    exact (omit7_24_47_77 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=25 ∧ b=37 ∧ c=71 := by omega
    exact (omit7_25_37_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=25 ∧ b=40 ∧ c=71 := by omega
    exact (omit7_25_40_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=25 ∧ b=41 ∧ c=71 := by omega
    exact (omit7_25_41_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=25 ∧ b=47 ∧ c=64 := by omega
    exact (omit7_25_47_64 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=30 ∧ b=35 ∧ c=76 := by omega
    exact (omit7_30_35_76 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=30 ∧ b=37 ∧ c=64 := by omega
    exact (omit7_30_37_64 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=30 ∧ b=37 ∧ c=71 := by omega
    exact (omit7_30_37_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=30 ∧ b=41 ∧ c=77 := by omega
    exact (omit7_30_41_77 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=31 ∧ b=34 ∧ c=77 := by omega
    exact (omit7_31_34_77 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=31 ∧ b=35 ∧ c=77 := by omega
    exact (omit7_31_35_77 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=31 ∧ b=36 ∧ c=74 := by omega
    exact (omit7_31_36_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=31 ∧ b=40 ∧ c=77 := by omega
    exact (omit7_31_40_77 fit).elim
private theorem row13 {a b c : Nat} (ha : a<128) (hb : b<128) (hc : c<128)
    (listed : FrontierPlane51.p5_1_3_3 a b c=true)
    (fit : AvailableSites51.Fits 5 a b c 1 3 3) :
    False := by
  simp only [FrontierPlane51.p5_1_3_3,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=18 ∧ c=36 := by omega
    exact (omit13_1_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=2 ∧ b=4 ∧ c=41 := by omega
    exact (omit13_2_4_41 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=2 ∧ b=4 ∧ c=57 := by omega
    exact (omit13_2_4_57 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=3 ∧ b=5 ∧ c=41 := by omega
    exact (omit13_3_5_41 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=3 ∧ b=5 ∧ c=56 := by omega
    exact (omit13_3_5_56 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=7 ∧ b=24 ∧ c=40 := by omega
    exact (omit13_7_24_40 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=7 ∧ b=25 ∧ c=34 := by omega
    exact (omit13_7_25_34 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=8 ∧ b=16 ∧ c=37 := by omega
    exact (omit13_8_16_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=8 ∧ b=16 ∧ c=39 := by omega
    exact (omit13_8_16_39 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=9 ∧ b=18 ∧ c=32 := by omega
    exact (omit13_9_18_32 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=9 ∧ b=18 ∧ c=37 := by omega
    exact (omit13_9_18_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=9 ∧ b=18 ∧ c=38 := by omega
    exact (omit13_9_18_38 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=11 ∧ b=18 ∧ c=36 := by omega
    exact (omit13_11_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=11 ∧ b=21 ∧ c=34 := by omega
    exact (omit13_11_21_34 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=13 ∧ b=18 ∧ c=36 := by omega
    exact (omit13_13_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=13 ∧ b=21 ∧ c=37 := by omega
    exact (omit13_13_21_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=14 ∧ b=18 ∧ c=33 := by omega
    exact (omit13_14_18_33 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=14 ∧ b=18 ∧ c=37 := by omega
    exact (omit13_14_18_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=14 ∧ b=18 ∧ c=39 := by omega
    exact (omit13_14_18_39 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=15 ∧ b=17 ∧ c=37 := by omega
    exact (omit13_15_17_37 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=15 ∧ b=17 ∧ c=38 := by omega
    exact (omit13_15_17_38 fit).elim
private theorem row26 {a b c : Nat} (ha : a<128) (hb : b<128) (hc : c<128)
    (listed : FrontierPlane51.p6_3_2_3 a b c=true)
    (fit : AvailableSites51.Fits 6 a b c 3 2 3) :
    False := by
  simp only [FrontierPlane51.p6_3_2_3,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with eq|eq|eq|eq|eq|eq|eq|eq|eq
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=18 ∧ c=36 := by omega
    exact (omit26_1_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=11 ∧ b=18 ∧ c=36 := by omega
    exact (omit26_11_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=13 ∧ b=18 ∧ c=36 := by omega
    exact (omit26_13_18_36 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=64 := by omega
    exact (omit26_18_36_64 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=71 := by omega
    exact (omit26_18_36_71 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=74 := by omega
    exact (omit26_18_36_74 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=75 := by omega
    exact (omit26_18_36_75 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=76 := by omega
    exact (omit26_18_36_76 fit).elim
  · unfold key at eq
    obtain ⟨rfl,rfl,rfl⟩ : a=18 ∧ b=36 ∧ c=77 := by omega
    exact (omit26_18_36_77 fit).elim

theorem narrow {i : Fin 36} {m a b c : Nat} (degree : m=param i) (dim : m=5 ∨ m=6)
    (a0 : a<2^(m+1)) (b0 : b<2^(m+1)) (c0 : c<2^(m+1)) (cases : Found i a b c)
    (fit : AvailableSites51.Fits m a b c (retained i 0) (retained i 1) (total (retained i) large)) :
    i=1 ∧ m=5 ∧ PlaneWords50.fivePlane a b c=true := by
  have upper : 2^(m+1)≤128 := by rcases dim with rfl|rfl <;> decide
  have ha := lt_of_lt_of_le a0 upper
  have hb := lt_of_lt_of_le b0 upper
  have hc := lt_of_lt_of_le c0 upper
  rcases cases with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have dm : param 1=5 := by decide +kernel
    have em := degree.trans dm
    clear degree
    subst m
    have size : total (retained 1) large=2 := by decide +kernel
    rw [size] at fit
    have label := row1 ha hb hc h fit
    exact ⟨rfl,rfl,label⟩
  · have dm : param 2=5 := by decide +kernel
    have em := degree.trans dm
    clear degree
    subst m
    have size : total (retained 2) large=1 := by decide +kernel
    rw [size] at fit
    have label := row2 ha hb hc h fit
    exact label.elim
  · have dm : param 7=6 := by decide +kernel
    have em := degree.trans dm
    clear degree
    subst m
    have size : total (retained 7) large=1 := by decide +kernel
    rw [size] at fit
    have label := row7 ha hb hc h fit
    exact label.elim
  · have dm : param 13=5 := by decide +kernel
    have em := degree.trans dm
    clear degree
    subst m
    have size : total (retained 13) large=3 := by decide +kernel
    rw [size] at fit
    have label := row13 ha hb hc h fit
    exact label.elim
  · have dm : param 26=6 := by decide +kernel
    have em := degree.trans dm
    clear degree
    subst m
    have size : total (retained 26) large=3 := by decide +kernel
    rw [size] at fit
    have label := row26 ha hb hc h fit
    exact label.elim
#print axioms narrow
end SlotFilter51

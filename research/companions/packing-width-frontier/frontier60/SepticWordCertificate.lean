import SepticWordRows0
import SepticWordRows1
import SepticWordRows2
import SepticWordRows3
import SepticWordRows4
import SepticWordRows5
import SepticWordRows6
import SepticWordRows7

namespace SepticWordCheck

theorem checked (a b : Key) (ne : a≠b) (l r : Line) : test a b l r=true := by
  fin_cases a <;> fin_cases b
  · exact (ne rfl).elim
  · exact t0_1 l r
  · exact t0_2 l r
  · exact t0_3 l r
  · exact t0_4 l r
  · exact t0_5 l r
  · exact t0_6 l r
  · exact t0_7 l r
  · exact t1_0 l r
  · exact (ne rfl).elim
  · exact t1_2 l r
  · exact t1_3 l r
  · exact t1_4 l r
  · exact t1_5 l r
  · exact t1_6 l r
  · exact t1_7 l r
  · exact t2_0 l r
  · exact t2_1 l r
  · exact (ne rfl).elim
  · exact t2_3 l r
  · exact t2_4 l r
  · exact t2_5 l r
  · exact t2_6 l r
  · exact t2_7 l r
  · exact t3_0 l r
  · exact t3_1 l r
  · exact t3_2 l r
  · exact (ne rfl).elim
  · exact t3_4 l r
  · exact t3_5 l r
  · exact t3_6 l r
  · exact t3_7 l r
  · exact t4_0 l r
  · exact t4_1 l r
  · exact t4_2 l r
  · exact t4_3 l r
  · exact (ne rfl).elim
  · exact t4_5 l r
  · exact t4_6 l r
  · exact t4_7 l r
  · exact t5_0 l r
  · exact t5_1 l r
  · exact t5_2 l r
  · exact t5_3 l r
  · exact t5_4 l r
  · exact (ne rfl).elim
  · exact t5_6 l r
  · exact t5_7 l r
  · exact t6_0 l r
  · exact t6_1 l r
  · exact t6_2 l r
  · exact t6_3 l r
  · exact t6_4 l r
  · exact t6_5 l r
  · exact (ne rfl).elim
  · exact t6_7 l r
  · exact t7_0 l r
  · exact t7_1 l r
  · exact t7_2 l r
  · exact t7_3 l r
  · exact t7_4 l r
  · exact t7_5 l r
  · exact t7_6 l r
  · exact (ne rfl).elim

theorem simple_iff (x : Fin 256) : simple x=true ↔ siteCount x≤1 := by
  have all (k : Fin 64) : ∀ u : Fin 4,simple (4*k.val+u.val)=decide (siteCount (4*k.val+u.val)≤1) := by
    fin_cases k
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
    · exact w10
    · exact w11
    · exact w12
    · exact w13
    · exact w14
    · exact w15
    · exact w16
    · exact w17
    · exact w18
    · exact w19
    · exact w20
    · exact w21
    · exact w22
    · exact w23
    · exact w24
    · exact w25
    · exact w26
    · exact w27
    · exact w28
    · exact w29
    · exact w30
    · exact w31
    · exact w32
    · exact w33
    · exact w34
    · exact w35
    · exact w36
    · exact w37
    · exact w38
    · exact w39
    · exact w40
    · exact w41
    · exact w42
    · exact w43
    · exact w44
    · exact w45
    · exact w46
    · exact w47
    · exact w48
    · exact w49
    · exact w50
    · exact w51
    · exact w52
    · exact w53
    · exact w54
    · exact w55
    · exact w56
    · exact w57
    · exact w58
    · exact w59
    · exact w60
    · exact w61
    · exact w62
    · exact w63
  let k : Fin 64 := ⟨x.val/4,by omega⟩
  let u : Fin 4 := ⟨x.val%4,by omega⟩
  have h := all k u
  have e : 4*k.val+u.val=x.val := by dsimp [k,u]; omega
  rw [e] at h
  rw [h,decide_eq_true_eq]
end SepticWordCheck

import Grid59Rows0
import Grid59Rows1
import Grid59Rows2
import Grid59Rows3
import Grid59Rows4
import Grid59Rows5
import Grid59Rows6
import Grid59Rows7
import Grid59Rows8
import Grid59Rows9
import Grid59Rows10

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
private def table0 : List Certificate := [r155,r34,r34,r23,r23,r20,r20,r20,r59,r34,r34,r23,r23,r20,r20,r20,r59,r34,r34,r23,r23,r20,r20,r18,r59,r34,r54,r23,r23,r20,r20,r18,r59,r34,r54,r23,r53,r20,r20,r18,r406,r84,r54,r70,r53,r20,r20,r18,r77,r77,r76,r70,r53,r20,r20,r18,r77,r81,r81,r70,r53,r20,r20,r18,r77,r81,r81,r70,r53,r20,r20,r18,r147,r81,r81,r70,r53,r20,r20,r18,r147,r81,r81,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 0 0 c.val z.val 3) := by decide +kernel
private def table1 : List Certificate := [r155,r34,r34,r23,r23,r20,r20,r20,r59,r34,r34,r23,r23,r20,r20,r20,r59,r34,r54,r23,r23,r20,r20,r18,r59,r34,r54,r23,r53,r20,r20,r18,r104,r104,r54,r23,r53,r20,r20,r18,r104,r126,r126,r70,r53,r20,r20,r18,r77,r77,r323,r70,r53,r20,r20,r18,r77,r81,r81,r70,r53,r20,r20,r18,r276,r81,r81,r70,r53,r20,r20,r18,r111,r81,r81,r70,r53,r20,r20,r18,r147,r81,r81,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 0 1 c.val z.val 3) := by decide +kernel
private def table2 : List Certificate := [r155,r34,r34,r23,r23,r20,r20,r20,r59,r34,r34,r23,r23,r20,r20,r20,r59,r34,r54,r23,r70,r20,r20,r18,r59,r173,r54,r23,r53,r20,r20,r18,r104,r104,r112,r70,r53,r20,r20,r18,r104,r126,r112,r70,r53,r20,r20,r18,r77,r126,r112,r70,r53,r20,r20,r18,r77,r81,r81,r70,r13,r13,r13,r13,r276,r81,r81,r70,r13,r13,r13,r13,r147,r81,r81,r70,r13,r13,r13,r13,r147,r81,r81,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 0 2 c.val z.val 3) := by decide +kernel
private def table3 : List Certificate := [r155,r34,r34,r23,r23,r20,r20,r20,r59,r34,r54,r23,r23,r20,r20,r20,r59,r34,r54,r23,r70,r20,r20,r18,r236,r173,r54,r70,r53,r20,r20,r18,r104,r243,r112,r70,r53,r20,r20,r18,r104,r126,r112,r70,r53,r20,r20,r18,r77,r126,r112,r70,r53,r20,r20,r18,r128,r81,r81,r70,r13,r13,r13,r13,r128,r81,r81,r70,r13,r13,r13,r13,r128,r81,r81,r70,r13,r13,r13,r13,r128,r81,r81,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 0 3 c.val z.val 3) := by decide +kernel
private def table4 : List Certificate := [r155,r34,r375,r23,r23,r20,r20,r20,r59,r34,r54,r23,r109,r20,r20,r20,r236,r173,r54,r23,r70,r20,r20,r18,r120,r243,r229,r70,r53,r20,r20,r18,r104,r144,r112,r70,r53,r8,r8,r8,r189,r126,r112,r70,r53,r8,r8,r8,r189,r638,r112,r70,r53,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 0 4 c.val z.val 3) := by decide +kernel
private def table5 : List Certificate := [r437,r34,r375,r23,r109,r20,r20,r20,r59,r737,r54,r23,r109,r20,r20,r20,r236,r105,r738,r70,r70,r20,r20,r18,r114,r114,r107,r70,r53,r20,r20,r18,r114,r171,r112,r70,r53,r8,r8,r8,r114,r171,r112,r70,r53,r8,r8,r8,r189,r171,r112,r70,r53,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 0 5 c.val z.val 3) := by decide +kernel
private def table6 : List Certificate := [r437,r34,r375,r23,r109,r20,r20,r20,r145,r145,r54,r252,r109,r20,r20,r20,r145,r124,r124,r70,r70,r20,r20,r18,r114,r124,r644,r70,r53,r20,r20,r18,r114,r124,r112,r70,r53,r8,r8,r8,r189,r171,r112,r70,r53,r8,r8,r8,r1062,r171,r112,r70,r53,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 0 6 c.val z.val 3) := by decide +kernel
private def table7 : List Certificate := [r809,r179,r179,r23,r109,r20,r20,r20,r145,r179,r159,r159,r109,r20,r20,r20,r145,r124,r159,r70,r70,r20,r20,r18,r114,r124,r159,r70,r53,r20,r20,r18,r1075,r171,r112,r70,r53,r8,r8,r8,r189,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r70,r13,r8,r8,r8,r128,r81,r81,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 0 7 c.val z.val 3) := by decide +kernel
private def table8 : List Certificate := [r809,r179,r743,r252,r109,r20,r20,r20,r145,r179,r159,r159,r109,r20,r20,r20,r445,r124,r159,r70,r70,r20,r20,r18,r114,r446,r159,r70,r53,r20,r20,r18,r334,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 0 8 c.val z.val 3) := by decide +kernel
private def table9 : List Certificate := [r554,r179,r743,r252,r109,r20,r20,r20,r145,r605,r159,r159,r109,r20,r20,r20,r445,r124,r159,r70,r70,r20,r20,r18,r334,r446,r159,r70,r53,r20,r20,r18,r612,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 0 9 c.val z.val 3) := by decide +kernel
private def table10 : List Certificate := [r554,r179,r823,r252,r109,r20,r20,r20,r658,r605,r159,r159,r109,r20,r20,r20,r834,r659,r159,r70,r70,r20,r20,r18,r334,r446,r159,r70,r53,r20,r20,r18,r612,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r281,r171,r112,r70,r53,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r70,r13,r8,r8,r8,r128,r81,r80,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4]
private theorem match10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table10.getD (c.val*8+z.val) r0).p) (minimum 0 10 c.val z.val 3) := by decide +kernel
theorem slice0T3 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val 3) := by
  fin_cases b
  · exact ⟨_,match0 c z⟩
  · exact ⟨_,match1 c z⟩
  · exact ⟨_,match2 c z⟩
  · exact ⟨_,match3 c z⟩
  · exact ⟨_,match4 c z⟩
  · exact ⟨_,match5 c z⟩
  · exact ⟨_,match6 c z⟩
  · exact ⟨_,match7 c z⟩
  · exact ⟨_,match8 c z⟩
  · exact ⟨_,match9 c z⟩
  · exact ⟨_,match10 c z⟩

end
end Grid59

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
private def table0 : List Certificate := [r82,r14,r14,r14,r14,r14,r14,r14,r37,r14,r14,r14,r14,r14,r14,r14,r37,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 1 0 c.val z.val 5) := by decide +kernel
private def table1 : List Certificate := [r82,r14,r14,r14,r14,r14,r14,r14,r37,r14,r14,r14,r14,r14,r14,r14,r37,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 1 1 c.val z.val 5) := by decide +kernel
private def table2 : List Certificate := [r82,r14,r14,r14,r14,r14,r14,r14,r37,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 1 2 c.val z.val 5) := by decide +kernel
private def table3 : List Certificate := [r195,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r14,r13,r13,r13,r13,r86,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 1 3 c.val z.val 5) := by decide +kernel
private def table4 : List Certificate := [r195,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r60,r14,r14,r4,r4,r4,r4,r4,r43,r14,r14,r4,r4,r4,r4,r4,r43,r14,r14,r4,r4,r4,r4,r4,r43,r14,r14,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 1 4 c.val z.val 5) := by decide +kernel
private def table5 : List Certificate := [r195,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 1 5 c.val z.val 5) := by decide +kernel
private def table6 : List Certificate := [r165,r14,r14,r14,r14,r14,r14,r14,r46,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 1 6 c.val z.val 5) := by decide +kernel
private def table7 : List Certificate := [r288,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 1 7 c.val z.val 5) := by decide +kernel
private def table8 : List Certificate := [r288,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 1 8 c.val z.val 5) := by decide +kernel
private def table9 : List Certificate := [r565,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 1 9 c.val z.val 5) := by decide +kernel
private def table10 : List Certificate := [r565,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r216,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r14,r14,r14,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r14,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r14,r13,r8,r8,r8,r86,r14,r14,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table10.getD (c.val*8+z.val) r0).p) (minimum 1 10 c.val z.val 5) := by decide +kernel
theorem slice1T5 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val 5) := by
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

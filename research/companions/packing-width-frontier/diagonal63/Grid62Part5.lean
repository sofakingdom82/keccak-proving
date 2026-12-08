import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list5_0 : List Certificate := [r14,r3,r20,r20,r57,r4,r28,r28,r74,r2,r2,r22,r36,r36,r7,r7,r29]
private theorem match5_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_0.getD (c.val*1+z.val) r0).p) (minimum 5 0 c.val z.val) := by decide +kernel

private def list5_1 : List Certificate := [r107,r3,r20,r9,r57,r4,r28,r8,r124,r2,r42,r42,r13,r36,r7,r29,r1]
private theorem match5_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_1.getD (c.val*1+z.val) r0).p) (minimum 5 1 c.val z.val) := by decide +kernel

private def list5_2 : List Certificate := [r53,r68,r60,r9,r57,r11,r125,r8,r25,r25,r42,r42,r36,r36,r15,r55,r1]
private theorem match5_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_2.getD (c.val*1+z.val) r0).p) (minimum 5 2 c.val z.val) := by decide +kernel

private def list5_3 : List Certificate := [r10,r10,r60,r12,r126,r11,r47,r47,r25,r25,r42,r51,r23,r63,r86,r55,r1]
private theorem match5_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_3.getD (c.val*1+z.val) r0).p) (minimum 5 3 c.val z.val) := by decide +kernel

private def list5_4 : List Certificate := [r10,r5,r120,r12,r37,r37,r47,r47,r25,r52,r127,r51,r32,r86,r0,r0,r0]
private theorem match5_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_4.getD (c.val*1+z.val) r0).p) (minimum 5 4 c.val z.val) := by decide +kernel

private def list5_5 : List Certificate := [r65,r5,r46,r64,r37,r37,r16,r50,r128,r52,r17,r85,r129,r30,r0,r0,r0]
private theorem match5_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_5.getD (c.val*1+z.val) r0).p) (minimum 5 5 c.val z.val) := by decide +kernel

private def list5_6 : List Certificate := [r65,r83,r75,r24,r18,r56,r121,r50,r19,r66,r130,r39,r73,r30,r0,r0,r0]
private theorem match5_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list5_6.getD (c.val*1+z.val) r0).p) (minimum 5 6 c.val z.val) := by decide +kernel

theorem case5 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match5_0 c z⟩
  · exact ⟨_,match5_1 c z⟩
  · exact ⟨_,match5_2 c z⟩
  · exact ⟨_,match5_3 c z⟩
  · exact ⟨_,match5_4 c z⟩
  · exact ⟨_,match5_5 c z⟩
  · exact ⟨_,match5_6 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound
  · simp at bound
end
end Grid62

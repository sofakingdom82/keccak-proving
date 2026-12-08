import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list4_0 : List Certificate := [r14,r3,r3,r20,r57,r4,r4,r28,r74,r2,r2,r22,r22,r36,r7,r7,r29]
private theorem match4_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_0.getD (c.val*1+z.val) r0).p) (minimum 4 0 c.val z.val) := by decide +kernel

private def list4_1 : List Certificate := [r14,r3,r20,r9,r9,r4,r28,r8,r8,r2,r42,r22,r13,r36,r7,r29,r1]
private theorem match4_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_1.getD (c.val*1+z.val) r0).p) (minimum 4 1 c.val z.val) := by decide +kernel

private def list4_2 : List Certificate := [r53,r68,r20,r9,r57,r11,r11,r8,r25,r25,r25,r42,r36,r36,r15,r15,r1]
private theorem match4_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_2.getD (c.val*1+z.val) r0).p) (minimum 4 2 c.val z.val) := by decide +kernel

private def list4_3 : List Certificate := [r10,r10,r60,r12,r12,r11,r47,r47,r25,r25,r42,r51,r23,r63,r15,r55,r1]
private theorem match4_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_3.getD (c.val*1+z.val) r0).p) (minimum 4 3 c.val z.val) := by decide +kernel

private def list4_4 : List Certificate := [r10,r5,r5,r12,r37,r37,r37,r47,r25,r52,r33,r51,r32,r32,r0,r0,r0]
private theorem match4_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_4.getD (c.val*1+z.val) r0).p) (minimum 4 4 c.val z.val) := by decide +kernel

private def list4_5 : List Certificate := [r10,r5,r46,r64,r37,r37,r16,r50,r25,r52,r17,r85,r32,r30,r0,r0,r0]
private theorem match4_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_5.getD (c.val*1+z.val) r0).p) (minimum 4 5 c.val z.val) := by decide +kernel

private def list4_6 : List Certificate := [r65,r83,r46,r24,r18,r56,r16,r50,r19,r66,r17,r39,r73,r30,r0,r0,r0]
private theorem match4_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_6.getD (c.val*1+z.val) r0).p) (minimum 4 6 c.val z.val) := by decide +kernel

private def list4_7 : List Certificate := [r34,r21,r75,r119,r18,r56,r31,r122,r19,r66,r84,r123,r6,r6,r0,r0,r0]
private theorem match4_7 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list4_7.getD (c.val*1+z.val) r0).p) (minimum 4 7 c.val z.val) := by decide +kernel

theorem case4 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match4_0 c z⟩
  · exact ⟨_,match4_1 c z⟩
  · exact ⟨_,match4_2 c z⟩
  · exact ⟨_,match4_3 c z⟩
  · exact ⟨_,match4_4 c z⟩
  · exact ⟨_,match4_5 c z⟩
  · exact ⟨_,match4_6 c z⟩
  · exact ⟨_,match4_7 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound
end
end Grid62

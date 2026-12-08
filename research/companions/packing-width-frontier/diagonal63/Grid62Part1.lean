import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list1_0 : List Certificate := [r14,r3,r3,r3,r20,r4,r4,r4,r28,r2,r2,r2,r22,r22,r7,r7,r7]
private theorem match1_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_0.getD (c.val*1+z.val) r0).p) (minimum 1 0 c.val z.val) := by decide +kernel

private def list1_1 : List Certificate := [r14,r3,r3,r9,r9,r4,r4,r8,r8,r2,r2,r22,r13,r13,r7,r7,r1]
private theorem match1_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_1.getD (c.val*1+z.val) r0).p) (minimum 1 1 c.val z.val) := by decide +kernel

private def list1_2 : List Certificate := [r14,r3,r20,r9,r9,r4,r11,r8,r8,r2,r43,r22,r13,r69,r7,r15,r1]
private theorem match1_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_2.getD (c.val*1+z.val) r0).p) (minimum 1 2 c.val z.val) := by decide +kernel

private def list1_3 : List Certificate := [r10,r3,r10,r9,r12,r4,r11,r8,r48,r2,r43,r61,r23,r23,r15,r15,r1]
private theorem match1_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_3.getD (c.val*1+z.val) r0).p) (minimum 1 3 c.val z.val) := by decide +kernel

private def list1_4 : List Certificate := [r10,r5,r5,r5,r12,r11,r54,r8,r48,r62,r33,r33,r23,r63,r0,r0,r0]
private theorem match1_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_4.getD (c.val*1+z.val) r0).p) (minimum 1 4 c.val z.val) := by decide +kernel

private def list1_5 : List Certificate := [r10,r5,r5,r12,r93,r11,r16,r16,r38,r38,r17,r17,r70,r30,r0,r0,r0]
private theorem match1_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_5.getD (c.val*1+z.val) r0).p) (minimum 1 5 c.val z.val) := by decide +kernel

private def list1_6 : List Certificate := [r10,r5,r46,r12,r18,r18,r16,r16,r19,r19,r17,r17,r39,r30,r0,r0,r0]
private theorem match1_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_6.getD (c.val*1+z.val) r0).p) (minimum 1 6 c.val z.val) := by decide +kernel

private def list1_7 : List Certificate := [r34,r5,r21,r24,r18,r18,r16,r31,r19,r19,r17,r39,r6,r6,r0,r0,r0]
private theorem match1_7 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_7.getD (c.val*1+z.val) r0).p) (minimum 1 7 c.val z.val) := by decide +kernel

private def list1_8 : List Certificate := [r34,r21,r44,r24,r18,r40,r31,r26,r19,r41,r27,r27,r6,r6,r0,r0,r0]
private theorem match1_8 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_8.getD (c.val*1+z.val) r0).p) (minimum 1 8 c.val z.val) := by decide +kernel

private def list1_9 : List Certificate := [r58,r21,r44,r35,r40,r40,r31,r26,r41,r41,r27,r45,r6,r6,r0,r0,r0]
private theorem match1_9 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_9.getD (c.val*1+z.val) r0).p) (minimum 1 9 c.val z.val) := by decide +kernel

private def list1_10 : List Certificate := [r58,r72,r104,r35,r40,r49,r105,r26,r41,r59,r106,r45,r6,r6,r0,r0,r0]
private theorem match1_10 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list1_10.getD (c.val*1+z.val) r0).p) (minimum 1 10 c.val z.val) := by decide +kernel

theorem case1 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match1_0 c z⟩
  · exact ⟨_,match1_1 c z⟩
  · exact ⟨_,match1_2 c z⟩
  · exact ⟨_,match1_3 c z⟩
  · exact ⟨_,match1_4 c z⟩
  · exact ⟨_,match1_5 c z⟩
  · exact ⟨_,match1_6 c z⟩
  · exact ⟨_,match1_7 c z⟩
  · exact ⟨_,match1_8 c z⟩
  · exact ⟨_,match1_9 c z⟩
  · exact ⟨_,match1_10 c z⟩
end
end Grid62

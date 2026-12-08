import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list2_0 : List Certificate := [r14,r3,r3,r20,r20,r4,r4,r28,r28,r2,r2,r2,r22,r67,r7,r7,r7]
private theorem match2_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_0.getD (c.val*1+z.val) r0).p) (minimum 2 0 c.val z.val) := by decide +kernel

private def list2_1 : List Certificate := [r14,r3,r3,r9,r9,r4,r4,r8,r8,r2,r2,r22,r13,r13,r7,r7,r1]
private theorem match2_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_1.getD (c.val*1+z.val) r0).p) (minimum 2 1 c.val z.val) := by decide +kernel

private def list2_2 : List Certificate := [r14,r3,r20,r9,r9,r4,r11,r8,r8,r2,r43,r61,r13,r69,r7,r15,r1]
private theorem match2_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_2.getD (c.val*1+z.val) r0).p) (minimum 2 2 c.val z.val) := by decide +kernel

private def list2_3 : List Certificate := [r10,r10,r10,r9,r12,r11,r11,r8,r48,r62,r43,r61,r23,r23,r15,r55,r1]
private theorem match2_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_3.getD (c.val*1+z.val) r0).p) (minimum 2 3 c.val z.val) := by decide +kernel

private def list2_4 : List Certificate := [r10,r5,r5,r12,r12,r11,r54,r81,r48,r62,r33,r109,r23,r32,r0,r0,r0]
private theorem match2_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_4.getD (c.val*1+z.val) r0).p) (minimum 2 4 c.val z.val) := by decide +kernel

private def list2_5 : List Certificate := [r10,r5,r5,r12,r64,r82,r16,r16,r38,r110,r17,r17,r32,r30,r0,r0,r0]
private theorem match2_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_5.getD (c.val*1+z.val) r0).p) (minimum 2 5 c.val z.val) := by decide +kernel

private def list2_6 : List Certificate := [r10,r5,r46,r24,r18,r18,r16,r50,r19,r19,r17,r39,r32,r30,r0,r0,r0]
private theorem match2_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_6.getD (c.val*1+z.val) r0).p) (minimum 2 6 c.val z.val) := by decide +kernel

private def list2_7 : List Certificate := [r34,r21,r21,r24,r18,r56,r16,r31,r19,r111,r17,r39,r6,r6,r0,r0,r0]
private theorem match2_7 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_7.getD (c.val*1+z.val) r0).p) (minimum 2 7 c.val z.val) := by decide +kernel

private def list2_8 : List Certificate := [r34,r21,r44,r35,r18,r40,r31,r26,r19,r41,r27,r45,r6,r6,r0,r0,r0]
private theorem match2_8 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_8.getD (c.val*1+z.val) r0).p) (minimum 2 8 c.val z.val) := by decide +kernel

private def list2_9 : List Certificate := [r58,r72,r44,r35,r40,r49,r31,r26,r41,r59,r27,r45,r6,r6,r0,r0,r0]
private theorem match2_9 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list2_9.getD (c.val*1+z.val) r0).p) (minimum 2 9 c.val z.val) := by decide +kernel

theorem case2 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match2_0 c z⟩
  · exact ⟨_,match2_1 c z⟩
  · exact ⟨_,match2_2 c z⟩
  · exact ⟨_,match2_3 c z⟩
  · exact ⟨_,match2_4 c z⟩
  · exact ⟨_,match2_5 c z⟩
  · exact ⟨_,match2_6 c z⟩
  · exact ⟨_,match2_7 c z⟩
  · exact ⟨_,match2_8 c z⟩
  · exact ⟨_,match2_9 c z⟩
  · simp at bound
end
end Grid62

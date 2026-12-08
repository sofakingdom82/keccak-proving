import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list2_0 : List Certificate := [r2,r2,r2,r4,r4,r4,r38,r3,r3,r3,r17,r17,r17,r8,r8,r8,r5,r5]
private theorem match2_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_0.getD (c.val*1+z.val) r0).p) (minimum 2 0 c.val z.val) := by decide +kernel

private def list2_1 : List Certificate := [r2,r2,r46,r4,r4,r6,r6,r3,r3,r28,r17,r17,r18,r8,r8,r10,r5,r5]
private theorem match2_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_1.getD (c.val*1+z.val) r0).p) (minimum 2 1 c.val z.val) := by decide +kernel

private def list2_2 : List Certificate := [r2,r12,r12,r4,r9,r6,r6,r3,r75,r39,r17,r54,r52,r8,r10,r86,r0,r0]
private theorem match2_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_2.getD (c.val*1+z.val) r0).p) (minimum 2 2 c.val z.val) := by decide +kernel

private def list2_3 : List Certificate := [r2,r7,r7,r9,r9,r6,r59,r48,r48,r39,r23,r124,r52,r47,r19,r19,r0,r0]
private theorem match2_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_3.getD (c.val*1+z.val) r0).p) (minimum 2 3 c.val z.val) := by decide +kernel

private def list2_4 : List Certificate := [r12,r7,r7,r9,r57,r87,r59,r48,r32,r125,r23,r67,r24,r60,r19,r78,r0,r0]
private theorem match2_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_4.getD (c.val*1+z.val) r0).p) (minimum 2 4 c.val z.val) := by decide +kernel

private def list2_5 : List Certificate := [r12,r7,r36,r88,r13,r13,r37,r126,r14,r14,r26,r61,r24,r41,r1,r1,r0,r0]
private theorem match2_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_5.getD (c.val*1+z.val) r0).p) (minimum 2 5 c.val z.val) := by decide +kernel

private def list2_6 : List Certificate := [r45,r36,r15,r15,r13,r55,r16,r16,r14,r49,r26,r42,r41,r35,r1,r1,r0,r0]
private theorem match2_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_6.getD (c.val*1+z.val) r0).p) (minimum 2 6 c.val z.val) := by decide +kernel

private def list2_7 : List Certificate := [r21,r21,r15,r62,r13,r29,r16,r127,r14,r49,r42,r30,r30,r35,r1,r1,r0,r0]
private theorem match2_7 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_7.getD (c.val*1+z.val) r0).p) (minimum 2 7 c.val z.val) := by decide +kernel

private def list2_8 : List Certificate := [r21,r27,r15,r40,r29,r25,r16,r50,r66,r20,r20,r30,r11,r11,r1,r1,r0,r0]
private theorem match2_8 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_8.getD (c.val*1+z.val) r0).p) (minimum 2 8 c.val z.val) := by decide +kernel

private def list2_9 : List Certificate := [r21,r27,r40,r53,r29,r25,r50,r33,r33,r20,r58,r74,r11,r11,r1,r1,r0,r0]
private theorem match2_9 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list2_9.getD (c.val*1+z.val) r0).p) (minimum 2 9 c.val z.val) := by decide +kernel

theorem case2 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val) := by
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
end Grid64

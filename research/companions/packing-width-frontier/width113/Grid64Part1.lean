import Grid64Rows

namespace Grid64
noncomputable section
open CountProfiles ThirdWitness
private def list1_0 : List Certificate := [r2,r2,r2,r2,r4,r4,r38,r3,r3,r3,r28,r28,r18,r8,r8,r8,r5,r5]
private theorem match1_0 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_0.getD (c.val*1+z.val) r0).p) (minimum 1 0 c.val z.val) := by decide +kernel

private def list1_1 : List Certificate := [r2,r2,r2,r4,r4,r6,r6,r3,r3,r28,r28,r54,r18,r8,r8,r10,r5,r5]
private theorem match1_1 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_1.getD (c.val*1+z.val) r0).p) (minimum 1 1 c.val z.val) := by decide +kernel

private def list1_2 : List Certificate := [r2,r2,r12,r4,r9,r6,r6,r3,r75,r28,r39,r54,r52,r8,r10,r10,r0,r0]
private theorem match1_2 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_2.getD (c.val*1+z.val) r0).p) (minimum 1 2 c.val z.val) := by decide +kernel

private def list1_3 : List Certificate := [r2,r7,r7,r4,r9,r6,r59,r3,r48,r39,r23,r23,r52,r47,r10,r19,r0,r0]
private theorem match1_3 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_3.getD (c.val*1+z.val) r0).p) (minimum 1 3 c.val z.val) := by decide +kernel

private def list1_4 : List Certificate := [r12,r7,r7,r9,r57,r6,r59,r48,r32,r32,r23,r80,r24,r24,r19,r107,r0,r0]
private theorem match1_4 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_4.getD (c.val*1+z.val) r0).p) (minimum 1 4 c.val z.val) := by decide +kernel

private def list1_5 : List Certificate := [r12,r7,r71,r9,r13,r13,r37,r37,r14,r14,r26,r26,r24,r60,r1,r1,r0,r0]
private theorem match1_5 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_5.getD (c.val*1+z.val) r0).p) (minimum 1 5 c.val z.val) := by decide +kernel

private def list1_6 : List Certificate := [r45,r7,r15,r15,r13,r13,r16,r16,r14,r14,r26,r61,r73,r35,r1,r1,r0,r0]
private theorem match1_6 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_6.getD (c.val*1+z.val) r0).p) (minimum 1 6 c.val z.val) := by decide +kernel

private def list1_7 : List Certificate := [r21,r21,r15,r15,r13,r29,r16,r16,r14,r49,r114,r30,r30,r35,r1,r1,r0,r0]
private theorem match1_7 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_7.getD (c.val*1+z.val) r0).p) (minimum 1 7 c.val z.val) := by decide +kernel

private def list1_8 : List Certificate := [r21,r21,r15,r40,r29,r25,r16,r50,r66,r20,r20,r30,r11,r11,r1,r1,r0,r0]
private theorem match1_8 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_8.getD (c.val*1+z.val) r0).p) (minimum 1 8 c.val z.val) := by decide +kernel

private def list1_9 : List Certificate := [r21,r27,r40,r40,r29,r25,r50,r33,r33,r20,r58,r30,r11,r11,r1,r1,r0,r0]
private theorem match1_9 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_9.getD (c.val*1+z.val) r0).p) (minimum 1 9 c.val z.val) := by decide +kernel

private def list1_10 : List Certificate := [r121,r27,r40,r53,r122,r25,r50,r33,r123,r20,r58,r74,r11,r11,r1,r1,r0,r0]
private theorem match1_10 : ∀ (c : Fin 18) (z : Fin 1), Fits ((list1_10.getD (c.val*1+z.val) r0).p) (minimum 1 10 c.val z.val) := by decide +kernel

theorem case1 (b : Fin 11) (c : Fin 18) (z : Fin 1) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val) := by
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
end Grid64

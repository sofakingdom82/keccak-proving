import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list1_0 : List Certificate := [r14,r2,r2,r2,r16,r3,r3,r3,r27,r4,r4,r4,r15,r15,r5,r5]
private theorem match1_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_0.getD (c.val*1+z.val) r0).p) (minimum 1 0 c.val z.val) := by decide +kernel

private def list1_1 : List Certificate := [r14,r2,r2,r6,r6,r3,r3,r7,r7,r4,r4,r15,r13,r13,r5,r5]
private theorem match1_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_1.getD (c.val*1+z.val) r0).p) (minimum 1 1 c.val z.val) := by decide +kernel

private def list1_2 : List Certificate := [r14,r2,r16,r6,r6,r3,r11,r7,r7,r4,r35,r15,r13,r66,r0,r0]
private theorem match1_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_2.getD (c.val*1+z.val) r0).p) (minimum 1 2 c.val z.val) := by decide +kernel

private def list1_3 : List Certificate := [r9,r9,r9,r6,r12,r11,r11,r7,r43,r56,r35,r67,r63,r28,r0,r0]
private theorem match1_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_3.getD (c.val*1+z.val) r0).p) (minimum 1 3 c.val z.val) := by decide +kernel

private def list1_4 : List Certificate := [r9,r8,r8,r12,r12,r11,r51,r68,r43,r56,r60,r46,r46,r28,r0,r0]
private theorem match1_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_4.getD (c.val*1+z.val) r0).p) (minimum 1 4 c.val z.val) := by decide +kernel

private def list1_5 : List Certificate := [r9,r8,r8,r12,r76,r69,r19,r19,r61,r84,r20,r20,r1,r1,r0,r0]
private theorem match1_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_5.getD (c.val*1+z.val) r0).p) (minimum 1 5 c.val z.val) := by decide +kernel

private def list1_6 : List Certificate := [r9,r8,r36,r25,r21,r21,r19,r124,r22,r22,r20,r29,r1,r1,r0,r0]
private theorem match1_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_6.getD (c.val*1+z.val) r0).p) (minimum 1 6 c.val z.val) := by decide +kernel

private def list1_7 : List Certificate := [r32,r23,r23,r25,r21,r125,r19,r30,r22,r85,r20,r29,r1,r1,r0,r0]
private theorem match1_7 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_7.getD (c.val*1+z.val) r0).p) (minimum 1 7 c.val z.val) := by decide +kernel

private def list1_8 : List Certificate := [r32,r23,r37,r31,r21,r38,r30,r26,r22,r39,r10,r10,r1,r1,r0,r0]
private theorem match1_8 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_8.getD (c.val*1+z.val) r0).p) (minimum 1 8 c.val z.val) := by decide +kernel

private def list1_9 : List Certificate := [r52,r53,r37,r31,r38,r44,r30,r26,r39,r54,r10,r10,r1,r1,r0,r0]
private theorem match1_9 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_9.getD (c.val*1+z.val) r0).p) (minimum 1 9 c.val z.val) := by decide +kernel

private def list1_10 : List Certificate := [r52,r53,r82,r121,r38,r44,r83,r122,r39,r54,r10,r10,r1,r1,r0,r0]
private theorem match1_10 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list1_10.getD (c.val*1+z.val) r0).p) (minimum 1 10 c.val z.val) := by decide +kernel

theorem case1 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val) := by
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
end Grid57

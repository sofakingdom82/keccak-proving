import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list2_0 : List Certificate := [r14,r2,r2,r2,r16,r3,r3,r3,r27,r4,r4,r4,r15,r49,r5,r5]
private theorem match2_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_0.getD (c.val*1+z.val) r0).p) (minimum 2 0 c.val z.val) := by decide +kernel

private def list2_1 : List Certificate := [r14,r2,r2,r6,r6,r3,r3,r7,r7,r4,r4,r15,r13,r13,r5,r5]
private theorem match2_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_1.getD (c.val*1+z.val) r0).p) (minimum 2 1 c.val z.val) := by decide +kernel

private def list2_2 : List Certificate := [r42,r2,r16,r6,r55,r3,r11,r7,r87,r4,r35,r67,r13,r17,r0,r0]
private theorem match2_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_2.getD (c.val*1+z.val) r0).p) (minimum 2 2 c.val z.val) := by decide +kernel

private def list2_3 : List Certificate := [r9,r9,r45,r6,r12,r11,r88,r7,r43,r56,r33,r33,r17,r17,r0,r0]
private theorem match2_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_3.getD (c.val*1+z.val) r0).p) (minimum 2 3 c.val z.val) := by decide +kernel

private def list2_4 : List Certificate := [r9,r8,r8,r12,r89,r11,r51,r68,r90,r56,r33,r46,r17,r28,r0,r0]
private theorem match2_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_4.getD (c.val*1+z.val) r0).p) (minimum 2 4 c.val z.val) := by decide +kernel

private def list2_5 : List Certificate := [r9,r8,r36,r12,r57,r69,r19,r19,r34,r84,r20,r20,r1,r1,r0,r0]
private theorem match2_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_5.getD (c.val*1+z.val) r0).p) (minimum 2 5 c.val z.val) := by decide +kernel

private def list2_6 : List Certificate := [r32,r8,r36,r25,r21,r21,r19,r34,r22,r22,r20,r29,r1,r1,r0,r0]
private theorem match2_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_6.getD (c.val*1+z.val) r0).p) (minimum 2 6 c.val z.val) := by decide +kernel

private def list2_7 : List Certificate := [r32,r23,r37,r25,r21,r47,r30,r30,r22,r85,r72,r29,r1,r1,r0,r0]
private theorem match2_7 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_7.getD (c.val*1+z.val) r0).p) (minimum 2 7 c.val z.val) := by decide +kernel

private def list2_8 : List Certificate := [r86,r23,r37,r31,r38,r38,r30,r26,r39,r39,r10,r10,r1,r1,r0,r0]
private theorem match2_8 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_8.getD (c.val*1+z.val) r0).p) (minimum 2 8 c.val z.val) := by decide +kernel

private def list2_9 : List Certificate := [r52,r53,r126,r31,r38,r44,r127,r26,r39,r54,r10,r10,r1,r1,r0,r0]
private theorem match2_9 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list2_9.getD (c.val*1+z.val) r0).p) (minimum 2 9 c.val z.val) := by decide +kernel

theorem case2 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val) := by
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
end Grid57

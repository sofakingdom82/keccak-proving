import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list4_0 : List Certificate := [r14,r2,r2,r16,r62,r3,r3,r27,r74,r4,r4,r15,r15,r49,r5,r5]
private theorem match4_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_0.getD (c.val*1+z.val) r0).p) (minimum 4 0 c.val z.val) := by decide +kernel

private def list4_1 : List Certificate := [r14,r2,r16,r6,r6,r3,r27,r7,r7,r4,r48,r15,r13,r66,r5,r18]
private theorem match4_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_1.getD (c.val*1+z.val) r0).p) (minimum 4 1 c.val z.val) := by decide +kernel

private def list4_2 : List Certificate := [r42,r50,r45,r6,r55,r11,r98,r7,r24,r24,r24,r48,r17,r17,r0,r0]
private theorem match4_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_2.getD (c.val*1+z.val) r0).p) (minimum 4 2 c.val z.val) := by decide +kernel

private def list4_3 : List Certificate := [r9,r9,r45,r12,r99,r11,r40,r40,r24,r24,r33,r92,r17,r28,r0,r0]
private theorem match4_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_3.getD (c.val*1+z.val) r0).p) (minimum 4 3 c.val z.val) := by decide +kernel

private def list4_4 : List Certificate := [r9,r8,r93,r12,r41,r41,r40,r40,r24,r58,r100,r46,r70,r28,r0,r0]
private theorem match4_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_4.getD (c.val*1+z.val) r0).p) (minimum 4 4 c.val z.val) := by decide +kernel

private def list4_5 : List Certificate := [r94,r8,r36,r57,r41,r41,r19,r34,r101,r58,r20,r73,r1,r1,r0,r0]
private theorem match4_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_5.getD (c.val*1+z.val) r0).p) (minimum 4 5 c.val z.val) := by decide +kernel

private def list4_6 : List Certificate := [r32,r71,r95,r25,r21,r47,r96,r34,r22,r59,r102,r29,r1,r1,r0,r0]
private theorem match4_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_6.getD (c.val*1+z.val) r0).p) (minimum 4 6 c.val z.val) := by decide +kernel

private def list4_7 : List Certificate := [r136,r23,r37,r91,r137,r47,r30,r97,r146,r59,r72,r29,r1,r1,r0,r0]
private theorem match4_7 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list4_7.getD (c.val*1+z.val) r0).p) (minimum 4 7 c.val z.val) := by decide +kernel

theorem case4 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val) := by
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
end Grid57

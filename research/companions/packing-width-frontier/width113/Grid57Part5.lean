import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list5_0 : List Certificate := [r14,r2,r2,r16,r62,r3,r3,r27,r74,r4,r4,r15,r128,r49,r5,r5]
private theorem match5_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_0.getD (c.val*1+z.val) r0).p) (minimum 5 0 c.val z.val) := by decide +kernel

private def list5_1 : List Certificate := [r123,r2,r16,r6,r55,r3,r27,r7,r74,r4,r48,r48,r13,r66,r5,r18]
private theorem match5_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_1.getD (c.val*1+z.val) r0).p) (minimum 5 1 c.val z.val) := by decide +kernel

private def list5_2 : List Certificate := [r42,r50,r45,r138,r55,r11,r98,r147,r24,r24,r48,r48,r17,r17,r0,r0]
private theorem match5_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_2.getD (c.val*1+z.val) r0).p) (minimum 5 2 c.val z.val) := by decide +kernel

private def list5_3 : List Certificate := [r9,r139,r45,r12,r99,r140,r40,r40,r24,r148,r33,r92,r17,r28,r0,r0]
private theorem match5_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_3.getD (c.val*1+z.val) r0).p) (minimum 5 3 c.val z.val) := by decide +kernel

private def list5_4 : List Certificate := [r9,r8,r93,r141,r41,r41,r40,r149,r24,r58,r100,r46,r70,r28,r0,r0]
private theorem match5_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_4.getD (c.val*1+z.val) r0).p) (minimum 5 4 c.val z.val) := by decide +kernel

private def list5_5 : List Certificate := [r94,r142,r36,r57,r41,r143,r19,r34,r101,r150,r20,r73,r1,r1,r0,r0]
private theorem match5_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_5.getD (c.val*1+z.val) r0).p) (minimum 5 5 c.val z.val) := by decide +kernel

private def list5_6 : List Certificate := [r32,r71,r95,r144,r21,r47,r96,r145,r22,r59,r102,r29,r1,r1,r0,r0]
private theorem match5_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list5_6.getD (c.val*1+z.val) r0).p) (minimum 5 6 c.val z.val) := by decide +kernel

theorem case5 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val) := by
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
end Grid57

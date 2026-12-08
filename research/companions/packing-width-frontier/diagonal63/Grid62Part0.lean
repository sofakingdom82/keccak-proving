import Grid62Rows

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
private def list0_0 : List Certificate := [r14,r3,r3,r3,r76,r4,r4,r4,r87,r2,r2,r2,r88,r67,r7,r7,r7]
private theorem match0_0 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_0.getD (c.val*1+z.val) r0).p) (minimum 0 0 c.val z.val) := by decide +kernel

private def list0_1 : List Certificate := [r14,r3,r3,r9,r9,r4,r4,r8,r8,r2,r2,r89,r13,r13,r7,r7,r1]
private theorem match0_1 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_1.getD (c.val*1+z.val) r0).p) (minimum 0 1 c.val z.val) := by decide +kernel

private def list0_2 : List Certificate := [r14,r3,r3,r9,r9,r4,r4,r8,r8,r2,r2,r43,r13,r13,r7,r15,r1]
private theorem match0_2 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_2.getD (c.val*1+z.val) r0).p) (minimum 0 2 c.val z.val) := by decide +kernel

private def list0_3 : List Certificate := [r14,r3,r68,r9,r9,r4,r11,r8,r8,r2,r43,r90,r13,r23,r15,r15,r1]
private theorem match0_3 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_3.getD (c.val*1+z.val) r0).p) (minimum 0 3 c.val z.val) := by decide +kernel

private def list0_4 : List Certificate := [r53,r5,r5,r5,r12,r11,r11,r8,r48,r91,r33,r33,r23,r92,r0,r0,r0]
private theorem match0_4 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_4.getD (c.val*1+z.val) r0).p) (minimum 0 4 c.val z.val) := by decide +kernel

private def list0_5 : List Certificate := [r53,r5,r5,r12,r12,r11,r54,r94,r38,r38,r33,r78,r23,r70,r0,r0,r0]
private theorem match0_5 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_5.getD (c.val*1+z.val) r0).p) (minimum 0 5 c.val z.val) := by decide +kernel

private def list0_6 : List Certificate := [r95,r5,r5,r12,r24,r79,r54,r71,r38,r80,r33,r78,r70,r97,r0,r0,r0]
private theorem match0_6 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_6.getD (c.val*1+z.val) r0).p) (minimum 0 6 c.val z.val) := by decide +kernel

private def list0_7 : List Certificate := [r34,r5,r21,r24,r24,r79,r71,r98,r38,r80,r96,r99,r6,r6,r0,r0,r0]
private theorem match0_7 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_7.getD (c.val*1+z.val) r0).p) (minimum 0 7 c.val z.val) := by decide +kernel

private def list0_8 : List Certificate := [r34,r21,r21,r24,r35,r100,r71,r26,r26,r101,r27,r27,r6,r6,r0,r0,r0]
private theorem match0_8 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_8.getD (c.val*1+z.val) r0).p) (minimum 0 8 c.val z.val) := by decide +kernel

private def list0_9 : List Certificate := [r34,r21,r44,r35,r35,r49,r49,r26,r26,r59,r27,r45,r6,r6,r0,r0,r0]
private theorem match0_9 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_9.getD (c.val*1+z.val) r0).p) (minimum 0 9 c.val z.val) := by decide +kernel

private def list0_10 : List Certificate := [r58,r72,r44,r35,r102,r49,r49,r26,r103,r59,r27,r45,r6,r6,r0,r0,r0]
private theorem match0_10 : ∀ (c : Fin 17) (z : Fin 1), Fits ((list0_10.getD (c.val*1+z.val) r0).p) (minimum 0 10 c.val z.val) := by decide +kernel

theorem case0 (b : Fin 11) (c : Fin 17) (z : Fin 1) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match0_0 c z⟩
  · exact ⟨_,match0_1 c z⟩
  · exact ⟨_,match0_2 c z⟩
  · exact ⟨_,match0_3 c z⟩
  · exact ⟨_,match0_4 c z⟩
  · exact ⟨_,match0_5 c z⟩
  · exact ⟨_,match0_6 c z⟩
  · exact ⟨_,match0_7 c z⟩
  · exact ⟨_,match0_8 c z⟩
  · exact ⟨_,match0_9 c z⟩
  · exact ⟨_,match0_10 c z⟩
end
end Grid62

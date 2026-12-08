import Grid57Rows

namespace Grid57
noncomputable section
open CountProfiles SecondWitness
private def list0_0 : List Certificate := [r14,r2,r2,r2,r62,r3,r3,r3,r103,r4,r4,r4,r104,r49,r5,r5]
private theorem match0_0 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_0.getD (c.val*1+z.val) r0).p) (minimum 0 0 c.val z.val) := by decide +kernel

private def list0_1 : List Certificate := [r14,r2,r2,r6,r6,r3,r3,r7,r7,r4,r4,r106,r13,r13,r5,r5]
private theorem match0_1 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_1.getD (c.val*1+z.val) r0).p) (minimum 0 1 c.val z.val) := by decide +kernel

private def list0_2 : List Certificate := [r14,r2,r50,r6,r6,r3,r11,r7,r7,r4,r35,r35,r13,r13,r0,r0]
private theorem match0_2 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_2.getD (c.val*1+z.val) r0).p) (minimum 0 2 c.val z.val) := by decide +kernel

private def list0_3 : List Certificate := [r42,r2,r50,r6,r12,r3,r11,r7,r43,r4,r35,r107,r13,r63,r0,r0]
private theorem match0_3 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_3.getD (c.val*1+z.val) r0).p) (minimum 0 3 c.val z.val) := by decide +kernel

private def list0_4 : List Certificate := [r42,r8,r8,r6,r12,r11,r51,r7,r43,r108,r60,r60,r63,r109,r0,r0]
private theorem match0_4 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_4.getD (c.val*1+z.val) r0).p) (minimum 0 4 c.val z.val) := by decide +kernel

private def list0_5 : List Certificate := [r75,r8,r8,r12,r76,r11,r51,r110,r61,r61,r60,r111,r1,r1,r0,r0]
private theorem match0_5 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_5.getD (c.val*1+z.val) r0).p) (minimum 0 5 c.val z.val) := by decide +kernel

private def list0_6 : List Certificate := [r75,r8,r112,r12,r25,r77,r64,r64,r61,r78,r65,r65,r1,r1,r0,r0]
private theorem match0_6 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_6.getD (c.val*1+z.val) r0).p) (minimum 0 6 c.val z.val) := by decide +kernel

private def list0_7 : List Certificate := [r79,r8,r23,r25,r113,r77,r64,r114,r115,r78,r65,r116,r1,r1,r0,r0]
private theorem match0_7 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_7.getD (c.val*1+z.val) r0).p) (minimum 0 7 c.val z.val) := by decide +kernel

private def list0_8 : List Certificate := [r79,r23,r117,r25,r31,r118,r119,r26,r26,r120,r10,r10,r1,r1,r0,r0]
private theorem match0_8 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_8.getD (c.val*1+z.val) r0).p) (minimum 0 8 c.val z.val) := by decide +kernel

private def list0_9 : List Certificate := [r52,r23,r53,r31,r80,r44,r44,r26,r81,r54,r10,r10,r1,r1,r0,r0]
private theorem match0_9 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_9.getD (c.val*1+z.val) r0).p) (minimum 0 9 c.val z.val) := by decide +kernel

private def list0_10 : List Certificate := [r52,r53,r82,r31,r80,r44,r83,r26,r81,r54,r10,r10,r1,r1,r0,r0]
private theorem match0_10 : ∀ (c : Fin 16) (z : Fin 1), Fits ((list0_10.getD (c.val*1+z.val) r0).p) (minimum 0 10 c.val z.val) := by decide +kernel

theorem case0 (b : Fin 11) (c : Fin 16) (z : Fin 1) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val) := by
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
end Grid57

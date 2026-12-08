import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list0_0 : List Certificate := [r54,r54,r54,r78,r54,r78,r11,r11,r11,r74,r11,r45,r74,r45,r173,r45,r0,r0,r0,r19,r0,r19,r174,r19,r118,r150,r9,r9,r9,r98,r9,r98,r16,r16]
private theorem match0_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_0.getD (c.val*2+z.val) r0).p) (minimum 0 0 c.val z.val) := by decide +kernel

private def list0_1 : List Certificate := [r54,r54,r54,r78,r132,r78,r11,r55,r11,r55,r74,r45,r12,r12,r12,r29,r0,r0,r0,r19,r133,r19,r5,r99,r5,r99,r9,r151,r9,r98,r175,r98,r16,r176]
private theorem match0_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_1.getD (c.val*2+z.val) r0).p) (minimum 0 1 c.val z.val) := by decide +kernel

private def list0_2 : List Certificate := [r7,r7,r7,r78,r7,r78,r11,r55,r21,r21,r21,r25,r12,r12,r12,r25,r0,r29,r0,r19,r133,r19,r5,r75,r100,r151,r3,r3,r3,r48,r3,r48,r16,r48]
private theorem match0_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_2.getD (c.val*2+z.val) r0).p) (minimum 0 2 c.val z.val) := by decide +kernel

private def list0_3 : List Certificate := [r7,r7,r7,r78,r2,r2,r2,r30,r2,r21,r21,r25,r12,r25,r12,r29,r0,r29,r177,r19,r178,r75,r5,r179,r100,r68,r3,r68,r3,r48,r6,r6,r6,r6]
private theorem match0_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_3.getD (c.val*2+z.val) r0).p) (minimum 0 3 c.val z.val) := by decide +kernel

private def list0_4 : List Certificate := [r7,r15,r7,r24,r2,r2,r2,r24,r21,r30,r21,r25,r12,r25,r89,r29,r180,r82,r83,r107,r83,r75,r119,r108,r181,r68,r3,r182,r76,r48,r6,r6,r6,r6]
private theorem match0_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_4.getD (c.val*2+z.val) r0).p) (minimum 0 4 c.val z.val) := by decide +kernel

private def list0_5 : List Certificate := [r7,r15,r15,r24,r2,r24,r2,r30,r21,r30,r90,r25,r184,r106,r8,r135,r8,r82,r83,r107,r185,r108,r36,r153,r36,r68,r76,r110,r186,r48,r6,r6,r6,r6]
private theorem match0_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_5.getD (c.val*2+z.val) r0).p) (minimum 0 5 c.val z.val) := by decide +kernel

private def list0_6 : List Certificate := [r15,r187,r15,r24,r2,r24,r120,r30,r154,r109,r17,r155,r17,r106,r8,r135,r156,r136,r10,r157,r10,r108,r36,r153,r190,r110,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match0_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_6.getD (c.val*2+z.val) r0).p) (minimum 0 6 c.val z.val) := by decide +kernel

private def list0_7 : List Certificate := [r15,r42,r42,r24,r120,r58,r120,r137,r154,r109,r17,r155,r192,r188,r8,r193,r156,r136,r10,r157,r194,r189,r36,r195,r101,r110,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match0_7 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_7.getD (c.val*2+z.val) r0).p) (minimum 0 7 c.val z.val) := by decide +kernel

private def list0_8 : List Certificate := [r42,r191,r31,r58,r31,r58,r69,r70,r196,r70,r17,r197,r26,r26,r26,r56,r198,r56,r10,r199,r20,r20,r20,r121,r138,r110,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match0_8 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_8.getD (c.val*2+z.val) r0).p) (minimum 0 8 c.val z.val) := by decide +kernel

private def list0_9 : List Certificate := [r42,r111,r31,r58,r69,r112,r69,r70,r49,r49,r49,r63,r26,r63,r26,r56,r59,r56,r59,r60,r20,r60,r20,r60,r138,r60,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match0_9 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_9.getD (c.val*2+z.val) r0).p) (minimum 0 9 c.val z.val) := by decide +kernel

private def list0_10 : List Certificate := [r139,r111,r31,r112,r69,r112,r201,r70,r49,r202,r49,r63,r26,r63,r203,r56,r59,r204,r59,r60,r20,r60,r205,r60,r138,r60,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match0_10 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list0_10.getD (c.val*2+z.val) r0).p) (minimum 0 10 c.val z.val) := by decide +kernel

theorem case0 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val) := by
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
end Grid63

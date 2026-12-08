import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list1_0 : List Certificate := [r54,r54,r22,r22,r22,r28,r11,r11,r11,r28,r4,r4,r4,r45,r4,r45,r0,r0,r0,r19,r0,r19,r32,r19,r118,r150,r9,r9,r9,r79,r9,r27,r16,r16]
private theorem match1_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_0.getD (c.val*2+z.val) r0).p) (minimum 1 0 c.val z.val) := by decide +kernel

private def list1_1 : List Certificate := [r54,r33,r22,r22,r22,r28,r11,r28,r11,r55,r4,r4,r4,r12,r12,r29,r0,r29,r0,r19,r32,r19,r5,r99,r5,r99,r9,r34,r9,r34,r79,r27,r16,r27]
private theorem match1_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_1.getD (c.val*2+z.val) r0).p) (minimum 1 1 c.val z.val) := by decide +kernel

private def list1_2 : List Certificate := [r7,r7,r7,r33,r7,r28,r11,r28,r21,r21,r4,r25,r4,r25,r12,r25,r0,r29,r140,r19,r32,r75,r5,r57,r100,r57,r3,r34,r3,r34,r124,r27,r16,r27]
private theorem match1_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_2.getD (c.val*2+z.val) r0).p) (minimum 1 2 c.val z.val) := by decide +kernel

private def list1_3 : List Certificate := [r7,r33,r7,r33,r2,r2,r2,r30,r2,r30,r4,r25,r12,r25,r89,r29,r0,r82,r102,r19,r141,r75,r119,r57,r64,r68,r3,r34,r124,r48,r6,r6,r6,r6]
private theorem match1_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_3.getD (c.val*2+z.val) r0).p) (minimum 1 3 c.val z.val) := by decide +kernel

private def list1_4 : List Certificate := [r7,r15,r15,r24,r2,r24,r2,r24,r21,r30,r90,r25,r12,r106,r89,r29,r102,r82,r83,r107,r23,r108,r23,r57,r64,r68,r76,r125,r76,r48,r6,r6,r6,r6]
private theorem match1_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_4.getD (c.val*2+z.val) r0).p) (minimum 1 4 c.val z.val) := by decide +kernel

private def list1_5 : List Certificate := [r7,r50,r15,r24,r2,r24,r183,r30,r21,r109,r90,r25,r142,r37,r8,r37,r8,r136,r83,r107,r23,r40,r36,r40,r13,r110,r13,r110,r86,r48,r6,r6,r6,r6]
private theorem match1_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_5.getD (c.val*2+z.val) r0).p) (minimum 1 5 c.val z.val) := by decide +kernel

private def list1_6 : List Certificate := [r15,r50,r87,r24,r2,r126,r14,r14,r14,r39,r17,r39,r17,r37,r8,r37,r51,r38,r10,r38,r10,r40,r36,r40,r13,r65,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match1_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_6.getD (c.val*2+z.val) r0).p) (minimum 1 6 c.val z.val) := by decide +kernel

private def list1_7 : List Certificate := [r15,r71,r42,r24,r120,r46,r14,r46,r14,r39,r17,r39,r103,r37,r51,r104,r51,r38,r10,r38,r88,r40,r101,r65,r13,r65,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match1_7 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_7.getD (c.val*2+z.val) r0).p) (minimum 1 7 c.val z.val) := by decide +kernel

private def list1_8 : List Certificate := [r42,r71,r31,r58,r31,r46,r14,r46,r91,r39,r103,r92,r26,r104,r26,r56,r93,r38,r200,r94,r20,r121,r20,r65,r77,r65,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match1_8 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_8.getD (c.val*2+z.val) r0).p) (minimum 1 8 c.val z.val) := by decide +kernel

private def list1_9 : List Certificate := [r42,r111,r31,r58,r69,r46,r91,r70,r49,r92,r49,r63,r26,r63,r93,r56,r59,r94,r59,r60,r20,r60,r77,r60,r77,r60,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match1_9 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_9.getD (c.val*2+z.val) r0).p) (minimum 1 9 c.val z.val) := by decide +kernel

private def list1_10 : List Certificate := [r139,r111,r206,r112,r69,r207,r91,r70,r49,r92,r208,r63,r26,r209,r93,r56,r59,r94,r210,r60,r20,r60,r77,r60,r77,r60,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match1_10 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list1_10.getD (c.val*2+z.val) r0).p) (minimum 1 10 c.val z.val) := by decide +kernel

theorem case1 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val) := by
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
end Grid63

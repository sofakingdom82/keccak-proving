import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list2_0 : List Certificate := [r54,r54,r22,r22,r22,r28,r11,r28,r11,r28,r4,r4,r4,r45,r4,r84,r0,r0,r0,r19,r32,r19,r32,r19,r118,r41,r9,r41,r9,r41,r79,r27,r16,r16]
private theorem match2_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_0.getD (c.val*2+z.val) r0).p) (minimum 2 0 c.val z.val) := by decide +kernel

private def list2_1 : List Certificate := [r54,r33,r22,r33,r22,r28,r11,r28,r74,r55,r4,r45,r4,r12,r12,r29,r0,r29,r0,r19,r32,r19,r5,r99,r5,r41,r9,r34,r79,r34,r79,r27,r16,r27]
private theorem match2_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_1.getD (c.val*2+z.val) r0).p) (minimum 2 1 c.val z.val) := by decide +kernel

private def list2_2 : List Certificate := [r7,r7,r7,r33,r85,r28,r11,r55,r21,r21,r4,r25,r12,r25,r12,r29,r0,r29,r140,r19,r141,r75,r5,r57,r100,r41,r3,r34,r3,r34,r124,r27,r16,r27]
private theorem match2_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_2.getD (c.val*2+z.val) r0).p) (minimum 2 2 c.val z.val) := by decide +kernel

private def list2_3 : List Certificate := [r7,r33,r7,r50,r2,r2,r2,r30,r21,r30,r4,r25,r12,r25,r89,r29,r102,r82,r35,r158,r35,r75,r119,r57,r64,r68,r3,r34,r124,r48,r6,r6,r6,r6]
private theorem match2_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_3.getD (c.val*2+z.val) r0).p) (minimum 2 3 c.val z.val) := by decide +kernel

private def list2_4 : List Certificate := [r7,r15,r15,r24,r2,r24,r2,r30,r21,r30,r90,r25,r142,r106,r89,r159,r102,r82,r35,r107,r23,r108,r23,r214,r64,r52,r76,r52,r76,r48,r6,r6,r6,r6]
private theorem match2_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_4.getD (c.val*2+z.val) r0).p) (minimum 2 4 c.val z.val) := by decide +kernel

private def list2_5 : List Certificate := [r15,r50,r15,r24,r2,r24,r61,r30,r160,r109,r90,r161,r72,r37,r8,r37,r216,r66,r35,r217,r23,r40,r36,r40,r13,r52,r13,r52,r86,r48,r6,r6,r6,r6]
private theorem match2_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_5.getD (c.val*2+z.val) r0).p) (minimum 2 5 c.val z.val) := by decide +kernel

private def list2_6 : List Certificate := [r15,r50,r87,r24,r61,r126,r14,r137,r14,r39,r17,r39,r72,r37,r8,r66,r51,r38,r10,r38,r88,r40,r36,r65,r13,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match2_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_6.getD (c.val*2+z.val) r0).p) (minimum 2 6 c.val z.val) := by decide +kernel

private def list2_7 : List Certificate := [r42,r71,r42,r58,r61,r46,r14,r46,r113,r39,r17,r114,r72,r37,r51,r66,r218,r38,r10,r219,r88,r40,r101,r65,r220,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match2_7 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_7.getD (c.val*2+z.val) r0).p) (minimum 2 7 c.val z.val) := by decide +kernel

private def list2_8 : List Certificate := [r42,r71,r31,r58,r69,r46,r14,r70,r91,r39,r103,r92,r26,r104,r26,r56,r93,r38,r127,r94,r20,r121,r20,r65,r77,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match2_8 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_8.getD (c.val*2+z.val) r0).p) (minimum 2 8 c.val z.val) := by decide +kernel

private def list2_9 : List Certificate := [r139,r111,r31,r112,r69,r46,r91,r70,r49,r92,r49,r63,r26,r63,r93,r56,r59,r94,r59,r60,r20,r60,r77,r60,r77,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match2_9 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list2_9.getD (c.val*2+z.val) r0).p) (minimum 2 9 c.val z.val) := by decide +kernel

theorem case2 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val) := by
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
end Grid63

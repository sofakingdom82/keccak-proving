import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list3_0 : List Certificate := [r54,r131,r22,r22,r22,r28,r11,r28,r11,r172,r4,r4,r4,r45,r147,r84,r0,r148,r0,r19,r32,r19,r32,r211,r118,r41,r9,r41,r9,r41,r79,r27,r16,r27]
private theorem match3_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_0.getD (c.val*2+z.val) r0).p) (minimum 3 0 c.val z.val) := by decide +kernel

private def list3_1 : List Certificate := [r54,r33,r22,r33,r22,r28,r11,r28,r74,r55,r4,r45,r4,r84,r12,r29,r0,r29,r222,r19,r32,r223,r5,r99,r213,r41,r9,r34,r43,r34,r43,r27,r16,r27]
private theorem match3_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_1.getD (c.val*2+z.val) r0).p) (minimum 3 1 c.val z.val) := by decide +kernel

private def list3_2 : List Certificate := [r7,r33,r7,r33,r85,r28,r122,r55,r21,r212,r4,r25,r12,r25,r224,r29,r0,r225,r140,r19,r141,r75,r226,r57,r100,r41,r3,r34,r3,r48,r43,r27,r134,r27]
private theorem match3_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_2.getD (c.val*2+z.val) r0).p) (minimum 3 2 c.val z.val) := by decide +kernel

private def list3_3 : List Certificate := [r7,r33,r85,r50,r2,r123,r2,r30,r21,r30,r227,r25,r12,r228,r89,r29,r102,r82,r35,r158,r35,r229,r119,r57,r64,r68,r3,r125,r43,r48,r6,r6,r6,r6]
private theorem match3_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_3.getD (c.val*2+z.val) r0).p) (minimum 3 3 c.val z.val) := by decide +kernel

private def list3_4 : List Certificate := [r7,r50,r15,r24,r2,r24,r230,r30,r21,r231,r90,r25,r142,r106,r232,r159,r102,r233,r35,r80,r23,r80,r144,r115,r64,r52,r76,r52,r86,r48,r6,r6,r6,r6]
private theorem match3_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_4.getD (c.val*2+z.val) r0).p) (minimum 3 4 c.val z.val) := by decide +kernel

private def list3_5 : List Certificate := [r15,r50,r87,r24,r2,r126,r61,r30,r160,r109,r215,r161,r72,r37,r8,r37,r116,r66,r143,r80,r23,r40,r36,r40,r13,r52,r145,r52,r86,r48,r6,r6,r6,r6]
private theorem match3_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_5.getD (c.val*2+z.val) r0).p) (minimum 3 5 c.val z.val) := by decide +kernel

private def list3_6 : List Certificate := [r15,r71,r87,r24,r61,r126,r14,r137,r14,r39,r17,r39,r72,r37,r51,r66,r51,r38,r10,r38,r88,r40,r146,r65,r13,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match3_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_6.getD (c.val*2+z.val) r0).p) (minimum 3 6 c.val z.val) := by decide +kernel

private def list3_7 : List Certificate := [r42,r71,r149,r58,r61,r46,r14,r46,r113,r39,r103,r114,r72,r104,r51,r66,r128,r38,r127,r129,r88,r166,r101,r65,r130,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match3_7 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_7.getD (c.val*2+z.val) r0).p) (minimum 3 7 c.val z.val) := by decide +kernel

private def list3_8 : List Certificate := [r42,r221,r31,r58,r69,r46,r91,r70,r91,r92,r103,r92,r26,r104,r93,r56,r93,r94,r127,r94,r20,r121,r77,r65,r77,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match3_8 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list3_8.getD (c.val*2+z.val) r0).p) (minimum 3 8 c.val z.val) := by decide +kernel

theorem case3 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val) := by
  fin_cases b
  · exact ⟨_,match3_0 c z⟩
  · exact ⟨_,match3_1 c z⟩
  · exact ⟨_,match3_2 c z⟩
  · exact ⟨_,match3_3 c z⟩
  · exact ⟨_,match3_4 c z⟩
  · exact ⟨_,match3_5 c z⟩
  · exact ⟨_,match3_6 c z⟩
  · exact ⟨_,match3_7 c z⟩
  · exact ⟨_,match3_8 c z⟩
  · simp at bound
  · simp at bound
end
end Grid63

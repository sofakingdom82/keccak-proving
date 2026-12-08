import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list4_0 : List Certificate := [r54,r131,r22,r78,r22,r28,r11,r28,r74,r117,r4,r45,r4,r45,r147,r84,r0,r148,r0,r19,r32,r19,r47,r47,r47,r41,r9,r41,r9,r98,r79,r27,r16,r27]
private theorem match4_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_0.getD (c.val*2+z.val) r0).p) (minimum 4 0 c.val z.val) := by decide +kernel

private def list4_1 : List Certificate := [r54,r33,r22,r33,r132,r28,r11,r55,r74,r55,r4,r45,r12,r84,r12,r29,r0,r29,r95,r19,r95,r105,r5,r47,r47,r41,r9,r34,r43,r34,r43,r27,r16,r27]
private theorem match4_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_1.getD (c.val*2+z.val) r0).p) (minimum 4 1 c.val z.val) := by decide +kernel

private def list4_2 : List Certificate := [r7,r33,r7,r152,r85,r28,r122,r55,r21,r117,r4,r25,r12,r25,r62,r29,r62,r53,r62,r53,r95,r53,r47,r57,r47,r162,r3,r34,r43,r48,r43,r27,r134,r27]
private theorem match4_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_2.getD (c.val*2+z.val) r0).p) (minimum 4 2 c.val z.val) := by decide +kernel

private def list4_3 : List Certificate := [r7,r33,r85,r50,r2,r123,r2,r30,r21,r30,r44,r25,r44,r96,r44,r96,r62,r53,r35,r53,r167,r105,r47,r115,r64,r68,r163,r125,r43,r48,r6,r6,r6,r6]
private theorem match4_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_3.getD (c.val*2+z.val) r0).p) (minimum 4 3 c.val z.val) := by decide +kernel

private def list4_4 : List Certificate := [r15,r50,r15,r24,r2,r24,r97,r30,r97,r73,r44,r73,r44,r73,r62,r96,r116,r53,r35,r80,r23,r80,r144,r115,r168,r52,r76,r52,r86,r48,r6,r6,r6,r6]
private theorem match4_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_4.getD (c.val*2+z.val) r0).p) (minimum 4 4 c.val z.val) := by decide +kernel

private def list4_5 : List Certificate := [r15,r50,r87,r24,r61,r81,r61,r81,r97,r73,r44,r73,r72,r37,r8,r66,r116,r53,r143,r80,r169,r40,r36,r170,r13,r52,r145,r52,r86,r48,r6,r6,r6,r6]
private theorem match4_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_5.getD (c.val*2+z.val) r0).p) (minimum 4 5 c.val z.val) := by decide +kernel

private def list4_6 : List Certificate := [r164,r71,r87,r165,r61,r81,r14,r81,r113,r39,r17,r114,r72,r37,r51,r66,r128,r38,r10,r129,r88,r40,r146,r65,r130,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match4_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_6.getD (c.val*2+z.val) r0).p) (minimum 4 6 c.val z.val) := by decide +kernel

private def list4_7 : List Certificate := [r42,r71,r149,r58,r234,r46,r14,r235,r113,r39,r103,r114,r241,r104,r51,r242,r128,r38,r127,r129,r243,r166,r101,r65,r130,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match4_7 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list4_7.getD (c.val*2+z.val) r0).p) (minimum 4 7 c.val z.val) := by decide +kernel

theorem case4 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val) := by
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
end Grid63

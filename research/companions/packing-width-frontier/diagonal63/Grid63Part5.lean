import Grid63Rows

namespace Grid63
noncomputable section
open CountProfiles DiagonalWitness
private def list5_0 : List Certificate := [r54,r131,r22,r78,r22,r28,r11,r28,r74,r117,r4,r45,r4,r84,r147,r84,r0,r148,r246,r19,r32,r19,r47,r47,r47,r41,r9,r41,r79,r98,r79,r27,r16,r27]
private theorem match5_0 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_0.getD (c.val*2+z.val) r0).p) (minimum 5 0 c.val z.val) := by decide +kernel

private def list5_1 : List Certificate := [r54,r33,r22,r33,r132,r28,r122,r55,r74,r117,r4,r45,r12,r84,r244,r29,r0,r245,r95,r19,r95,r105,r5,r105,r47,r41,r171,r34,r43,r34,r43,r27,r16,r27]
private theorem match5_1 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_1.getD (c.val*2+z.val) r0).p) (minimum 5 1 c.val z.val) := by decide +kernel

private def list5_2 : List Certificate := [r7,r33,r85,r152,r85,r123,r122,r55,r21,r117,r247,r25,r12,r248,r62,r29,r62,r53,r95,r53,r95,r105,r47,r57,r171,r162,r3,r34,r43,r48,r43,r27,r134,r27]
private theorem match5_2 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_2.getD (c.val*2+z.val) r0).p) (minimum 5 2 c.val z.val) := by decide +kernel

private def list5_3 : List Certificate := [r7,r50,r85,r50,r2,r123,r249,r30,r21,r250,r44,r25,r44,r96,r62,r96,r62,r53,r35,r53,r167,r105,r251,r115,r64,r68,r163,r125,r43,r48,r6,r6,r6,r6]
private theorem match5_3 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_3.getD (c.val*2+z.val) r0).p) (minimum 5 3 c.val z.val) := by decide +kernel

private def list5_4 : List Certificate := [r15,r50,r236,r24,r2,r237,r97,r30,r97,r73,r44,r73,r44,r96,r62,r96,r116,r53,r252,r80,r23,r253,r144,r115,r168,r52,r76,r52,r86,r48,r6,r6,r6,r6]
private theorem match5_4 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_4.getD (c.val*2+z.val) r0).p) (minimum 5 4 c.val z.val) := by decide +kernel

private def list5_5 : List Certificate := [r15,r238,r87,r24,r61,r81,r97,r81,r97,r73,r44,r73,r72,r37,r254,r66,r116,r255,r143,r80,r169,r40,r256,r170,r13,r52,r145,r52,r86,r48,r6,r6,r6,r6]
private theorem match5_5 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_5.getD (c.val*2+z.val) r0).p) (minimum 5 5 c.val z.val) := by decide +kernel

private def list5_6 : List Certificate := [r164,r71,r149,r165,r61,r81,r14,r81,r113,r39,r239,r114,r72,r240,r51,r66,r128,r38,r257,r129,r88,r258,r146,r65,r130,r52,r18,r18,r18,r18,r6,r6,r6,r6]
private theorem match5_6 : ∀ (c : Fin 17) (z : Fin 2), Fits ((list5_6.getD (c.val*2+z.val) r0).p) (minimum 5 6 c.val z.val) := by decide +kernel

theorem case5 (b : Fin 11) (c : Fin 17) (z : Fin 2) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val) := by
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
end Grid63

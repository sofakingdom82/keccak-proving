import Grid58Rows

namespace Grid58
noncomputable section
open CountProfiles SecondWitness
private def list2_0 : List Certificate := [r98,r98,r16,r16,r13,r13,r6,r6,r29,r29,r16,r22,r13,r13,r6,r6,r29,r72,r16,r22,r13,r15,r6,r8,r12,r72,r52,r22,r47,r15,r6,r8,r12,r72,r52,r82,r47,r67,r23,r8,r3,r3,r82,r116,r99,r45,r23,r8,r3,r73,r27,r236,r76,r45,r23,r8,r3,r155,r27,r32,r76,r109,r23,r8,r0,r0,r135,r32,r26,r26,r23,r8,r0,r25,r25,r156,r26,r26,r23,r8,r0,r25,r21,r21,r26,r26,r23,r8,r63,r25,r21,r186,r26,r26,r23,r8,r10,r190,r21,r128,r26,r26,r23,r8,r10,r287,r128,r128,r26,r26,r23,r8,r30,r30,r54,r54,r26,r26,r23,r8,r30,r54,r54,r54,r26,r26,r23,r8]
private theorem match2_0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_0.getD (c.val*8+z.val) r0).p) (minimum 2 0 c.val z.val) := by decide +kernel

private def list2_1 : List Certificate := [r98,r60,r16,r132,r13,r13,r6,r6,r29,r60,r16,r22,r13,r15,r6,r6,r29,r72,r104,r22,r13,r15,r6,r8,r12,r33,r52,r93,r47,r15,r53,r8,r151,r33,r52,r116,r99,r67,r23,r8,r3,r73,r82,r55,r171,r45,r23,r8,r3,r155,r27,r55,r76,r109,r23,r8,r14,r61,r135,r32,r76,r109,r23,r8,r0,r61,r56,r156,r26,r26,r23,r8,r0,r25,r56,r34,r26,r26,r23,r8,r63,r25,r21,r34,r26,r26,r23,r8,r223,r190,r21,r34,r26,r26,r23,r8,r10,r100,r128,r34,r26,r26,r23,r8,r120,r100,r128,r34,r26,r26,r23,r8,r30,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_1.getD (c.val*8+z.val) r0).p) (minimum 2 1 c.val z.val) := by decide +kernel

private def list2_2 : List Certificate := [r5,r60,r16,r77,r13,r131,r6,r6,r5,r60,r77,r22,r13,r15,r6,r8,r136,r72,r77,r93,r47,r15,r6,r8,r231,r33,r52,r35,r102,r67,r53,r8,r48,r206,r82,r35,r36,r137,r23,r8,r3,r39,r191,r55,r36,r45,r23,r8,r14,r39,r27,r207,r76,r81,r23,r8,r342,r61,r68,r32,r192,r81,r23,r8,r0,r343,r56,r64,r26,r26,r23,r8,r133,r25,r344,r34,r26,r26,r23,r8,r117,r111,r21,r34,r26,r26,r23,r8,r117,r272,r91,r34,r26,r26,r23,r8,r244,r100,r91,r34,r26,r26,r23,r8,r2,r269,r91,r34,r26,r26,r23,r8,r2,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_2.getD (c.val*8+z.val) r0).p) (minimum 2 2 c.val z.val) := by decide +kernel

private def list2_3 : List Certificate := [r5,r60,r16,r208,r13,r83,r6,r160,r136,r88,r77,r22,r83,r15,r6,r8,r1,r209,r129,r93,r47,r183,r53,r8,r1,r33,r193,r35,r102,r67,r210,r8,r48,r69,r62,r211,r36,r137,r23,r8,r345,r39,r62,r55,r194,r81,r23,r8,r14,r346,r68,r70,r41,r41,r23,r8,r140,r61,r347,r64,r41,r41,r23,r8,r273,r161,r56,r258,r26,r26,r23,r8,r348,r198,r162,r34,r26,r26,r23,r8,r117,r144,r214,r34,r26,r26,r23,r8,r18,r144,r91,r34,r26,r26,r23,r8,r232,r121,r91,r34,r26,r26,r23,r8,r2,r121,r91,r34,r26,r26,r23,r8,r195,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_3.getD (c.val*8+z.val) r0).p) (minimum 2 3 c.val z.val) := by decide +kernel

private def list2_4 : List Certificate := [r5,r88,r77,r74,r13,r212,r6,r84,r17,r49,r129,r74,r83,r15,r84,r8,r1,r49,r37,r213,r102,r101,r53,r8,r350,r69,r37,r35,r196,r101,r86,r8,r48,r351,r62,r65,r36,r197,r23,r8,r163,r39,r352,r70,r66,r81,r23,r8,r254,r187,r68,r353,r41,r41,r23,r8,r354,r255,r188,r64,r41,r41,r23,r8,r164,r355,r256,r189,r26,r26,r23,r8,r4,r198,r356,r34,r26,r26,r23,r8,r199,r144,r214,r34,r26,r26,r23,r8,r145,r233,r91,r34,r26,r26,r23,r8,r145,r121,r91,r34,r26,r26,r23,r8,r92,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_4.getD (c.val*8+z.val) r0).p) (minimum 2 4 c.val z.val) := by decide +kernel

private def list2_5 : List Certificate := [r17,r88,r42,r74,r83,r75,r6,r122,r234,r49,r42,r46,r172,r75,r84,r8,r1,r173,r37,r46,r50,r101,r86,r8,r246,r69,r174,r65,r50,r38,r38,r8,r274,r237,r62,r175,r66,r38,r23,r8,r328,r275,r238,r70,r176,r38,r23,r8,r78,r329,r276,r239,r41,r38,r23,r8,r78,r103,r330,r277,r41,r38,r23,r8,r331,r103,r97,r97,r26,r26,r23,r8,r257,r332,r97,r34,r26,r26,r23,r8,r199,r89,r89,r34,r26,r26,r23,r8,r145,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_5.getD (c.val*8+z.val) r0).p) (minimum 2 5 c.val z.val) := by decide +kernel

private def list2_6 : List Certificate := [r17,r143,r42,r74,r40,r75,r84,r122,r234,r49,r177,r46,r40,r44,r200,r8,r19,r173,r37,r178,r50,r44,r86,r8,r58,r112,r174,r65,r179,r38,r38,r8,r58,r94,r113,r175,r66,r38,r23,r8,r9,r94,r95,r114,r176,r38,r23,r8,r78,r138,r95,r96,r41,r38,r23,r8,r20,r103,r146,r96,r41,r38,r23,r8,r20,r90,r97,r96,r26,r26,r23,r8,r28,r90,r97,r34,r26,r26,r23,r8,r278,r89,r89,r34,r26,r26,r23,r8,r259,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_6.getD (c.val*8+z.val) r0).p) (minimum 2 6 c.val z.val) := by decide +kernel

private def list2_7 : List Certificate := [r59,r143,r42,r461,r40,r75,r51,r51,r235,r105,r177,r46,r215,r44,r51,r8,r19,r463,r106,r178,r50,r462,r51,r8,r58,r112,r464,r107,r179,r38,r38,r8,r218,r94,r113,r465,r108,r38,r23,r8,r201,r138,r95,r114,r108,r38,r23,r8,r78,r180,r146,r96,r41,r38,r23,r8,r20,r103,r130,r96,r41,r38,r23,r8,r333,r90,r97,r96,r26,r26,r23,r8,r219,r334,r97,r34,r26,r26,r23,r8,r219,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_7.getD (c.val*8+z.val) r0).p) (minimum 2 7 c.val z.val) := by decide +kernel

private def list2_8 : List Certificate := [r59,r336,r115,r165,r40,r335,r51,r51,r235,r105,r337,r123,r215,r44,r51,r8,r125,r167,r106,r338,r124,r166,r51,r8,r181,r152,r168,r107,r339,r38,r38,r8,r181,r216,r153,r169,r108,r38,r23,r8,r201,r138,r217,r141,r108,r38,r23,r8,r57,r180,r146,r96,r41,r38,r23,r8,r182,r126,r130,r96,r41,r38,r23,r8,r182,r157,r97,r96,r26,r26,r23,r8,r219,r157,r97,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_8.getD (c.val*8+z.val) r0).p) (minimum 2 8 c.val z.val) := by decide +kernel

private def list2_9 : List Certificate := [r142,r227,r115,r469,r154,r226,r51,r51,r471,r251,r228,r123,r470,r250,r51,r8,r125,r472,r252,r229,r124,r166,r51,r8,r181,r152,r473,r253,r230,r38,r38,r8,r87,r216,r153,r474,r108,r38,r23,r8,r475,r134,r217,r141,r108,r38,r23,r8,r57,r476,r170,r96,r41,r38,r23,r8,r182,r126,r130,r96,r41,r38,r23,r8,r79,r157,r97,r96,r26,r26,r23,r8,r477,r157,r97,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match2_9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list2_9.getD (c.val*8+z.val) r0).p) (minimum 2 9 c.val z.val) := by decide +kernel

theorem case2 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val) := by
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
end Grid58

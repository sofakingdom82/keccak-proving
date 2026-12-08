import Grid58Rows

namespace Grid58
noncomputable section
open CountProfiles SecondWitness
private def list3_0 : List Certificate := [r98,r242,r16,r16,r13,r13,r6,r6,r29,r29,r16,r22,r13,r15,r6,r6,r29,r72,r104,r22,r13,r15,r6,r8,r12,r72,r52,r202,r47,r15,r6,r8,r12,r266,r52,r82,r99,r67,r23,r8,r3,r3,r82,r116,r99,r45,r23,r8,r3,r73,r27,r236,r76,r45,r23,r8,r3,r155,r27,r32,r76,r109,r23,r8,r0,r499,r135,r32,r26,r26,r23,r8,r0,r25,r279,r156,r26,r26,r23,r8,r63,r25,r21,r21,r26,r26,r23,r8,r63,r190,r21,r186,r26,r26,r23,r8,r10,r190,r21,r128,r26,r26,r23,r8,r120,r287,r128,r128,r26,r26,r23,r8,r30,r30,r54,r54,r26,r26,r23,r8,r30,r54,r54,r54,r26,r26,r23,r8]
private theorem match3_0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_0.getD (c.val*8+z.val) r0).p) (minimum 3 0 c.val z.val) := by decide +kernel

private def list3_1 : List Certificate := [r98,r60,r16,r132,r13,r13,r6,r6,r29,r60,r16,r22,r13,r15,r6,r8,r29,r72,r104,r22,r47,r15,r6,r8,r12,r33,r52,r93,r47,r67,r53,r8,r151,r33,r82,r116,r99,r67,r23,r8,r3,r73,r82,r55,r171,r45,r23,r8,r3,r155,r27,r55,r76,r109,r23,r8,r14,r61,r135,r32,r76,r109,r23,r8,r0,r61,r56,r156,r26,r26,r23,r8,r483,r25,r56,r34,r26,r26,r23,r8,r63,r484,r21,r34,r26,r26,r23,r8,r223,r190,r21,r34,r26,r26,r23,r8,r457,r100,r128,r34,r26,r26,r23,r8,r120,r100,r128,r34,r26,r26,r23,r8,r30,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_1.getD (c.val*8+z.val) r0).p) (minimum 3 1 c.val z.val) := by decide +kernel

private def list3_2 : List Certificate := [r5,r60,r16,r77,r13,r131,r6,r6,r5,r243,r77,r22,r13,r15,r6,r8,r136,r72,r224,r93,r47,r15,r53,r8,r231,r33,r52,r35,r102,r67,r53,r8,r48,r206,r82,r35,r36,r137,r23,r8,r3,r39,r191,r55,r36,r81,r23,r8,r14,r39,r68,r207,r76,r81,r23,r8,r342,r61,r68,r64,r192,r81,r23,r8,r500,r343,r56,r64,r26,r26,r23,r8,r133,r501,r344,r34,r26,r26,r23,r8,r117,r111,r21,r34,r26,r26,r23,r8,r486,r272,r91,r34,r26,r26,r23,r8,r244,r100,r91,r34,r26,r26,r23,r8,r2,r269,r91,r34,r26,r26,r23,r8,r2,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_2.getD (c.val*8+z.val) r0).p) (minimum 3 2 c.val z.val) := by decide +kernel

private def list3_3 : List Certificate := [r5,r60,r77,r208,r13,r83,r6,r160,r136,r88,r77,r245,r83,r15,r6,r8,r1,r209,r129,r93,r102,r183,r53,r8,r1,r69,r193,r35,r102,r137,r210,r8,r48,r69,r62,r211,r36,r137,r23,r8,r345,r39,r62,r70,r194,r81,r23,r8,r502,r346,r68,r70,r41,r41,r23,r8,r140,r503,r347,r64,r41,r41,r23,r8,r273,r161,r504,r258,r26,r26,r23,r8,r348,r198,r162,r34,r26,r26,r23,r8,r285,r144,r214,r34,r26,r26,r23,r8,r18,r144,r91,r34,r26,r26,r23,r8,r232,r121,r91,r34,r26,r26,r23,r8,r2,r121,r91,r34,r26,r26,r23,r8,r195,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_3.getD (c.val*8+z.val) r0).p) (minimum 3 3 c.val z.val) := by decide +kernel

private def list3_4 : List Certificate := [r17,r88,r77,r74,r83,r212,r6,r84,r17,r49,r129,r74,r83,r183,r84,r8,r1,r49,r37,r213,r102,r101,r86,r8,r350,r69,r37,r65,r196,r101,r86,r8,r505,r351,r62,r65,r66,r197,r23,r8,r163,r506,r352,r70,r66,r81,r23,r8,r254,r187,r507,r353,r41,r41,r23,r8,r354,r255,r188,r508,r41,r41,r23,r8,r220,r355,r256,r189,r26,r26,r23,r8,r4,r221,r356,r34,r26,r26,r23,r8,r199,r144,r214,r34,r26,r26,r23,r8,r145,r233,r91,r34,r26,r26,r23,r8,r145,r121,r91,r34,r26,r26,r23,r8,r92,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_4.getD (c.val*8+z.val) r0).p) (minimum 3 4 c.val z.val) := by decide +kernel

private def list3_5 : List Certificate := [r17,r88,r42,r74,r83,r75,r84,r122,r234,r49,r42,r46,r172,r75,r84,r8,r488,r173,r37,r46,r50,r101,r86,r8,r246,r237,r174,r65,r50,r38,r38,r8,r274,r237,r238,r175,r66,r38,r23,r8,r328,r275,r238,r239,r176,r38,r23,r8,r78,r329,r276,r239,r41,r38,r23,r8,r78,r103,r330,r277,r41,r38,r23,r8,r220,r103,r97,r97,r26,r26,r23,r8,r257,r221,r97,r34,r26,r26,r23,r8,r85,r89,r89,r34,r26,r26,r23,r8,r85,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_5.getD (c.val*8+z.val) r0).p) (minimum 3 5 c.val z.val) := by decide +kernel

private def list3_6 : List Certificate := [r280,r143,r42,r74,r40,r75,r84,r122,r234,r281,r177,r46,r40,r44,r200,r8,r19,r173,r282,r178,r50,r44,r86,r8,r58,r112,r174,r283,r179,r38,r38,r8,r218,r94,r113,r175,r284,r38,r23,r8,r9,r138,r95,r114,r176,r38,r23,r8,r78,r138,r146,r96,r41,r38,r23,r8,r20,r103,r146,r96,r41,r38,r23,r8,r240,r90,r97,r96,r26,r26,r23,r8,r28,r241,r97,r34,r26,r26,r23,r8,r85,r89,r89,r34,r26,r26,r23,r8,r259,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_6.getD (c.val*8+z.val) r0).p) (minimum 3 6 c.val z.val) := by decide +kernel

private def list3_7 : List Certificate := [r59,r143,r357,r260,r40,r75,r51,r51,r235,r105,r177,r358,r215,r44,r51,r8,r360,r262,r106,r178,r359,r261,r51,r8,r58,r361,r263,r107,r179,r38,r38,r8,r218,r94,r362,r264,r108,r38,r23,r8,r201,r138,r95,r363,r108,r38,r23,r8,r379,r180,r146,r96,r41,r38,r23,r8,r20,r380,r130,r96,r41,r38,r23,r8,r240,r90,r97,r96,r26,r26,r23,r8,r219,r241,r97,r34,r26,r26,r23,r8,r381,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_7.getD (c.val*8+z.val) r0).p) (minimum 3 7 c.val z.val) := by decide +kernel

private def list3_8 : List Certificate := [r490,r336,r115,r165,r489,r335,r51,r51,r235,r492,r337,r123,r215,r491,r51,r8,r125,r167,r493,r338,r124,r166,r51,r8,r181,r152,r168,r494,r339,r38,r38,r8,r495,r216,r153,r169,r108,r38,r23,r8,r201,r496,r217,r141,r108,r38,r23,r8,r57,r180,r497,r96,r41,r38,r23,r8,r182,r126,r130,r96,r41,r38,r23,r8,r498,r157,r97,r96,r26,r26,r23,r8,r219,r157,r97,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match3_8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list3_8.getD (c.val*8+z.val) r0).p) (minimum 3 8 c.val z.val) := by decide +kernel

theorem case3 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val) := by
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
end Grid58

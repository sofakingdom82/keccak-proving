import Grid58Rows

namespace Grid58
noncomputable section
open CountProfiles SecondWitness
private def list1_0 : List Certificate := [r98,r98,r16,r16,r13,r13,r6,r6,r29,r29,r16,r22,r13,r13,r6,r6,r29,r72,r16,r22,r13,r15,r6,r6,r12,r12,r52,r22,r13,r15,r6,r8,r12,r72,r52,r116,r47,r15,r23,r8,r3,r3,r52,r116,r99,r45,r23,r8,r3,r73,r27,r27,r171,r45,r23,r8,r3,r73,r27,r32,r32,r109,r23,r8,r0,r0,r135,r32,r26,r26,r23,r8,r0,r25,r25,r32,r26,r26,r23,r8,r0,r25,r21,r21,r26,r26,r23,r8,r63,r25,r21,r186,r26,r26,r23,r8,r10,r190,r21,r128,r26,r26,r23,r8,r10,r120,r128,r128,r26,r26,r23,r8,r30,r30,r54,r54,r26,r26,r23,r8,r30,r54,r54,r54,r26,r26,r23,r8]
private theorem match1_0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_0.getD (c.val*8+z.val) r0).p) (minimum 1 0 c.val z.val) := by decide +kernel

private def list1_1 : List Certificate := [r98,r60,r16,r16,r13,r13,r6,r6,r29,r60,r16,r22,r13,r15,r6,r6,r29,r60,r104,r22,r13,r15,r6,r8,r12,r33,r33,r93,r47,r15,r6,r8,r12,r33,r52,r93,r99,r67,r23,r8,r3,r73,r191,r55,r55,r45,r23,r8,r3,r14,r27,r55,r171,r45,r23,r8,r14,r61,r27,r32,r192,r109,r23,r8,r0,r61,r56,r32,r26,r26,r23,r8,r0,r25,r56,r34,r26,r26,r23,r8,r63,r25,r21,r34,r26,r26,r23,r8,r223,r190,r21,r34,r26,r26,r23,r8,r10,r100,r128,r34,r26,r26,r23,r8,r120,r100,r128,r34,r26,r26,r23,r8,r30,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_1.getD (c.val*8+z.val) r0).p) (minimum 1 1 c.val z.val) := by decide +kernel

private def list1_2 : List Certificate := [r5,r5,r16,r132,r13,r13,r6,r6,r5,r60,r16,r22,r13,r15,r6,r8,r136,r72,r104,r22,r47,r15,r6,r8,r12,r33,r52,r35,r35,r67,r53,r8,r48,r33,r193,r35,r36,r36,r23,r8,r3,r39,r39,r55,r36,r45,r23,r8,r14,r39,r27,r55,r194,r81,r23,r8,r14,r61,r68,r32,r64,r81,r23,r8,r0,r61,r56,r64,r26,r26,r23,r8,r133,r25,r56,r34,r26,r26,r23,r8,r117,r111,r21,r34,r26,r26,r23,r8,r117,r111,r91,r34,r26,r26,r23,r8,r244,r100,r91,r34,r26,r26,r23,r8,r2,r269,r91,r34,r26,r26,r23,r8,r2,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_2.getD (c.val*8+z.val) r0).p) (minimum 1 2 c.val z.val) := by decide +kernel

private def list1_3 : List Certificate := [r5,r60,r16,r132,r13,r131,r6,r6,r5,r88,r129,r22,r13,r15,r6,r8,r1,r1,r129,r93,r47,r15,r53,r8,r1,r33,r52,r35,r196,r67,r53,r8,r48,r69,r62,r35,r36,r197,r23,r8,r3,r39,r62,r55,r36,r81,r23,r8,r14,r39,r68,r70,r41,r41,r23,r8,r140,r61,r68,r64,r41,r41,r23,r8,r273,r161,r56,r64,r26,r26,r23,r8,r133,r198,r162,r34,r26,r26,r23,r8,r117,r111,r214,r34,r26,r26,r23,r8,r18,r272,r91,r34,r26,r26,r23,r8,r18,r121,r91,r34,r26,r26,r23,r8,r2,r121,r91,r34,r26,r26,r23,r8,r195,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_3.getD (c.val*8+z.val) r0).p) (minimum 1 3 c.val z.val) := by decide +kernel

private def list1_4 : List Certificate := [r5,r17,r290,r74,r13,r131,r6,r160,r17,r49,r49,r74,r172,r15,r6,r8,r1,r49,r37,r37,r172,r101,r53,r8,r1,r69,r37,r35,r65,r101,r86,r8,r48,r69,r62,r65,r36,r66,r23,r8,r163,r39,r62,r70,r66,r81,r23,r8,r254,r187,r68,r70,r41,r41,r23,r8,r140,r255,r188,r64,r41,r41,r23,r8,r164,r161,r256,r189,r26,r26,r23,r8,r4,r198,r162,r34,r26,r26,r23,r8,r199,r203,r214,r34,r26,r26,r23,r8,r18,r233,r91,r34,r26,r26,r23,r8,r232,r121,r91,r34,r26,r26,r23,r8,r92,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_4.getD (c.val*8+z.val) r0).p) (minimum 1 4 c.val z.val) := by decide +kernel

private def list1_5 : List Certificate := [r17,r88,r42,r42,r291,r75,r6,r122,r17,r49,r42,r46,r46,r75,r200,r8,r1,r49,r37,r46,r50,r50,r86,r8,r246,r69,r37,r65,r50,r38,r38,r8,r274,r294,r62,r65,r66,r38,r23,r8,r163,r275,r295,r70,r66,r38,r23,r8,r254,r187,r276,r296,r41,r38,r23,r8,r247,r255,r188,r277,r41,r38,r23,r8,r331,r225,r256,r189,r26,r26,r23,r8,r4,r332,r204,r34,r26,r26,r23,r8,r199,r89,r89,r34,r26,r26,r23,r8,r205,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_5.getD (c.val*8+z.val) r0).p) (minimum 1 5 c.val z.val) := by decide +kernel

private def list1_6 : List Certificate := [r17,r88,r42,r74,r40,r40,r292,r122,r234,r49,r42,r46,r40,r44,r44,r8,r19,r173,r37,r46,r50,r44,r86,r8,r19,r112,r174,r65,r50,r38,r38,r8,r58,r94,r113,r175,r66,r38,r23,r8,r9,r94,r95,r114,r176,r38,r23,r8,r458,r248,r95,r96,r41,r38,r23,r8,r20,r459,r249,r96,r41,r38,r23,r8,r20,r90,r460,r96,r26,r26,r23,r8,r28,r90,r204,r34,r26,r26,r23,r8,r278,r89,r89,r34,r26,r26,r23,r8,r205,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_6.getD (c.val*8+z.val) r0).p) (minimum 1 6 c.val z.val) := by decide +kernel

private def list1_7 : List Certificate := [r59,r143,r42,r74,r40,r75,r51,r51,r59,r105,r177,r46,r40,r44,r51,r8,r19,r105,r106,r178,r50,r44,r51,r8,r58,r112,r106,r107,r179,r38,r38,r8,r466,r94,r113,r107,r108,r38,r23,r8,r9,r467,r95,r114,r108,r38,r23,r8,r201,r180,r468,r96,r41,r38,r23,r8,r20,r180,r130,r96,r41,r38,r23,r8,r333,r90,r130,r96,r26,r26,r23,r8,r28,r334,r130,r34,r26,r26,r23,r8,r278,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_7.getD (c.val*8+z.val) r0).p) (minimum 1 7 c.val z.val) := by decide +kernel

private def list1_8 : List Certificate := [r59,r143,r115,r165,r40,r75,r51,r51,r235,r105,r115,r123,r215,r44,r51,r8,r125,r167,r106,r123,r124,r166,r51,r8,r58,r152,r168,r107,r124,r38,r38,r8,r181,r94,r153,r169,r108,r38,r23,r8,r201,r216,r95,r141,r108,r38,r23,r8,r57,r180,r217,r96,r41,r38,r23,r8,r20,r126,r130,r96,r41,r38,r23,r8,r182,r90,r130,r96,r26,r26,r23,r8,r307,r157,r130,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_8.getD (c.val*8+z.val) r0).p) (minimum 1 8 c.val z.val) := by decide +kernel

private def list1_9 : List Certificate := [r142,r227,r115,r165,r154,r226,r51,r51,r142,r251,r228,r123,r154,r250,r51,r8,r125,r167,r252,r229,r124,r166,r51,r8,r181,r152,r168,r253,r230,r38,r38,r8,r87,r216,r153,r169,r108,r38,r23,r8,r87,r134,r217,r141,r108,r38,r23,r8,r57,r134,r170,r96,r41,r38,r23,r8,r182,r126,r130,r96,r41,r38,r23,r8,r79,r157,r130,r96,r26,r26,r23,r8,r79,r157,r130,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_9.getD (c.val*8+z.val) r0).p) (minimum 1 9 c.val z.val) := by decide +kernel

private def list1_10 : List Certificate := [r142,r227,r449,r312,r154,r226,r51,r51,r314,r251,r228,r450,r313,r250,r51,r8,r452,r315,r252,r229,r451,r166,r51,r8,r181,r453,r316,r253,r230,r38,r38,r8,r87,r216,r454,r317,r108,r38,r23,r8,r318,r134,r217,r141,r108,r38,r23,r8,r455,r319,r170,r96,r41,r38,r23,r8,r182,r456,r130,r96,r41,r38,r23,r8,r79,r157,r130,r96,r26,r26,r23,r8,r320,r157,r130,r34,r26,r26,r23,r8,r127,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match1_10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list1_10.getD (c.val*8+z.val) r0).p) (minimum 1 10 c.val z.val) := by decide +kernel

theorem case1 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val) := by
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
end Grid58

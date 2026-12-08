import Grid58Rows

namespace Grid58
noncomputable section
open CountProfiles SecondWitness
private def list4_0 : List Certificate := [r98,r242,r16,r132,r13,r13,r6,r6,r29,r150,r16,r22,r13,r15,r6,r6,r29,r72,r104,r22,r13,r15,r6,r8,r12,r72,r52,r202,r47,r15,r53,r8,r12,r266,r52,r116,r99,r67,r23,r8,r3,r73,r82,r116,r171,r45,r23,r8,r3,r73,r27,r236,r76,r109,r23,r8,r286,r155,r135,r32,r76,r109,r23,r8,r0,r265,r135,r32,r26,r26,r23,r8,r0,r25,r279,r156,r26,r26,r23,r8,r63,r25,r21,r340,r26,r26,r23,r8,r80,r80,r21,r186,r26,r26,r23,r8,r10,r71,r71,r71,r26,r26,r23,r8,r80,r71,r71,r71,r26,r26,r23,r8,r30,r54,r54,r54,r26,r26,r23,r8,r30,r54,r54,r54,r26,r26,r23,r8]
private theorem match4_0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_0.getD (c.val*8+z.val) r0).p) (minimum 4 0 c.val z.val) := by decide +kernel

private def list4_1 : List Certificate := [r98,r60,r16,r132,r13,r131,r6,r6,r29,r60,r321,r22,r13,r15,r6,r8,r268,r72,r104,r93,r47,r15,r6,r8,r12,r33,r52,r93,r322,r67,r53,r8,r151,r206,r82,r116,r99,r323,r23,r8,r3,r73,r191,r55,r171,r45,r23,r8,r14,r155,r27,r207,r76,r109,r23,r8,r14,r61,r135,r32,r192,r109,r23,r8,r0,r265,r56,r156,r26,r26,r23,r8,r184,r25,r56,r34,r26,r26,r23,r8,r184,r222,r21,r34,r26,r26,r23,r8,r80,r80,r341,r34,r26,r26,r23,r8,r80,r71,r71,r34,r26,r26,r23,r8,r80,r71,r71,r34,r26,r26,r23,r8,r30,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_1.getD (c.val*8+z.val) r0).p) (minimum 4 1 c.val z.val) := by decide +kernel

private def list4_2 : List Certificate := [r5,r60,r16,r208,r13,r131,r6,r160,r136,r243,r77,r22,r324,r15,r6,r8,r136,r209,r224,r93,r47,r325,r53,r8,r231,r33,r193,r35,r102,r67,r210,r8,r48,r206,r82,r211,r36,r137,r23,r8,r382,r39,r191,r55,r194,r81,r23,r8,r14,r383,r68,r207,r76,r81,r23,r8,r43,r43,r384,r64,r192,r81,r23,r8,r43,r147,r56,r385,r26,r26,r23,r8,r184,r147,r148,r34,r26,r26,r23,r8,r117,r111,r148,r34,r26,r26,r23,r8,r80,r222,r91,r34,r26,r26,r23,r8,r80,r71,r71,r34,r26,r26,r23,r8,r2,r71,r71,r34,r26,r26,r23,r8,r195,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_2.getD (c.val*8+z.val) r0).p) (minimum 4 2 c.val z.val) := by decide +kernel

private def list4_3 : List Certificate := [r5,r88,r77,r208,r13,r212,r6,r160,r136,r88,r129,r245,r83,r15,r326,r8,r1,r209,r129,r213,r102,r183,r53,r8,r386,r69,r193,r35,r196,r137,r210,r8,r48,r387,r62,r211,r36,r197,r23,r8,r110,r39,r388,r70,r194,r81,r23,r8,r110,r118,r68,r389,r41,r41,r23,r8,r43,r118,r119,r64,r41,r41,r23,r8,r43,r147,r119,r258,r26,r26,r23,r8,r184,r147,r148,r34,r26,r26,r23,r8,r285,r144,r148,r34,r26,r26,r23,r8,r18,r364,r91,r34,r26,r26,r23,r8,r232,r71,r71,r34,r26,r26,r23,r8,r349,r71,r71,r34,r26,r26,r23,r8,r195,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_3.getD (c.val*8+z.val) r0).p) (minimum 4 3 c.val z.val) := by decide +kernel

private def list4_4 : List Certificate := [r17,r88,r77,r74,r83,r212,r6,r327,r365,r49,r129,r74,r172,r183,r84,r8,r1,r366,r37,r213,r102,r101,r86,r8,r185,r69,r367,r65,r196,r101,r86,r8,r185,r158,r62,r368,r66,r197,r23,r8,r110,r158,r159,r70,r369,r81,r23,r8,r110,r118,r159,r149,r41,r41,r23,r8,r43,r118,r119,r149,r41,r41,r23,r8,r220,r147,r119,r149,r26,r26,r23,r8,r390,r221,r148,r34,r26,r26,r23,r8,r199,r391,r148,r34,r26,r26,r23,r8,r145,r233,r91,r34,r26,r26,r23,r8,r370,r71,r71,r34,r26,r26,r23,r8,r92,r71,r71,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_4.getD (c.val*8+z.val) r0).p) (minimum 4 4 c.val z.val) := by decide +kernel

private def list4_5 : List Certificate := [r17,r371,r42,r74,r83,r75,r84,r122,r139,r49,r372,r46,r172,r75,r200,r8,r139,r173,r37,r373,r50,r101,r86,r8,r185,r237,r174,r65,r374,r38,r38,r8,r185,r158,r238,r175,r66,r38,r23,r8,r110,r158,r159,r239,r176,r38,r23,r8,r78,r118,r159,r149,r41,r38,r23,r8,r392,r103,r119,r149,r41,r38,r23,r8,r220,r393,r97,r97,r26,r26,r23,r8,r257,r221,r97,r34,r26,r26,r23,r8,r85,r89,r89,r34,r26,r26,r23,r8,r394,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_5.getD (c.val*8+z.val) r0).p) (minimum 4 5 c.val z.val) := by decide +kernel

private def list4_6 : List Certificate := [r280,r143,r42,r260,r40,r75,r84,r122,r139,r281,r177,r46,r375,r44,r200,r8,r19,r262,r282,r178,r50,r261,r86,r8,r58,r112,r263,r283,r179,r38,r38,r8,r218,r94,r113,r264,r284,r38,r23,r8,r376,r138,r95,r114,r176,r38,r23,r8,r78,r377,r146,r96,r41,r38,r23,r8,r20,r103,r378,r96,r41,r38,r23,r8,r240,r90,r97,r96,r26,r26,r23,r8,r395,r241,r97,r34,r26,r26,r23,r8,r85,r89,r89,r34,r26,r26,r23,r8,r259,r89,r89,r34,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r31,r31,r31,r31,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_6.getD (c.val*8+z.val) r0).p) (minimum 4 6 c.val z.val) := by decide +kernel

private def list4_7 : List Certificate := [r59,r510,r357,r260,r40,r509,r51,r51,r139,r105,r511,r358,r215,r44,r51,r8,r360,r262,r106,r512,r359,r261,r51,r8,r514,r361,r263,r107,r513,r38,r38,r8,r218,r515,r362,r264,r108,r38,r23,r8,r201,r138,r516,r363,r108,r38,r23,r8,r379,r180,r146,r96,r41,r38,r23,r8,r560,r380,r130,r96,r41,r38,r23,r8,r240,r561,r97,r96,r26,r26,r23,r8,r219,r241,r97,r34,r26,r26,r23,r8,r381,r89,r89,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match4_7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list4_7.getD (c.val*8+z.val) r0).p) (minimum 4 7 c.val z.val) := by decide +kernel

theorem case4 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val) := by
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
end Grid58

import Grid58Rows

namespace Grid58
noncomputable section
open CountProfiles SecondWitness
private def list0_0 : List Certificate := [r98,r98,r16,r16,r13,r13,r6,r6,r98,r150,r16,r16,r13,r13,r6,r6,r98,r150,r16,r22,r13,r15,r6,r6,r12,r12,r104,r22,r13,r15,r6,r8,r12,r151,r104,r202,r47,r15,r6,r8,r12,r73,r73,r202,r99,r45,r23,r8,r151,r73,r27,r27,r99,r45,r23,r8,r398,r73,r27,r32,r32,r45,r23,r8,r0,r0,r27,r32,r26,r26,r23,r8,r0,r25,r25,r32,r26,r26,r23,r8,r0,r25,r21,r21,r26,r26,r23,r8,r399,r25,r21,r21,r26,r26,r23,r8,r10,r400,r21,r186,r26,r26,r23,r8,r10,r120,r21,r186,r26,r26,r23,r8,r120,r54,r54,r54,r26,r26,r23,r8,r120,r54,r54,r54,r26,r26,r23,r8]
private theorem match0_0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_0.getD (c.val*8+z.val) r0).p) (minimum 0 0 c.val z.val) := by decide +kernel

private def list0_1 : List Certificate := [r98,r242,r16,r16,r13,r13,r6,r6,r98,r150,r16,r22,r13,r13,r6,r6,r268,r150,r16,r22,r13,r15,r6,r8,r12,r33,r33,r22,r47,r15,r6,r8,r12,r33,r288,r202,r47,r67,r23,r8,r151,r33,r288,r55,r55,r45,r23,r8,r14,r14,r27,r55,r289,r45,r23,r8,r14,r61,r27,r32,r289,r402,r23,r8,r0,r61,r56,r32,r26,r26,r23,r8,r0,r25,r56,r34,r26,r26,r23,r8,r403,r25,r21,r21,r26,r26,r23,r8,r223,r404,r21,r34,r26,r26,r23,r8,r10,r100,r21,r34,r26,r26,r23,r8,r120,r100,r401,r34,r26,r26,r23,r8,r120,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_1.getD (c.val*8+z.val) r0).p) (minimum 0 1 c.val z.val) := by decide +kernel

private def list0_2 : List Certificate := [r5,r5,r16,r132,r13,r13,r6,r6,r5,r150,r16,r22,r13,r15,r6,r6,r5,r243,r104,r22,r13,r15,r6,r8,r12,r33,r224,r35,r35,r15,r53,r8,r48,r33,r224,r35,r36,r36,r23,r8,r48,r39,r39,r35,r36,r45,r23,r8,r14,r39,r27,r55,r36,r81,r23,r8,r14,r39,r68,r32,r64,r81,r23,r8,r0,r61,r56,r64,r26,r26,r23,r8,r133,r25,r56,r34,r26,r26,r23,r8,r133,r111,r21,r34,r26,r26,r23,r8,r223,r111,r21,r34,r26,r26,r23,r8,r244,r100,r91,r34,r26,r26,r23,r8,r2,r2,r91,r34,r26,r26,r23,r8,r2,r54,r54,r34,r26,r26,r23,r8,r2,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_2.getD (c.val*8+z.val) r0).p) (minimum 0 2 c.val z.val) := by decide +kernel

private def list0_3 : List Certificate := [r5,r405,r16,r132,r13,r131,r6,r6,r5,r150,r290,r22,r13,r15,r6,r8,r1,r1,r104,r245,r47,r15,r6,r8,r1,r33,r69,r35,r406,r67,r53,r8,r1,r69,r62,r35,r36,r407,r23,r8,r48,r39,r62,r55,r36,r45,r23,r8,r14,r39,r27,r70,r41,r41,r23,r8,r140,r61,r68,r32,r41,r41,r23,r8,r0,r161,r56,r64,r26,r26,r23,r8,r133,r25,r162,r34,r26,r26,r23,r8,r410,r111,r21,r34,r26,r26,r23,r8,r18,r411,r91,r34,r26,r26,r23,r8,r18,r100,r91,r34,r26,r26,r23,r8,r2,r121,r91,r34,r26,r26,r23,r8,r2,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_3.getD (c.val*8+z.val) r0).p) (minimum 0 3 c.val z.val) := by decide +kernel

private def list0_4 : List Certificate := [r5,r17,r16,r408,r13,r131,r6,r160,r17,r49,r49,r22,r291,r15,r6,r8,r1,r49,r37,r37,r47,r409,r53,r8,r1,r33,r37,r35,r65,r67,r86,r8,r48,r69,r37,r65,r36,r66,r23,r8,r163,r39,r62,r55,r66,r81,r23,r8,r14,r187,r68,r70,r41,r41,r23,r8,r140,r61,r188,r64,r41,r41,r23,r8,r164,r161,r56,r189,r26,r26,r23,r8,r4,r413,r162,r34,r26,r26,r23,r8,r4,r203,r414,r34,r26,r26,r23,r8,r18,r203,r91,r34,r26,r26,r23,r8,r415,r121,r91,r34,r26,r26,r23,r8,r2,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_4.getD (c.val*8+z.val) r0).p) (minimum 0 4 c.val z.val) := by decide +kernel

private def list0_5 : List Certificate := [r5,r293,r42,r42,r13,r412,r6,r122,r17,r49,r42,r46,r46,r15,r292,r8,r1,r49,r37,r46,r50,r50,r53,r8,r246,r69,r37,r35,r50,r38,r38,r8,r48,r294,r62,r65,r36,r38,r23,r8,r163,r39,r295,r70,r66,r38,r23,r8,r416,r187,r68,r296,r41,r38,r23,r8,r247,r417,r188,r64,r41,r38,r23,r8,r164,r225,r418,r189,r26,r26,r23,r8,r4,r225,r204,r34,r26,r26,r23,r8,r419,r203,r204,r34,r26,r26,r23,r8,r205,r420,r91,r34,r26,r26,r23,r8,r205,r121,r91,r34,r26,r26,r23,r8,r92,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_5.getD (c.val*8+z.val) r0).p) (minimum 0 5 c.val z.val) := by decide +kernel

private def list0_6 : List Certificate := [r17,r293,r42,r297,r40,r40,r6,r122,r421,r49,r42,r46,r40,r44,r44,r8,r1,r422,r37,r46,r40,r44,r86,r8,r19,r69,r423,r65,r50,r38,r38,r8,r298,r112,r62,r424,r66,r38,r23,r8,r9,r299,r113,r70,r425,r38,r23,r8,r9,r248,r300,r114,r41,r38,r23,r8,r247,r248,r249,r301,r41,r38,r23,r8,r302,r225,r249,r189,r26,r26,r23,r8,r28,r303,r204,r34,r26,r26,r23,r8,r28,r270,r204,r34,r26,r26,r23,r8,r205,r270,r91,r34,r26,r26,r23,r8,r426,r121,r91,r34,r26,r26,r23,r8,r92,r92,r91,r34,r26,r26,r23,r8,r92,r54,r54,r34,r26,r26,r23,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_6.getD (c.val*8+z.val) r0).p) (minimum 0 6 c.val z.val) := by decide +kernel

private def list0_7 : List Certificate := [r17,r305,r42,r297,r40,r304,r51,r51,r59,r49,r427,r46,r40,r44,r51,r8,r19,r105,r37,r428,r50,r44,r51,r8,r430,r112,r106,r65,r429,r38,r38,r8,r298,r431,r113,r107,r66,r38,r23,r8,r9,r299,r432,r114,r108,r38,r23,r8,r434,r248,r300,r433,r41,r38,r23,r8,r436,r435,r249,r301,r41,r38,r23,r8,r302,r437,r306,r189,r26,r26,r23,r8,r28,r303,r204,r34,r26,r26,r23,r8,r438,r270,r204,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_7.getD (c.val*8+z.val) r0).p) (minimum 0 7 c.val z.val) := by decide +kernel

private def list0_8 : List Certificate := [r59,r305,r42,r165,r40,r304,r51,r51,r440,r105,r115,r46,r439,r44,r51,r8,r19,r167,r106,r123,r50,r166,r51,r8,r125,r112,r168,r107,r124,r38,r38,r8,r441,r152,r113,r169,r108,r38,r23,r8,r443,r442,r153,r114,r108,r38,r23,r8,r57,r445,r444,r141,r41,r38,r23,r8,r57,r126,r446,r141,r41,r38,r23,r8,r447,r126,r306,r141,r26,r26,r23,r8,r307,r448,r204,r34,r26,r26,r23,r8,r127,r127,r127,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_8.getD (c.val*8+z.val) r0).p) (minimum 0 8 c.val z.val) := by decide +kernel

private def list0_9 : List Certificate := [r59,r227,r115,r165,r40,r226,r51,r51,r142,r105,r228,r123,r154,r44,r51,r8,r125,r167,r106,r229,r124,r166,r51,r8,r308,r152,r168,r107,r230,r38,r38,r8,r87,r309,r153,r169,r108,r38,r23,r8,r87,r134,r310,r141,r108,r38,r23,r8,r57,r134,r170,r141,r41,r38,r23,r8,r311,r126,r170,r141,r41,r38,r23,r8,r79,r271,r170,r141,r26,r26,r23,r8,r79,r271,r170,r34,r26,r26,r23,r8,r127,r127,r127,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_9.getD (c.val*8+z.val) r0).p) (minimum 0 9 c.val z.val) := by decide +kernel

private def list0_10 : List Certificate := [r142,r227,r115,r312,r154,r226,r51,r51,r314,r251,r228,r123,r313,r250,r51,r8,r125,r315,r252,r229,r124,r166,r51,r8,r308,r152,r316,r253,r230,r38,r38,r8,r87,r309,r153,r317,r108,r38,r23,r8,r318,r134,r310,r141,r108,r38,r23,r8,r57,r319,r170,r141,r41,r38,r23,r8,r311,r126,r170,r141,r41,r38,r23,r8,r79,r271,r170,r141,r26,r26,r23,r8,r320,r271,r170,r34,r26,r26,r23,r8,r127,r127,r127,r34,r26,r26,r23,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r11,r11,r11,r11,r11,r11,r11,r8,r7,r7,r7,r7,r7,r7,r7,r7]
private theorem match0_10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((list0_10.getD (c.val*8+z.val) r0).p) (minimum 0 10 c.val z.val) := by decide +kernel

theorem case0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val) := by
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
end Grid58

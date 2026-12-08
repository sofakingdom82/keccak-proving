import Grid59Rows0
import Grid59Rows1
import Grid59Rows2
import Grid59Rows3
import Grid59Rows4
import Grid59Rows5
import Grid59Rows6
import Grid59Rows7
import Grid59Rows8
import Grid59Rows9
import Grid59Rows10

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
private def table0 : List Certificate := [r57,r57,r223,r21,r21,r5,r5,r2,r57,r223,r344,r21,r67,r5,r5,r2,r57,r223,r1,r1,r67,r5,r17,r2,r35,r35,r1,r30,r30,r5,r17,r2,r35,r224,r1,r30,r58,r58,r17,r18,r35,r224,r166,r30,r58,r29,r29,r18,r381,r224,r166,r0,r0,r29,r586,r18,r3,r3,r382,r0,r308,r29,r407,r18,r3,r9,r9,r383,r99,r99,r99,r18,r3,r9,r16,r16,r99,r99,r99,r18,r665,r9,r16,r4,r4,r4,r4,r4,r588,r415,r16,r4,r4,r4,r4,r4,r42,r728,r509,r4,r4,r4,r4,r4,r42,r214,r214,r4,r4,r4,r4,r4,r261,r32,r32,r4,r4,r4,r4,r4,r261,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 1 0 c.val z.val 0) := by decide +kernel
private def table1 : List Certificate := [r57,r223,r132,r21,r21,r5,r5,r2,r25,r25,r132,r21,r67,r5,r17,r2,r25,r344,r1,r346,r67,r5,r17,r2,r25,r510,r1,r30,r204,r133,r17,r2,r35,r224,r511,r30,r58,r133,r72,r18,r62,r62,r166,r512,r58,r29,r72,r18,r62,r85,r85,r0,r514,r29,r72,r18,r3,r85,r95,r0,r308,r407,r72,r18,r3,r9,r95,r68,r68,r99,r72,r18,r309,r9,r16,r68,r99,r99,r72,r18,r781,r415,r16,r4,r4,r4,r4,r4,r416,r310,r509,r4,r4,r4,r4,r4,r42,r310,r61,r4,r4,r4,r4,r4,r261,r214,r61,r4,r4,r4,r4,r4,r19,r19,r32,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 1 1 c.val z.val 0) := by decide +kernel
private def table2 : List Certificate := [r57,r7,r7,r21,r351,r5,r5,r2,r25,r7,r132,r21,r67,r5,r17,r2,r25,r517,r1,r346,r67,r286,r17,r2,r10,r10,r518,r30,r204,r133,r205,r18,r10,r24,r24,r519,r58,r133,r72,r18,r62,r24,r15,r15,r521,r29,r72,r18,r62,r85,r15,r0,r93,r469,r72,r18,r3,r85,r95,r93,r13,r13,r13,r13,r746,r9,r95,r68,r13,r13,r13,r13,r108,r206,r16,r68,r13,r13,r13,r13,r108,r615,r352,r4,r4,r4,r4,r4,r416,r310,r352,r4,r4,r4,r4,r4,r6,r639,r61,r4,r4,r4,r4,r4,r6,r214,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 1 2 c.val z.val 0) := by decide +kernel
private def table3 : List Certificate := [r57,r7,r132,r21,r351,r5,r353,r2,r25,r7,r253,r346,r67,r5,r17,r2,r197,r162,r1,r387,r204,r286,r17,r18,r10,r162,r106,r30,r389,r133,r205,r18,r10,r24,r106,r117,r58,r392,r72,r18,r62,r24,r15,r117,r168,r29,r72,r18,r562,r85,r15,r93,r168,r469,r72,r18,r417,r408,r95,r93,r13,r13,r13,r13,r417,r617,r467,r68,r13,r13,r13,r13,r108,r206,r618,r311,r13,r13,r13,r13,r51,r615,r352,r4,r4,r4,r4,r4,r564,r191,r616,r4,r4,r4,r4,r4,r6,r191,r61,r4,r4,r4,r4,r4,r667,r335,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 1 3 c.val z.val 0) := by decide +kernel
private def table4 : List Certificate := [r297,r7,r56,r1023,r160,r5,r353,r2,r197,r56,r38,r38,r160,r358,r17,r2,r197,r162,r38,r45,r45,r358,r205,r18,r10,r162,r106,r45,r22,r22,r298,r18,r499,r24,r106,r117,r22,r8,r8,r8,r748,r500,r15,r117,r168,r8,r8,r8,r562,r749,r501,r93,r168,r8,r8,r8,r417,r408,r750,r502,r13,r8,r8,r8,r505,r617,r467,r752,r13,r8,r8,r8,r846,r376,r618,r311,r13,r8,r8,r8,r51,r847,r164,r4,r4,r4,r4,r4,r564,r191,r164,r4,r4,r4,r4,r4,r589,r335,r61,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 1 4 c.val z.val 0) := by decide +kernel
private def table5 : List Certificate := [r297,r56,r253,r11,r11,r1030,r217,r2,r197,r56,r38,r11,r69,r69,r217,r210,r645,r162,r38,r45,r69,r87,r87,r18,r754,r646,r106,r45,r22,r87,r298,r18,r172,r755,r647,r117,r22,r8,r8,r8,r172,r96,r756,r648,r168,r8,r8,r8,r39,r96,r237,r758,r785,r8,r8,r8,r850,r591,r237,r136,r13,r8,r8,r8,r363,r851,r36,r136,r13,r8,r8,r8,r363,r100,r852,r136,r13,r8,r8,r8,r592,r100,r164,r4,r4,r4,r4,r4,r291,r12,r12,r4,r4,r4,r4,r4,r291,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 1 5 c.val z.val 0) := by decide +kernel
private def table6 : List Certificate := [r92,r56,r253,r11,r160,r40,r40,r210,r790,r452,r38,r11,r69,r40,r41,r41,r50,r791,r453,r45,r69,r87,r41,r18,r50,r226,r792,r620,r22,r87,r41,r18,r172,r226,r64,r794,r739,r8,r8,r8,r1147,r96,r64,r52,r125,r8,r8,r8,r39,r1148,r237,r52,r125,r8,r8,r8,r364,r180,r1149,r136,r13,r8,r8,r8,r26,r180,r36,r136,r13,r8,r8,r8,r418,r100,r292,r136,r13,r8,r8,r8,r418,r456,r164,r4,r4,r4,r4,r4,r291,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 1 6 c.val z.val 0) := by decide +kernel
private def table7 : List Certificate := [r92,r146,r324,r11,r160,r40,r217,r210,r419,r146,r278,r471,r69,r40,r41,r41,r50,r420,r278,r741,r473,r87,r41,r18,r1158,r226,r421,r481,r810,r476,r41,r18,r172,r1159,r64,r481,r570,r8,r8,r8,r422,r96,r1160,r52,r125,r8,r8,r8,r364,r526,r237,r1162,r125,r8,r8,r8,r855,r180,r423,r136,r13,r8,r8,r8,r26,r856,r292,r136,r13,r8,r8,r8,r418,r100,r292,r136,r13,r8,r8,r8,r63,r456,r164,r4,r4,r4,r4,r4,r858,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 1 7 c.val z.val 0) := by decide +kernel
private def table8 : List Certificate := [r419,r146,r324,r259,r442,r40,r217,r210,r207,r420,r278,r259,r356,r566,r41,r41,r50,r74,r421,r571,r356,r357,r41,r18,r482,r74,r183,r481,r572,r357,r41,r18,r422,r483,r64,r184,r570,r8,r8,r8,r131,r526,r484,r52,r125,r8,r8,r8,r131,r49,r423,r401,r125,r8,r8,r8,r486,r49,r80,r80,r13,r8,r8,r8,r812,r487,r80,r80,r13,r8,r8,r8,r348,r598,r80,r80,r13,r8,r8,r8,r63,r336,r80,r4,r4,r4,r4,r4,r336,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 1 8 c.val z.val 0) := by decide +kernel
private def table9 : List Certificate := [r419,r555,r602,r259,r442,r380,r599,r210,r207,r420,r556,r571,r356,r380,r41,r41,r482,r74,r421,r270,r572,r357,r41,r18,r290,r483,r183,r270,r271,r271,r41,r18,r290,r313,r484,r184,r271,r8,r8,r8,r131,r313,r314,r401,r125,r8,r8,r8,r486,r49,r314,r401,r125,r8,r8,r8,r260,r487,r80,r80,r13,r8,r8,r8,r260,r244,r80,r80,r13,r8,r8,r8,r348,r244,r80,r80,r13,r8,r8,r8,r336,r244,r80,r4,r4,r4,r4,r4,r336,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 1 9 c.val z.val 0) := by decide +kernel
private def table10 : List Certificate := [r828,r555,r602,r1122,r825,r380,r599,r210,r1128,r832,r556,r571,r1125,r829,r41,r41,r482,r1131,r835,r270,r572,r357,r41,r18,r290,r483,r1133,r837,r271,r271,r41,r18,r841,r313,r484,r1135,r271,r8,r8,r8,r1138,r842,r314,r401,r125,r8,r8,r8,r486,r1139,r843,r401,r125,r8,r8,r8,r260,r487,r80,r80,r13,r8,r8,r8,r845,r244,r80,r80,r13,r8,r8,r8,r1141,r244,r80,r80,r13,r8,r8,r8,r336,r244,r80,r4,r4,r4,r4,r4,r336,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table10.getD (c.val*8+z.val) r0).p) (minimum 1 10 c.val z.val 0) := by decide +kernel
theorem slice1T0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val 0) := by
  fin_cases b
  · exact ⟨_,match0 c z⟩
  · exact ⟨_,match1 c z⟩
  · exact ⟨_,match2 c z⟩
  · exact ⟨_,match3 c z⟩
  · exact ⟨_,match4 c z⟩
  · exact ⟨_,match5 c z⟩
  · exact ⟨_,match6 c z⟩
  · exact ⟨_,match7 c z⟩
  · exact ⟨_,match8 c z⟩
  · exact ⟨_,match9 c z⟩
  · exact ⟨_,match10 c z⟩

end
end Grid59

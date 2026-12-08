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
private def table0 : List Certificate := [r57,r57,r582,r21,r21,r5,r5,r2,r57,r223,r582,r21,r67,r5,r17,r2,r57,r143,r1,r714,r67,r5,r17,r2,r35,r143,r1,r30,r716,r286,r17,r2,r35,r143,r299,r30,r58,r719,r458,r18,r381,r224,r166,r300,r58,r29,r586,r18,r381,r449,r166,r0,r234,r29,r212,r18,r3,r1238,r382,r0,r308,r212,r212,r18,r3,r9,r1239,r383,r99,r99,r99,r18,r665,r9,r16,r1188,r99,r99,r99,r18,r202,r415,r16,r4,r4,r4,r4,r4,r202,r415,r509,r4,r4,r4,r4,r4,r42,r728,r509,r4,r4,r4,r4,r4,r42,r214,r543,r4,r4,r4,r4,r4,r261,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 3 0 c.val z.val 0) := by decide +kernel
private def table1 : List Certificate := [r57,r223,r132,r21,r541,r5,r5,r2,r25,r344,r132,r21,r67,r5,r17,r2,r25,r143,r1,r346,r67,r286,r17,r2,r35,r143,r299,r30,r204,r133,r458,r18,r381,r224,r299,r300,r58,r133,r72,r18,r62,r449,r166,r300,r234,r29,r72,r18,r62,r85,r382,r0,r234,r212,r72,r18,r3,r85,r95,r383,r308,r212,r72,r18,r1241,r9,r95,r68,r99,r99,r72,r18,r309,r875,r16,r68,r99,r99,r72,r18,r202,r415,r1193,r4,r4,r4,r4,r4,r416,r310,r509,r4,r4,r4,r4,r4,r42,r1142,r61,r4,r4,r4,r4,r4,r261,r214,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 3 1 c.val z.val 0) := by decide +kernel
private def table2 : List Certificate := [r57,r7,r132,r21,r198,r5,r538,r2,r25,r7,r669,r198,r67,r5,r17,r2,r613,r143,r1,r671,r204,r286,r17,r18,r10,r510,r299,r30,r673,r133,r205,r18,r10,r24,r511,r300,r58,r676,r72,r18,r62,r24,r15,r512,r234,r29,r72,r18,r1242,r85,r15,r93,r514,r212,r72,r18,r1243,r878,r95,r93,r13,r13,r13,r13,r746,r1244,r879,r68,r13,r13,r13,r13,r108,r206,r1245,r881,r13,r13,r13,r13,r691,r615,r352,r4,r4,r4,r4,r4,r416,r1200,r616,r4,r4,r4,r4,r4,r6,r639,r61,r4,r4,r4,r4,r4,r667,r464,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 3 2 c.val z.val 0) := by decide +kernel
private def table3 : List Certificate := [r297,r7,r132,r198,r351,r5,r181,r2,r197,r517,r253,r198,r681,r181,r17,r2,r197,r162,r518,r387,r204,r684,r205,r18,r10,r162,r106,r519,r389,r133,r640,r18,r1247,r24,r106,r117,r521,r392,r72,r18,r1248,r884,r15,r117,r168,r469,r72,r18,r562,r1249,r885,r93,r168,r212,r72,r18,r417,r408,r1250,r887,r13,r13,r13,r13,r890,r617,r467,r1252,r13,r13,r13,r13,r583,r891,r618,r311,r13,r13,r13,r13,r51,r531,r892,r4,r4,r4,r4,r4,r564,r191,r616,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 3 3 c.val z.val 0) := by decide +kernel
private def table4 : List Certificate := [r297,r56,r253,r198,r160,r181,r353,r2,r197,r56,r38,r387,r160,r181,r692,r544,r1256,r162,r38,r45,r389,r358,r205,r18,r1257,r894,r106,r45,r22,r392,r298,r18,r499,r1258,r895,r117,r22,r8,r8,r8,r748,r500,r1259,r897,r168,r8,r8,r8,r901,r749,r501,r1261,r574,r8,r8,r8,r227,r902,r750,r502,r13,r8,r8,r8,r227,r532,r903,r752,r13,r8,r8,r8,r583,r376,r533,r311,r13,r8,r8,r8,r213,r531,r164,r4,r4,r4,r4,r4,r774,r701,r164,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 3 4 c.val z.val 0) := by decide +kernel
private def table5 : List Certificate := [r627,r56,r253,r11,r160,r181,r217,r210,r337,r452,r38,r11,r69,r358,r217,r210,r337,r338,r453,r45,r69,r87,r298,r18,r754,r338,r339,r620,r22,r87,r298,r18,r172,r755,r339,r340,r773,r8,r8,r8,r528,r96,r756,r340,r1211,r8,r8,r8,r39,r283,r237,r758,r574,r8,r8,r8,r227,r283,r529,r136,r13,r8,r8,r8,r363,r532,r36,r136,r13,r8,r8,r8,r775,r100,r533,r136,r13,r8,r8,r8,r213,r776,r164,r4,r4,r4,r4,r4,r291,r12,r12,r4,r4,r4,r4,r4,r702,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 3 5 c.val z.val 0) := by decide +kernel
private def table6 : List Certificate := [r92,r763,r628,r11,r160,r40,r217,r210,r337,r452,r764,r471,r69,r40,r41,r41,r50,r338,r453,r320,r473,r87,r41,r18,r576,r226,r339,r320,r321,r476,r41,r18,r172,r577,r64,r340,r321,r8,r8,r8,r528,r96,r578,r52,r125,r8,r8,r8,r364,r283,r237,r580,r125,r8,r8,r8,r630,r180,r529,r136,r13,r8,r8,r8,r26,r631,r292,r136,r13,r8,r8,r8,r418,r100,r292,r136,r13,r8,r8,r8,r703,r456,r164,r4,r4,r4,r4,r4,r633,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 3 6 c.val z.val 0) := by decide +kernel
private def table7 : List Certificate := [r419,r146,r324,r906,r704,r40,r217,r210,r911,r420,r278,r471,r908,r566,r41,r41,r50,r915,r421,r320,r473,r912,r41,r18,r576,r226,r918,r481,r321,r476,r41,r18,r422,r577,r64,r920,r570,r8,r8,r8,r958,r526,r578,r52,r125,r8,r8,r8,r364,r959,r423,r580,r125,r8,r8,r8,r630,r180,r960,r136,r13,r8,r8,r8,r626,r631,r292,r136,r13,r8,r8,r8,r962,r772,r292,r136,r13,r8,r8,r8,r63,r456,r164,r4,r4,r4,r4,r4,r633,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 3 7 c.val z.val 0) := by decide +kernel
private def table8 : List Certificate := [r419,r1218,r863,r259,r442,r1215,r859,r210,r207,r420,r1222,r571,r356,r566,r41,r41,r482,r74,r421,r1225,r572,r357,r41,r18,r1230,r483,r183,r481,r1227,r357,r41,r18,r422,r1232,r484,r184,r570,r8,r8,r8,r131,r526,r1233,r401,r125,r8,r8,r8,r486,r49,r423,r401,r125,r8,r8,r8,r1236,r487,r80,r80,r13,r8,r8,r8,r626,r1237,r80,r80,r13,r8,r8,r8,r348,r598,r80,r80,r13,r8,r8,r8,r336,r336,r80,r4,r4,r4,r4,r4,r336,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 3 8 c.val z.val 0) := by decide +kernel
theorem slice3T0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val 0) := by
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
  · simp at bound
  · simp at bound

end
end Grid59

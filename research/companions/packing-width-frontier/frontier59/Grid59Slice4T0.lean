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
private def table0 : List Certificate := [r57,r223,r582,r21,r541,r5,r5,r2,r57,r223,r582,r21,r67,r5,r17,r2,r779,r143,r1,r714,r67,r5,r17,r2,r35,r143,r1,r30,r716,r286,r17,r18,r35,r224,r299,r30,r58,r719,r458,r18,r381,r224,r166,r300,r58,r29,r586,r18,r777,r449,r382,r0,r234,r29,r212,r18,r3,r710,r382,r383,r308,r212,r212,r18,r3,r9,r711,r383,r99,r99,r99,r18,r665,r9,r16,r634,r99,r99,r99,r18,r202,r415,r16,r4,r4,r4,r4,r4,r202,r98,r98,r4,r4,r4,r4,r4,r42,r98,r98,r4,r4,r4,r4,r4,r261,r98,r543,r4,r4,r4,r4,r4,r261,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 4 0 c.val z.val 0) := by decide +kernel
private def table1 : List Certificate := [r57,r223,r132,r21,r541,r5,r538,r2,r25,r344,r132,r346,r67,r5,r17,r2,r25,r143,r1,r346,r204,r286,r17,r2,r35,r510,r299,r30,r204,r133,r458,r18,r381,r224,r511,r300,r58,r133,r72,r18,r62,r449,r166,r512,r234,r29,r72,r18,r62,r85,r382,r0,r514,r212,r72,r18,r3,r710,r95,r383,r308,r212,r72,r18,r489,r9,r711,r68,r99,r99,r72,r18,r489,r304,r16,r68,r99,r99,r72,r18,r202,r304,r426,r4,r4,r4,r4,r4,r416,r98,r98,r4,r4,r4,r4,r4,r877,r98,r61,r4,r4,r4,r4,r4,r261,r98,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 4 1 c.val z.val 0) := by decide +kernel
private def table2 : List Certificate := [r297,r7,r132,r21,r351,r5,r538,r2,r25,r517,r669,r198,r67,r731,r17,r2,r613,r143,r518,r671,r204,r286,r205,r18,r10,r510,r299,r519,r673,r133,r205,r18,r964,r24,r511,r300,r521,r676,r72,r18,r62,r965,r15,r512,r234,r469,r72,r18,r285,r85,r966,r93,r514,r212,r72,r18,r285,r342,r95,r968,r13,r13,r13,r13,r489,r342,r268,r68,r13,r13,r13,r13,r108,r304,r268,r634,r13,r13,r13,r13,r691,r304,r268,r4,r4,r4,r4,r4,r924,r98,r426,r4,r4,r4,r4,r4,r6,r98,r61,r4,r4,r4,r4,r4,r667,r464,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 4 2 c.val z.val 0) := by decide +kernel
private def table3 : List Certificate := [r297,r7,r253,r198,r351,r5,r353,r2,r197,r517,r253,r387,r681,r181,r17,r544,r972,r162,r518,r387,r389,r684,r205,r18,r10,r973,r106,r519,r389,r392,r640,r18,r427,r24,r974,r117,r521,r392,r72,r18,r427,r428,r15,r976,r168,r469,r72,r18,r285,r428,r429,r93,r978,r212,r72,r18,r285,r342,r429,r430,r13,r13,r13,r13,r489,r342,r268,r430,r13,r13,r13,r13,r583,r304,r268,r311,r13,r13,r13,r13,r982,r531,r426,r4,r4,r4,r4,r4,r564,r98,r426,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 4 3 c.val z.val 0) := by decide +kernel
private def table4 : List Certificate := [r627,r56,r253,r198,r160,r181,r353,r2,r197,r925,r38,r387,r160,r358,r692,r544,r491,r162,r926,r45,r389,r358,r298,r18,r491,r492,r106,r928,r22,r392,r298,r18,r427,r492,r493,r117,r773,r8,r8,r8,r427,r428,r493,r494,r168,r8,r8,r8,r285,r428,r429,r494,r574,r8,r8,r8,r227,r342,r429,r430,r13,r8,r8,r8,r983,r532,r268,r430,r13,r8,r8,r8,r583,r984,r533,r311,r13,r8,r8,r8,r213,r531,r164,r4,r4,r4,r4,r4,r774,r701,r164,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 4 4 c.val z.val 0) := by decide +kernel
private def table5 : List Certificate := [r627,r56,r628,r11,r160,r181,r217,r210,r337,r452,r38,r935,r69,r358,r217,r210,r491,r338,r453,r45,r937,r87,r298,r18,r491,r492,r339,r620,r22,r940,r298,r18,r172,r492,r493,r340,r457,r8,r8,r8,r528,r96,r493,r494,r457,r8,r8,r8,r986,r283,r237,r494,r457,r8,r8,r8,r227,r987,r529,r136,r13,r8,r8,r8,r363,r532,r988,r136,r13,r8,r8,r8,r775,r100,r533,r136,r13,r8,r8,r8,r990,r776,r164,r4,r4,r4,r4,r4,r291,r12,r12,r4,r4,r4,r4,r4,r702,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 4 5 c.val z.val 0) := by decide +kernel
private def table6 : List Certificate := [r945,r763,r628,r11,r704,r40,r217,r210,r337,r949,r764,r471,r69,r946,r41,r41,r50,r338,r951,r320,r473,r87,r41,r18,r576,r226,r339,r952,r321,r476,r41,r18,r953,r577,r64,r340,r457,r8,r8,r8,r528,r954,r578,r52,r125,r8,r8,r8,r364,r283,r955,r580,r125,r8,r8,r8,r630,r180,r529,r136,r13,r8,r8,r8,r991,r631,r292,r136,r13,r8,r8,r8,r418,r992,r292,r136,r13,r8,r8,r8,r703,r456,r164,r4,r4,r4,r4,r4,r633,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 4 6 c.val z.val 0) := by decide +kernel
private def table7 : List Certificate := [r419,r146,r1269,r906,r704,r40,r1265,r210,r911,r420,r278,r1273,r908,r566,r41,r41,r1279,r915,r421,r320,r1276,r912,r41,r18,r576,r1282,r918,r481,r321,r476,r41,r18,r422,r577,r1284,r920,r457,r8,r8,r8,r958,r526,r578,r1286,r125,r8,r8,r8,r1401,r959,r423,r580,r125,r8,r8,r8,r630,r1402,r960,r136,r13,r8,r8,r8,r626,r631,r292,r136,r13,r8,r8,r8,r962,r772,r292,r136,r13,r8,r8,r8,r1404,r456,r164,r4,r4,r4,r4,r4,r633,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 4 7 c.val z.val 0) := by decide +kernel
theorem slice4T0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val 0) := by
  fin_cases b
  · exact ⟨_,match0 c z⟩
  · exact ⟨_,match1 c z⟩
  · exact ⟨_,match2 c z⟩
  · exact ⟨_,match3 c z⟩
  · exact ⟨_,match4 c z⟩
  · exact ⟨_,match5 c z⟩
  · exact ⟨_,match6 c z⟩
  · exact ⟨_,match7 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound

end
end Grid59

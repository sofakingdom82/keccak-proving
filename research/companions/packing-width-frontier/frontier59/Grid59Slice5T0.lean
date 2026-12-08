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
private def table0 : List Certificate := [r57,r223,r582,r21,r541,r5,r5,r2,r57,r344,r582,r21,r67,r5,r17,r2,r779,r143,r1,r714,r67,r286,r17,r2,r35,r143,r299,r30,r716,r286,r458,r18,r35,r224,r299,r300,r58,r719,r458,r18,r381,r449,r166,r300,r234,r29,r586,r18,r777,r449,r382,r0,r234,r212,r212,r18,r3,r710,r1413,r383,r308,r212,r212,r18,r3,r9,r711,r383,r99,r99,r99,r18,r665,r993,r16,r634,r99,r99,r99,r18,r202,r415,r16,r4,r4,r4,r4,r4,r963,r98,r98,r4,r4,r4,r4,r4,r42,r98,r1189,r4,r4,r4,r4,r4,r261,r98,r543,r4,r4,r4,r4,r4,r261,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 5 0 c.val z.val 0) := by decide +kernel
private def table1 : List Certificate := [r57,r1190,r132,r21,r541,r5,r538,r2,r25,r344,r669,r346,r67,r5,r17,r2,r613,r143,r1,r671,r204,r286,r17,r18,r35,r510,r299,r30,r673,r133,r458,r18,r381,r1405,r511,r300,r58,r676,r72,r18,r62,r449,r1406,r512,r234,r29,r72,r18,r777,r85,r382,r1408,r514,r212,r72,r18,r3,r710,r95,r383,r1410,r212,r72,r18,r489,r993,r711,r68,r99,r99,r72,r18,r489,r304,r16,r634,r99,r99,r72,r18,r963,r304,r426,r4,r4,r4,r4,r4,r416,r98,r426,r4,r4,r4,r4,r4,r877,r98,r61,r4,r4,r4,r4,r4,r261,r995,r61,r4,r4,r4,r4,r4,r19,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 5 1 c.val z.val 0) := by decide +kernel
private def table2 : List Certificate := [r297,r7,r132,r198,r351,r5,r538,r2,r1289,r517,r669,r198,r681,r731,r17,r2,r613,r1290,r518,r671,r204,r684,r205,r18,r10,r510,r1291,r519,r673,r133,r1196,r18,r964,r24,r511,r1293,r521,r676,r72,r18,r1414,r965,r15,r512,r1295,r469,r72,r18,r285,r1415,r966,r93,r514,r212,r72,r18,r285,r342,r1416,r968,r13,r13,r13,r13,r489,r342,r268,r1418,r13,r13,r13,r13,r1419,r304,r268,r634,r13,r13,r13,r13,r691,r304,r426,r4,r4,r4,r4,r4,r924,r98,r426,r4,r4,r4,r4,r4,r6,r995,r61,r4,r4,r4,r4,r4,r667,r464,r61,r4,r4,r4,r4,r4,r883,r32,r32,r4,r4,r4,r4,r4,r530,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 5 2 c.val z.val 0) := by decide +kernel
private def table3 : List Certificate := [r297,r1301,r253,r198,r351,r181,r353,r2,r197,r517,r1302,r387,r681,r181,r692,r544,r972,r162,r518,r1304,r389,r684,r205,r18,r1309,r973,r106,r519,r1306,r392,r640,r18,r427,r1313,r974,r117,r521,r1310,r72,r18,r427,r428,r1316,r976,r168,r469,r72,r18,r285,r428,r429,r1318,r978,r212,r72,r18,r1420,r342,r429,r430,r13,r13,r13,r13,r489,r1421,r268,r430,r13,r13,r13,r13,r583,r304,r1422,r311,r13,r13,r13,r13,r982,r531,r426,r4,r4,r4,r4,r4,r564,r1322,r426,r4,r4,r4,r4,r4,r402,r335,r61,r4,r4,r4,r4,r4,r1255,r335,r61,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4,r277,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 5 3 c.val z.val 0) := by decide +kernel
private def table4 : List Certificate := [r627,r56,r253,r1323,r160,r181,r353,r1203,r1328,r925,r38,r387,r1325,r358,r692,r544,r491,r1332,r926,r45,r389,r1329,r298,r18,r491,r492,r1336,r928,r22,r392,r298,r18,r427,r492,r493,r1339,r773,r8,r8,r8,r1424,r428,r493,r494,r1341,r8,r8,r8,r285,r1425,r429,r494,r574,r8,r8,r8,r227,r342,r1426,r430,r13,r8,r8,r8,r983,r532,r268,r430,r13,r8,r8,r8,r1429,r984,r533,r311,r13,r8,r8,r8,r213,r1430,r164,r4,r4,r4,r4,r4,r774,r701,r164,r4,r4,r4,r4,r4,r1345,r335,r61,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 5 4 c.val z.val 0) := by decide +kernel
private def table5 : List Certificate := [r627,r1349,r628,r11,r160,r1346,r217,r210,r337,r452,r1354,r935,r69,r358,r1350,r210,r491,r338,r453,r1358,r937,r87,r298,r18,r1364,r492,r339,r620,r1361,r940,r298,r18,r172,r1367,r493,r340,r457,r8,r8,r8,r528,r96,r1369,r494,r457,r8,r8,r8,r986,r283,r237,r1371,r457,r8,r8,r8,r1431,r987,r529,r136,r13,r8,r8,r8,r363,r1432,r988,r136,r13,r8,r8,r8,r775,r100,r533,r136,r13,r8,r8,r8,r990,r776,r164,r4,r4,r4,r4,r4,r1434,r12,r12,r4,r4,r4,r4,r4,r702,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 5 5 c.val z.val 0) := by decide +kernel
private def table6 : List Certificate := [r945,r763,r628,r1377,r704,r40,r217,r210,r1384,r949,r764,r471,r1381,r946,r41,r41,r50,r1388,r951,r320,r473,r1385,r41,r18,r576,r226,r1391,r952,r321,r476,r41,r18,r953,r577,r64,r1393,r457,r8,r8,r8,r1397,r954,r578,r52,r125,r8,r8,r8,r364,r1398,r955,r580,r125,r8,r8,r8,r630,r180,r1399,r136,r13,r8,r8,r8,r991,r631,r292,r136,r13,r8,r8,r8,r1435,r992,r292,r136,r13,r8,r8,r8,r703,r456,r164,r4,r4,r4,r4,r4,r633,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 5 6 c.val z.val 0) := by decide +kernel
theorem slice5T0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val 0) := by
  fin_cases b
  · exact ⟨_,match0 c z⟩
  · exact ⟨_,match1 c z⟩
  · exact ⟨_,match2 c z⟩
  · exact ⟨_,match3 c z⟩
  · exact ⟨_,match4 c z⟩
  · exact ⟨_,match5 c z⟩
  · exact ⟨_,match6 c z⟩
  · simp at bound
  · simp at bound
  · simp at bound
  · simp at bound

end
end Grid59

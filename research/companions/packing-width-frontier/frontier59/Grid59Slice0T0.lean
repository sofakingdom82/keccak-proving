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
private def table0 : List Certificate := [r57,r57,r223,r21,r21,r5,r5,r2,r57,r57,r344,r21,r21,r5,r5,r2,r57,r223,r1,r1,r67,r5,r17,r2,r35,r35,r1,r30,r30,r5,r17,r2,r35,r224,r1,r30,r58,r58,r17,r2,r35,r224,r166,r30,r58,r29,r29,r18,r1003,r224,r166,r0,r0,r29,r586,r18,r3,r3,r166,r0,r308,r29,r407,r18,r3,r9,r9,r0,r308,r407,r407,r18,r3,r9,r16,r16,r308,r407,r407,r18,r1008,r9,r16,r4,r4,r4,r4,r4,r588,r1009,r16,r4,r4,r4,r4,r4,r42,r42,r1010,r4,r4,r4,r4,r4,r42,r214,r214,r4,r4,r4,r4,r4,r42,r214,r543,r4,r4,r4,r4,r4,r1013,r214,r543,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 0 0 c.val z.val 0) := by decide +kernel
private def table1 : List Certificate := [r57,r57,r132,r21,r21,r5,r5,r2,r25,r25,r132,r21,r67,r5,r5,r2,r25,r344,r1,r1,r67,r5,r17,r2,r25,r997,r1,r30,r30,r133,r17,r2,r35,r224,r998,r30,r58,r58,r72,r18,r62,r62,r166,r999,r58,r29,r29,r18,r62,r85,r85,r0,r1001,r29,r72,r18,r3,r85,r95,r0,r308,r407,r72,r18,r3,r9,r95,r68,r68,r407,r72,r18,r309,r9,r16,r68,r1017,r407,r72,r18,r309,r1019,r16,r4,r4,r4,r4,r4,r588,r310,r1020,r4,r4,r4,r4,r4,r42,r310,r61,r4,r4,r4,r4,r4,r42,r214,r61,r4,r4,r4,r4,r4,r19,r19,r61,r4,r4,r4,r4,r4,r19,r1014,r61,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 0 1 c.val z.val 0) := by decide +kernel
private def table2 : List Certificate := [r57,r7,r7,r21,r351,r5,r5,r2,r25,r7,r132,r21,r67,r5,r17,r2,r25,r7,r1,r346,r67,r5,r17,r2,r10,r10,r1,r30,r204,r133,r17,r18,r10,r24,r24,r30,r58,r133,r72,r18,r10,r24,r15,r15,r58,r29,r72,r18,r62,r24,r15,r0,r93,r29,r72,r18,r3,r85,r15,r93,r13,r13,r13,r13,r1436,r9,r95,r68,r13,r13,r13,r13,r309,r206,r16,r68,r13,r13,r13,r13,r781,r206,r352,r4,r4,r4,r4,r4,r1022,r310,r352,r4,r4,r4,r4,r4,r6,r639,r61,r4,r4,r4,r4,r4,r6,r214,r61,r4,r4,r4,r4,r4,r19,r464,r61,r4,r4,r4,r4,r4,r19,r464,r61,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 0 2 c.val z.val 0) := by decide +kernel
private def table3 : List Certificate := [r57,r7,r132,r21,r351,r5,r353,r2,r25,r7,r132,r346,r67,r5,r17,r2,r197,r162,r1,r346,r204,r286,r17,r2,r10,r162,r106,r30,r204,r133,r205,r18,r10,r24,r106,r117,r58,r133,r72,r18,r62,r24,r15,r117,r168,r29,r72,r18,r1437,r85,r15,r0,r168,r1015,r72,r18,r3,r408,r95,r93,r13,r13,r13,r13,r1024,r9,r467,r68,r13,r13,r13,r13,r1025,r206,r16,r311,r13,r13,r13,r13,r51,r1026,r352,r4,r4,r4,r4,r4,r51,r191,r1027,r4,r4,r4,r4,r4,r6,r191,r61,r4,r4,r4,r4,r4,r1029,r464,r61,r4,r4,r4,r4,r4,r19,r277,r61,r4,r4,r4,r4,r4,r277,r277,r61,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 0 3 c.val z.val 0) := by decide +kernel
private def table4 : List Certificate := [r782,r7,r56,r21,r351,r5,r353,r2,r25,r56,r38,r38,r67,r731,r17,r2,r197,r56,r38,r45,r45,r286,r205,r18,r10,r162,r38,r45,r22,r22,r205,r18,r499,r24,r106,r45,r22,r8,r8,r8,r62,r500,r15,r117,r22,r8,r8,r8,r1437,r85,r501,r93,r168,r8,r8,r8,r1033,r408,r95,r502,r13,r8,r8,r8,r505,r1034,r467,r68,r13,r8,r8,r8,r505,r376,r1035,r311,r13,r8,r8,r8,r51,r376,r164,r4,r4,r4,r4,r4,r1037,r191,r164,r4,r4,r4,r4,r4,r589,r1038,r61,r4,r4,r4,r4,r4,r589,r464,r61,r4,r4,r4,r4,r4,r277,r277,r61,r4,r4,r4,r4,r4,r277,r277,r61,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 0 4 c.val z.val 0) := by decide +kernel
private def table5 : List Certificate := [r782,r7,r783,r11,r11,r5,r353,r2,r197,r56,r38,r11,r69,r69,r17,r210,r645,r162,r38,r11,r69,r87,r87,r18,r10,r646,r106,r45,r22,r87,r640,r18,r499,r24,r647,r117,r22,r8,r8,r8,r1042,r500,r15,r648,r168,r8,r8,r8,r39,r1043,r501,r93,r785,r8,r8,r8,r39,r591,r1044,r502,r13,r8,r8,r8,r505,r591,r36,r1046,r13,r8,r8,r8,r1049,r376,r36,r311,r13,r8,r8,r8,r592,r1050,r164,r4,r4,r4,r4,r4,r592,r12,r12,r4,r4,r4,r4,r4,r589,r12,r12,r4,r4,r4,r4,r4,r1052,r12,r12,r4,r4,r4,r4,r4,r277,r12,r12,r4,r4,r4,r4,r4,r277,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 0 5 c.val z.val 0) := by decide +kernel
private def table6 : List Certificate := [r92,r56,r783,r11,r787,r40,r40,r2,r92,r1053,r38,r11,r69,r40,r41,r41,r645,r162,r1054,r45,r69,r40,r41,r18,r793,r646,r106,r1056,r22,r87,r41,r18,r593,r795,r647,r117,r739,r8,r8,r8,r593,r654,r796,r648,r125,r8,r8,r8,r39,r654,r655,r798,r125,r8,r8,r8,r802,r591,r655,r656,r13,r8,r8,r8,r26,r803,r36,r656,r13,r8,r8,r8,r26,r740,r804,r311,r13,r8,r8,r8,r592,r740,r164,r4,r4,r4,r4,r4,r1063,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 0 6 c.val z.val 0) := by decide +kernel
private def table7 : List Certificate := [r92,r56,r324,r11,r787,r40,r806,r210,r790,r146,r38,r1064,r69,r40,r41,r41,r1069,r791,r278,r45,r1066,r87,r41,r18,r793,r1073,r792,r741,r22,r1070,r41,r18,r593,r795,r1076,r794,r739,r8,r8,r8,r1080,r654,r796,r1078,r125,r8,r8,r8,r1084,r1083,r655,r798,r125,r8,r8,r8,r802,r1087,r1085,r656,r13,r8,r8,r8,r26,r803,r1088,r656,r13,r8,r8,r8,r1090,r740,r804,r311,r13,r8,r8,r8,r63,r1091,r164,r4,r4,r4,r4,r4,r63,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 0 7 c.val z.val 0) := by decide +kernel
private def table8 : List Certificate := [r745,r146,r324,r11,r442,r40,r806,r210,r207,r1095,r278,r259,r69,r1092,r41,r41,r207,r74,r1097,r741,r356,r87,r41,r18,r1101,r74,r183,r1099,r810,r357,r41,r18,r1106,r1105,r183,r184,r1102,r8,r8,r8,r131,r1109,r1107,r184,r125,r8,r8,r8,r131,r49,r1112,r1110,r125,r8,r8,r8,r1116,r49,r80,r80,r13,r8,r8,r8,r812,r1117,r80,r80,r13,r8,r8,r8,r348,r598,r80,r80,r13,r8,r8,r8,r63,r598,r80,r4,r4,r4,r4,r4,r1119,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 0 8 c.val z.val 0) := by decide +kernel
private def table9 : List Certificate := [r745,r146,r602,r259,r442,r40,r599,r210,r207,r555,r278,r814,r356,r380,r41,r41,r816,r74,r556,r270,r815,r357,r41,r18,r290,r817,r183,r270,r271,r271,r41,r18,r290,r313,r818,r184,r271,r8,r8,r8,r131,r313,r314,r661,r125,r8,r8,r8,r821,r49,r314,r661,r125,r8,r8,r8,r260,r822,r80,r80,r13,r8,r8,r8,r260,r244,r80,r80,r13,r8,r8,r8,r348,r244,r80,r80,r13,r8,r8,r8,r664,r244,r80,r4,r4,r4,r4,r4,r664,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 0 9 c.val z.val 0) := by decide +kernel
private def table10 : List Certificate := [r828,r555,r602,r259,r825,r380,r599,r210,r207,r832,r556,r814,r356,r829,r41,r41,r816,r74,r835,r270,r815,r357,r41,r18,r290,r817,r183,r837,r271,r271,r41,r18,r841,r313,r818,r184,r271,r8,r8,r8,r131,r842,r314,r661,r125,r8,r8,r8,r821,r49,r843,r661,r125,r8,r8,r8,r260,r822,r80,r80,r13,r8,r8,r8,r845,r244,r80,r80,r13,r8,r8,r8,r348,r244,r80,r80,r13,r8,r8,r8,r664,r244,r80,r4,r4,r4,r4,r4,r664,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table10.getD (c.val*8+z.val) r0).p) (minimum 0 10 c.val z.val 0) := by decide +kernel
theorem slice0T0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val 0) := by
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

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
private def table0 : List Certificate := [r57,r71,r71,r21,r55,r5,r44,r2,r435,r71,r71,r55,r55,r5,r17,r2,r137,r71,r1,r55,r75,r44,r17,r2,r35,r90,r90,r30,r75,r44,r47,r18,r137,r90,r94,r94,r58,r44,r47,r18,r256,r90,r94,r138,r138,r29,r47,r18,r256,r294,r94,r0,r91,r91,r47,r18,r3,r294,r250,r138,r91,r91,r47,r18,r1006,r9,r250,r199,r91,r91,r47,r18,r89,r89,r16,r199,r91,r91,r47,r18,r89,r78,r78,r4,r4,r4,r4,r4,r89,r78,r78,r4,r4,r4,r4,r4,r1011,r78,r498,r4,r4,r4,r4,r4,r729,r78,r498,r4,r4,r4,r4,r4,r203,r203,r203,r4,r4,r4,r4,r4,r203,r203,r203,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 0 0 c.val z.val 1) := by decide +kernel
private def table1 : List Certificate := [r102,r71,r71,r21,r55,r5,r44,r2,r25,r71,r215,r55,r55,r44,r17,r2,r102,r71,r209,r55,r75,r44,r47,r18,r137,r90,r90,r185,r75,r44,r47,r18,r256,r90,r94,r94,r103,r103,r47,r18,r62,r1000,r94,r138,r103,r322,r47,r18,r725,r85,r1002,r138,r91,r91,r47,r18,r116,r116,r95,r1004,r91,r91,r47,r18,r116,r134,r134,r68,r91,r91,r47,r18,r89,r134,r101,r101,r91,r91,r47,r18,r89,r78,r78,r4,r4,r4,r4,r4,r1021,r78,r101,r4,r4,r4,r4,r4,r251,r78,r61,r4,r4,r4,r4,r4,r251,r1012,r61,r4,r4,r4,r4,r4,r19,r203,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 0 1 c.val z.val 1) := by decide +kernel
private def table2 : List Certificate := [r102,r7,r121,r55,r55,r5,r44,r2,r102,r71,r121,r55,r75,r44,r17,r47,r137,r215,r121,r55,r75,r44,r47,r18,r10,r90,r209,r185,r75,r156,r47,r18,r256,r24,r94,r185,r103,r103,r47,r18,r139,r139,r15,r138,r103,r156,r47,r18,r139,r149,r149,r93,r91,r91,r47,r18,r116,r149,r167,r167,r13,r13,r13,r13,r116,r134,r167,r199,r13,r13,r13,r13,r89,r134,r101,r101,r13,r13,r13,r13,r287,r78,r101,r4,r4,r4,r4,r4,r287,r78,r101,r4,r4,r4,r4,r4,r251,r257,r61,r4,r4,r4,r4,r4,r251,r257,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 0 2 c.val z.val 1) := by decide +kernel
private def table3 : List Certificate := [r102,r71,r121,r55,r372,r44,r44,r2,r102,r215,r121,r55,r75,r44,r47,r47,r137,r162,r209,r306,r75,r44,r47,r18,r163,r90,r106,r185,r240,r156,r47,r18,r163,r190,r94,r117,r103,r156,r47,r18,r139,r190,r113,r113,r103,r156,r47,r18,r139,r149,r113,r148,r91,r91,r47,r18,r116,r149,r113,r148,r13,r13,r13,r13,r438,r134,r167,r148,r13,r13,r13,r13,r89,r439,r101,r101,r13,r13,r13,r13,r287,r78,r101,r4,r4,r4,r4,r4,r1028,r257,r101,r4,r4,r4,r4,r4,r251,r257,r61,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 0 3 c.val z.val 1) := by decide +kernel
private def table4 : List Certificate := [r102,r56,r121,r55,r372,r44,r192,r192,r127,r127,r38,r732,r75,r44,r47,r47,r127,r119,r119,r45,r240,r228,r47,r18,r127,r119,r157,r157,r22,r156,r47,r18,r163,r119,r157,r177,r103,r8,r8,r8,r139,r190,r113,r177,r637,r8,r8,r8,r548,r149,r113,r148,r91,r8,r8,r8,r116,r503,r167,r148,r13,r8,r8,r8,r438,r134,r504,r148,r13,r8,r8,r8,r506,r439,r101,r101,r13,r8,r8,r8,r409,r1036,r101,r4,r4,r4,r4,r4,r409,r257,r101,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4,r203,r203,r61,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 0 4 c.val z.val 1) := by decide +kernel
private def table5 : List Certificate := [r784,r175,r121,r11,r372,r44,r192,r192,r127,r175,r129,r129,r69,r735,r47,r47,r127,r119,r129,r123,r123,r87,r47,r18,r163,r119,r129,r123,r135,r135,r47,r18,r550,r190,r157,r123,r135,r8,r8,r8,r139,r551,r113,r177,r135,r8,r8,r8,r548,r149,r552,r148,r91,r8,r8,r8,r1045,r503,r167,r148,r13,r8,r8,r8,r649,r1047,r504,r148,r13,r8,r8,r8,r506,r507,r101,r101,r13,r8,r8,r8,r409,r507,r101,r4,r4,r4,r4,r4,r1051,r12,r12,r4,r4,r4,r4,r4,r347,r12,r12,r4,r4,r4,r4,r4,r347,r12,r12,r4,r4,r4,r4,r4,r203,r12,r12,r4,r4,r4,r4,r4,r203,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 0 5 c.val z.val 1) := by decide +kernel
private def table6 : List Certificate := [r784,r175,r788,r150,r150,r40,r192,r192,r127,r175,r129,r150,r152,r152,r41,r41,r1055,r119,r129,r123,r152,r643,r41,r18,r163,r1057,r157,r123,r135,r135,r41,r18,r550,r190,r1058,r177,r135,r8,r8,r8,r797,r551,r113,r1060,r125,r8,r8,r8,r594,r799,r552,r148,r91,r8,r8,r8,r594,r595,r800,r148,r13,r8,r8,r8,r649,r595,r504,r148,r13,r8,r8,r8,r805,r507,r101,r101,r13,r8,r8,r8,r597,r507,r101,r4,r4,r4,r4,r4,r597,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 0 6 c.val z.val 1) := by decide +kernel
private def table7 : List Certificate := [r355,r175,r788,r150,r807,r158,r158,r158,r127,r1065,r129,r150,r152,r158,r41,r41,r325,r119,r1067,r123,r152,r158,r41,r18,r650,r326,r157,r1071,r135,r135,r41,r18,r1077,r651,r327,r177,r135,r8,r8,r8,r797,r1079,r652,r279,r125,r8,r8,r8,r594,r799,r1081,r148,r91,r8,r8,r8,r1086,r595,r800,r148,r13,r8,r8,r8,r1089,r811,r504,r148,r13,r8,r8,r8,r805,r507,r101,r101,r13,r8,r8,r8,r597,r507,r101,r4,r4,r4,r4,r4,r597,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 0 7 c.val z.val 1) := by decide +kernel
private def table8 : List Certificate := [r355,r175,r443,r150,r807,r158,r158,r158,r325,r312,r129,r1093,r152,r158,r41,r41,r1098,r326,r329,r123,r1096,r158,r41,r18,r377,r1100,r327,r331,r135,r135,r41,r18,r377,r411,r1103,r279,r135,r8,r8,r8,r1108,r411,r378,r279,r125,r8,r8,r8,r1113,r1111,r378,r148,r91,r8,r8,r8,r295,r1115,r80,r80,r13,r8,r8,r8,r295,r811,r80,r80,r13,r8,r8,r8,r1118,r507,r80,r80,r13,r8,r8,r8,r597,r507,r80,r4,r4,r4,r4,r4,r597,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 0 8 c.val z.val 1) := by decide +kernel
private def table9 : List Certificate := [r603,r312,r443,r150,r600,r158,r158,r158,r325,r606,r329,r412,r152,r158,r41,r41,r557,r326,r608,r331,r414,r158,r41,r18,r377,r558,r327,r610,r135,r135,r41,r18,r819,r411,r559,r279,r135,r8,r8,r8,r315,r820,r378,r279,r125,r8,r8,r8,r315,r448,r378,r148,r91,r8,r8,r8,r295,r448,r80,r80,r13,r8,r8,r8,r663,r244,r80,r80,r13,r8,r8,r8,r663,r244,r80,r80,r13,r8,r8,r8,r597,r244,r80,r4,r4,r4,r4,r4,r597,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 0 9 c.val z.val 1) := by decide +kernel
private def table10 : List Certificate := [r603,r312,r826,r412,r600,r158,r158,r158,r557,r606,r329,r830,r414,r158,r41,r41,r836,r558,r608,r331,r414,r158,r41,r18,r377,r838,r559,r610,r135,r135,r41,r18,r819,r411,r839,r279,r135,r8,r8,r8,r315,r820,r378,r279,r125,r8,r8,r8,r844,r448,r378,r148,r91,r8,r8,r8,r295,r448,r80,r80,r13,r8,r8,r8,r663,r244,r80,r80,r13,r8,r8,r8,r663,r244,r80,r80,r13,r8,r8,r8,r597,r244,r80,r4,r4,r4,r4,r4,r597,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4]
private theorem match10 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table10.getD (c.val*8+z.val) r0).p) (minimum 0 10 c.val z.val 1) := by decide +kernel
theorem slice0T1 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val 1) := by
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

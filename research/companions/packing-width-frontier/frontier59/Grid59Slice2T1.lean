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
private def table0 : List Certificate := [r57,r71,r71,r21,r55,r5,r44,r2,r435,r71,r343,r55,r55,r44,r17,r2,r137,r71,r343,r55,r75,r44,r47,r18,r137,r90,r90,r306,r75,r44,r47,r18,r137,r90,r94,r94,r459,r228,r47,r18,r256,r301,r94,r138,r138,r322,r47,r18,r193,r193,r302,r138,r91,r91,r47,r18,r193,r294,r250,r303,r91,r91,r47,r18,r193,r384,r250,r199,r91,r91,r47,r18,r89,r89,r450,r199,r91,r91,r47,r18,r89,r78,r78,r4,r4,r4,r4,r4,r89,r78,r498,r4,r4,r4,r4,r4,r451,r78,r349,r4,r4,r4,r4,r4,r729,r349,r349,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 2 0 c.val z.val 1) := by decide +kernel
private def table1 : List Certificate := [r102,r71,r542,r55,r55,r5,r44,r2,r102,r71,r215,r55,r75,r44,r17,r47,r137,r215,r209,r55,r75,r44,r47,r18,r137,r90,r209,r185,r75,r228,r47,r18,r256,r90,r94,r185,r103,r103,r47,r18,r385,r301,r94,r138,r103,r322,r47,r18,r193,r294,r302,r138,r91,r91,r47,r18,r116,r384,r250,r303,r91,r91,r47,r18,r116,r134,r450,r199,r91,r91,r47,r18,r89,r134,r101,r101,r91,r91,r47,r18,r89,r78,r101,r4,r4,r4,r4,r4,r451,r78,r101,r4,r4,r4,r4,r4,r251,r349,r61,r4,r4,r4,r4,r4,r251,r349,r61,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 2 1 c.val z.val 1) := by decide +kernel
private def table2 : List Certificate := [r102,r71,r121,r55,r539,r44,r44,r2,r102,r215,r121,r55,r75,r44,r47,r47,r137,r215,r209,r306,r75,r44,r47,r18,r386,r90,r209,r185,r240,r156,r47,r18,r385,r301,r94,r185,r103,r156,r47,r18,r139,r513,r302,r138,r103,r156,r47,r18,r139,r149,r515,r303,r91,r91,r47,r18,r116,r149,r167,r516,r13,r13,r13,r13,r880,r134,r167,r199,r13,r13,r13,r13,r89,r882,r101,r101,r13,r13,r13,r13,r287,r78,r101,r4,r4,r4,r4,r4,r666,r257,r101,r4,r4,r4,r4,r4,r251,r257,r61,r4,r4,r4,r4,r4,r734,r257,r61,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 2 2 c.val z.val 1) := by decide +kernel
private def table3 : List Certificate := [r102,r71,r121,r55,r239,r44,r535,r434,r262,r215,r121,r239,r75,r44,r47,r47,r386,r388,r209,r239,r240,r228,r47,r18,r163,r520,r390,r185,r240,r156,r47,r18,r163,r190,r522,r393,r103,r156,r47,r18,r139,r190,r113,r524,r316,r156,r47,r18,r886,r149,r113,r148,r91,r91,r47,r18,r116,r888,r167,r148,r13,r13,r13,r13,r438,r134,r699,r148,r13,r13,r13,r13,r747,r439,r101,r101,r13,r13,r13,r13,r893,r563,r101,r4,r4,r4,r4,r4,r666,r257,r101,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4,r203,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 2 3 c.val z.val 1) := by decide +kernel
private def table4 : List Certificate := [r262,r465,r121,r55,r372,r44,r192,r192,r127,r388,r254,r239,r75,r366,r47,r47,r127,r119,r390,r359,r240,r228,r47,r18,r163,r119,r157,r393,r397,r156,r47,r18,r896,r190,r157,r177,r316,r8,r8,r8,r139,r898,r113,r177,r316,r8,r8,r8,r548,r149,r899,r148,r91,r8,r8,r8,r751,r503,r167,r148,r13,r8,r8,r8,r904,r668,r504,r148,r13,r8,r8,r8,r506,r905,r101,r101,r13,r8,r8,r8,r409,r563,r101,r4,r4,r4,r4,r4,r848,r257,r101,r4,r4,r4,r4,r4,r347,r257,r61,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 2 4 c.val z.val 1) := by decide +kernel
private def table5 : List Certificate := [r262,r175,r254,r239,r211,r44,r192,r192,r127,r175,r129,r359,r211,r264,r47,r47,r619,r119,r129,r123,r397,r264,r47,r18,r163,r621,r157,r123,r135,r135,r47,r18,r550,r190,r622,r177,r135,r8,r8,r8,r757,r551,r113,r454,r135,r8,r8,r8,r233,r759,r552,r148,r91,r8,r8,r8,r233,r849,r760,r136,r13,r8,r8,r8,r284,r249,r249,r136,r13,r8,r8,r8,r853,r249,r101,r101,r13,r8,r8,r8,r219,r219,r101,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 2 5 c.val z.val 1) := by decide +kernel
private def table6 : List Certificate := [r1146,r175,r254,r150,r211,r366,r192,r192,r127,r472,r129,r150,r152,r264,r41,r41,r619,r119,r474,r123,r152,r264,r41,r18,r650,r621,r157,r477,r135,r135,r41,r18,r246,r651,r622,r177,r135,r8,r8,r8,r246,r247,r652,r454,r125,r8,r8,r8,r233,r247,r238,r148,r91,r8,r8,r8,r284,r403,r238,r136,r13,r8,r8,r8,r230,r249,r238,r136,r13,r8,r8,r8,r230,r249,r101,r101,r13,r8,r8,r8,r219,r219,r101,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 2 6 c.val z.val 1) := by decide +kernel
private def table7 : List Certificate := [r355,r175,r1153,r150,r211,r158,r158,r158,r325,r472,r129,r567,r152,r158,r41,r41,r272,r326,r474,r123,r569,r158,r41,r18,r272,r273,r327,r477,r135,r135,r41,r18,r246,r273,r274,r279,r135,r8,r8,r8,r579,r247,r274,r279,r125,r8,r8,r8,r527,r403,r238,r148,r91,r8,r8,r8,r284,r319,r238,r136,r13,r8,r8,r8,r230,r249,r238,r136,r13,r8,r8,r8,r857,r249,r101,r101,r13,r8,r8,r8,r219,r219,r101,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 2 7 c.val z.val 1) := by decide +kernel
private def table8 : List Certificate := [r864,r312,r443,r150,r860,r158,r158,r158,r325,r867,r329,r567,r152,r158,r41,r41,r272,r326,r869,r331,r569,r158,r41,r18,r377,r273,r327,r871,r135,r135,r41,r18,r485,r411,r274,r279,r135,r8,r8,r8,r485,r573,r378,r279,r125,r8,r8,r8,r527,r403,r238,r148,r91,r8,r8,r8,r295,r319,r80,r80,r13,r8,r8,r8,r425,r249,r80,r80,r13,r8,r8,r8,r425,r249,r80,r80,r13,r8,r8,r8,r219,r219,r80,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 2 8 c.val z.val 1) := by decide +kernel
private def table9 : List Certificate := [r603,r312,r1168,r412,r600,r158,r158,r158,r557,r606,r329,r1172,r414,r158,r41,r41,r1178,r558,r608,r331,r414,r158,r41,r18,r377,r1180,r559,r610,r135,r135,r41,r18,r485,r411,r1181,r279,r135,r8,r8,r8,r315,r573,r378,r279,r125,r8,r8,r8,r1186,r448,r238,r148,r91,r8,r8,r8,r295,r319,r80,r80,r13,r8,r8,r8,r425,r244,r80,r80,r13,r8,r8,r8,r425,r244,r80,r80,r13,r8,r8,r8,r219,r219,r80,r4,r4,r4,r4,r4,r219,r12,r12,r4,r4,r4,r4,r4,r154,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 2 9 c.val z.val 1) := by decide +kernel
theorem slice2T1 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val 1) := by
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
  · simp at bound

end
end Grid59

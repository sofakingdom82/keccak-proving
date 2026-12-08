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
private def table0 : List Certificate := [r222,r48,r48,r33,r33,r20,r20,r20,r79,r48,r66,r33,r33,r20,r20,r20,r79,r48,r66,r33,r83,r20,r20,r18,r718,r307,r66,r83,r53,r20,r20,r18,r88,r721,r460,r83,r53,r20,r20,r18,r88,r84,r723,r461,r53,r20,r20,r18,r231,r84,r76,r587,r53,r20,r20,r18,r345,r365,r76,r221,r53,r20,r20,r18,r200,r636,r221,r199,r53,r20,r20,r18,r200,r282,r221,r199,r53,r20,r20,r18,r713,r282,r221,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 4 0 c.val z.val 2) := by decide +kernel
private def table1 : List Certificate := [r222,r48,r540,r33,r33,r20,r20,r20,r79,r48,r66,r33,r110,r20,r20,r20,r235,r307,r66,r33,r110,r20,r20,r18,r235,r174,r460,r83,r53,r20,r20,r18,r88,r174,r186,r461,r53,r20,r20,r18,r231,r84,r186,r118,r53,r20,r20,r18,r468,r365,r76,r118,r53,r20,r20,r18,r345,r296,r221,r118,r53,r20,r20,r18,r200,r296,r221,r118,r53,r20,r20,r18,r111,r282,r101,r101,r53,r20,r20,r18,r111,r282,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 4 1 c.val z.val 2) := by decide +kernel
private def table2 : List Certificate := [r436,r48,r540,r33,r536,r20,r20,r20,r79,r733,r66,r33,r110,r20,r20,r20,r235,r307,r241,r83,r110,r20,r20,r18,r675,r174,r241,r242,r53,r20,r20,r18,r523,r678,r186,r242,r53,r20,r20,r18,r231,r525,r679,r118,r53,r20,r20,r18,r468,r365,r470,r118,r53,r20,r20,r18,r140,r296,r221,r118,r13,r13,r13,r13,r971,r122,r122,r118,r13,r13,r13,r13,r111,r122,r101,r101,r13,r13,r13,r13,r713,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 4 2 c.val z.val 2) := by decide +kernel
private def table3 : List Certificate := [r436,r48,r373,r33,r536,r20,r20,r20,r683,r232,r66,r736,r110,r20,r20,r20,r391,r686,r241,r83,r354,r20,r20,r18,r391,r394,r688,r242,r53,r20,r20,r18,r523,r394,r395,r641,r53,r20,r20,r18,r176,r525,r395,r118,r53,r20,r20,r18,r980,r187,r470,r118,r53,r20,r20,r18,r140,r981,r221,r118,r13,r13,r13,r13,r367,r122,r122,r118,r13,r13,r13,r13,r367,r122,r101,r101,r13,r13,r13,r13,r367,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 4 3 c.val z.val 2) := by decide +kernel
private def table4 : List Certificate := [r194,r232,r373,r33,r374,r20,r20,r20,r194,r360,r694,r266,r110,r20,r20,r20,r391,r360,r398,r696,r354,r20,r20,r18,r120,r394,r398,r318,r53,r20,r20,r18,r931,r144,r395,r318,r53,r8,r8,r8,r176,r933,r169,r118,r53,r8,r8,r8,r496,r187,r169,r118,r53,r8,r8,r8,r496,r575,r169,r118,r13,r8,r8,r8,r367,r122,r122,r118,r13,r8,r8,r8,r367,r122,r101,r101,r13,r8,r8,r8,r367,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 4 4 c.val z.val 2) := by decide +kernel
private def table5 : List Certificate := [r194,r232,r208,r266,r374,r20,r20,r20,r141,r360,r208,r361,r590,r20,r20,r20,r939,r105,r398,r361,r354,r20,r20,r18,r120,r942,r107,r318,r53,r20,r20,r18,r371,r144,r943,r318,r53,r8,r8,r8,r371,r405,r169,r118,r53,r8,r8,r8,r496,r405,r169,r118,r53,r8,r8,r8,r496,r405,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 4 5 c.val z.val 2) := by decide +kernel
private def table6 : List Certificate := [r706,r151,r208,r266,r220,r20,r20,r20,r141,r948,r153,r361,r220,r20,r20,r20,r475,r105,r707,r142,r142,r20,r20,r18,r768,r478,r107,r142,r53,r20,r20,r18,r371,r770,r479,r142,r53,r8,r8,r8,r371,r405,r169,r118,r53,r8,r8,r8,r248,r258,r169,r118,r53,r8,r8,r8,r581,r258,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 4 6 c.val z.val 2) := by decide +kernel
private def table7 : List Certificate := [r706,r151,r1267,r178,r220,r20,r20,r20,r910,r568,r153,r1271,r220,r20,r20,r20,r1278,r914,r707,r142,r142,r20,r20,r18,r328,r1281,r916,r142,r53,r20,r20,r18,r275,r280,r479,r142,r53,r8,r8,r8,r923,r405,r169,r118,r53,r8,r8,r8,r1288,r258,r169,r118,r53,r8,r8,r8,r581,r258,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 4 7 c.val z.val 2) := by decide +kernel
theorem slice4T2 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val 2) := by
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

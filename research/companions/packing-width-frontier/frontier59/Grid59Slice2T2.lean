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
private def table0 : List Certificate := [r222,r48,r48,r33,r33,r20,r20,r20,r79,r48,r48,r33,r33,r20,r20,r20,r79,r48,r66,r33,r83,r20,r20,r18,r79,r307,r66,r33,r53,r20,r20,r18,r88,r88,r460,r83,r53,r20,r20,r18,r88,r84,r84,r461,r53,r20,r20,r18,r231,r84,r76,r76,r53,r20,r20,r18,r231,r365,r76,r221,r53,r20,r20,r18,r200,r200,r76,r199,r53,r20,r20,r18,r200,r282,r221,r199,r53,r20,r20,r18,r200,r78,r221,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match0 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table0.getD (c.val*8+z.val) r0).p) (minimum 2 0 c.val z.val 2) := by decide +kernel
private def table1 : List Certificate := [r222,r48,r48,r33,r33,r20,r20,r20,r79,r48,r66,r33,r33,r20,r20,r20,r79,r48,r66,r33,r83,r20,r20,r18,r235,r174,r66,r83,r53,r20,r20,r18,r88,r174,r186,r83,r53,r20,r20,r18,r88,r84,r186,r118,r53,r20,r20,r18,r231,r84,r76,r118,r53,r20,r20,r18,r345,r296,r76,r118,r53,r20,r20,r18,r200,r296,r221,r118,r53,r20,r20,r18,r111,r111,r101,r101,r53,r20,r20,r18,r111,r282,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match1 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table1.getD (c.val*8+z.val) r0).p) (minimum 2 1 c.val z.val 2) := by decide +kernel
private def table2 : List Certificate := [r222,r48,r540,r33,r33,r20,r20,r20,r79,r48,r66,r33,r110,r20,r20,r20,r235,r307,r66,r33,r110,r20,r20,r18,r235,r174,r241,r83,r53,r20,r20,r18,r88,r174,r186,r242,r53,r20,r20,r18,r231,r84,r186,r118,r53,r20,r20,r18,r468,r365,r76,r118,r53,r20,r20,r18,r140,r296,r221,r118,r13,r13,r13,r13,r140,r122,r122,r118,r13,r13,r13,r13,r111,r122,r101,r101,r13,r13,r13,r13,r111,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match2 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table2.getD (c.val*8+z.val) r0).p) (minimum 2 2 c.val z.val 2) := by decide +kernel
private def table3 : List Certificate := [r436,r48,r232,r33,r536,r20,r20,r20,r79,r232,r66,r33,r110,r20,r20,r20,r235,r232,r241,r83,r110,r20,r20,r18,r391,r174,r241,r242,r53,r20,r20,r18,r523,r394,r186,r242,r53,r20,r20,r18,r176,r525,r395,r118,r53,r20,r20,r18,r176,r187,r470,r118,r53,r20,r20,r18,r140,r187,r221,r118,r13,r13,r13,r13,r889,r122,r122,r118,r13,r13,r13,r13,r111,r122,r101,r101,r13,r13,r13,r13,r440,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4,r60,r32,r32,r4,r4,r4,r4,r4]
private theorem match3 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table3.getD (c.val*8+z.val) r0).p) (minimum 2 3 c.val z.val 2) := by decide +kernel
private def table4 : List Certificate := [r194,r48,r373,r33,r266,r20,r20,r20,r194,r232,r66,r266,r110,r20,r20,r20,r391,r360,r241,r83,r354,r20,r20,r18,r120,r394,r398,r242,r53,r20,r20,r18,r120,r144,r395,r318,r53,r8,r8,r8,r176,r144,r169,r118,r53,r8,r8,r8,r900,r187,r169,r118,r53,r8,r8,r8,r140,r575,r169,r118,r13,r8,r8,r8,r549,r122,r122,r118,r13,r8,r8,r8,r753,r122,r101,r101,r13,r8,r8,r8,r440,r122,r101,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r60,r60,r60,r4,r4,r4,r4,r4,r43,r43,r43,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4,r43,r32,r32,r4,r4,r4,r4,r4]
private theorem match4 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table4.getD (c.val*8+z.val) r0).p) (minimum 2 4 c.val z.val 2) := by decide +kernel
private def table5 : List Certificate := [r194,r232,r208,r33,r374,r20,r20,r20,r141,r360,r208,r266,r110,r20,r20,r20,r141,r105,r398,r361,r354,r20,r20,r18,r120,r105,r107,r318,r53,r20,r20,r18,r623,r144,r107,r318,r53,r8,r8,r8,r176,r624,r169,r118,r53,r8,r8,r8,r553,r187,r169,r118,r53,r8,r8,r8,r761,r575,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match5 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table5.getD (c.val*8+z.val) r0).p) (minimum 2 5 c.val z.val 2) := by decide +kernel
private def table6 : List Certificate := [r194,r151,r208,r266,r220,r20,r20,r20,r141,r151,r153,r361,r220,r20,r20,r20,r475,r105,r153,r142,r142,r20,r20,r18,r120,r478,r107,r142,r53,r20,r20,r18,r623,r144,r479,r142,r53,r8,r8,r8,r653,r624,r169,r118,r53,r8,r8,r8,r248,r258,r169,r118,r53,r8,r8,r8,r248,r258,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match6 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table6.getD (c.val*8+z.val) r0).p) (minimum 2 6 c.val z.val 2) := by decide +kernel
private def table7 : List Certificate := [r1154,r151,r208,r178,r220,r20,r20,r20,r141,r568,r153,r178,r220,r20,r20,r20,r475,r105,r1155,r142,r142,r20,r20,r18,r328,r478,r107,r142,r53,r20,r20,r18,r275,r280,r479,r142,r53,r8,r8,r8,r275,r854,r169,r118,r53,r8,r8,r8,r248,r258,r169,r118,r53,r8,r8,r8,r581,r258,r169,r118,r13,r8,r8,r8,r245,r122,r122,r118,r13,r8,r8,r8,r245,r122,r101,r101,r13,r8,r8,r8,r219,r122,r101,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match7 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table7.getD (c.val*8+z.val) r0).p) (minimum 2 7 c.val z.val 2) := by decide +kernel
private def table8 : List Certificate := [r410,r151,r861,r178,r220,r20,r20,r20,r330,r568,r153,r865,r220,r20,r20,r20,r870,r332,r444,r142,r142,r20,r20,r18,r328,r872,r333,r142,r53,r20,r20,r18,r275,r280,r333,r142,r53,r8,r8,r8,r379,r447,r169,r118,r53,r8,r8,r8,r424,r258,r169,r118,r53,r8,r8,r8,r424,r258,r80,r80,r13,r8,r8,r8,r245,r122,r80,r80,r13,r8,r8,r8,r245,r122,r80,r80,r13,r8,r8,r8,r219,r122,r80,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match8 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table8.getD (c.val*8+z.val) r0).p) (minimum 2 8 c.val z.val 2) := by decide +kernel
private def table9 : List Certificate := [r1169,r413,r601,r178,r220,r20,r20,r20,r330,r1173,r657,r604,r220,r20,r20,r20,r609,r332,r1175,r142,r142,r20,r20,r18,r560,r611,r333,r142,r53,r20,r20,r18,r1182,r660,r333,r142,r53,r8,r8,r8,r379,r447,r169,r118,r53,r8,r8,r8,r424,r258,r169,r118,r53,r8,r8,r8,r424,r258,r80,r80,r13,r8,r8,r8,r245,r122,r80,r80,r13,r8,r8,r8,r245,r122,r80,r80,r13,r8,r8,r8,r219,r122,r80,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r60,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4,r43,r12,r12,r4,r4,r4,r4,r4]
private theorem match9 : ∀ (c : Fin 16) (z : Fin 8), Fits ((table9.getD (c.val*8+z.val) r0).p) (minimum 2 9 c.val z.val 2) := by decide +kernel
theorem slice2T2 (b : Fin 11) (c : Fin 16) (z : Fin 8) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val 2) := by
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

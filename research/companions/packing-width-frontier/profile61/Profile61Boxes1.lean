import Profile61Boxes0
import Profile61Rows0
import Profile61Rows10
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows29
import Profile61Rows30
import Profile61Rows35
import Profile61Rows38
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node90 : Tree := (.bad r21)
theorem valid90 : node90.valid ![0,2,0,0,1,0,0,4] ![5,2,0,0,8,6,4,4]=true := by decide +kernel
def node91 : Tree := .branch 7 4 node89 node90
theorem valid91 : node91.valid ![0,2,0,0,1,0,0,0] ![5,2,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid89,valid90⟩
def node92 : Tree := .branch 4 1 node62 node91
theorem valid92 : node92.valid ![0,2,0,0,0,0,0,0] ![5,2,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid62,valid91⟩
def node93 : Tree := (.branch 7 2 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 4 .skip (.bad r1)) (.bad r3))))
theorem valid93 : node93.valid ![0,3,0,0,0,0,0,0] ![5,3,0,0,0,0,4,4]=true := by decide +kernel
def node94 : Tree := (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10)))
theorem valid94 : node94.valid ![0,3,0,0,0,1,0,0] ![0,3,0,0,0,6,4,3]=true := by decide +kernel
def node95 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))) (.bad r14))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))) (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 6 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 5 (.branch 7 1 .skip (.bad r16)) (.bad r19))) (.bad r15)) (.bad r17)))) (.bad r14)))) (.bad r12)) (.bad r10)))
theorem valid95 : node95.valid ![1,3,0,0,0,1,0,0] ![5,3,0,0,0,6,4,3]=true := by decide +kernel
def node96 : Tree := .branch 0 1 node94 node95
theorem valid96 : node96.valid ![0,3,0,0,0,1,0,0] ![5,3,0,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid94,valid95⟩
def node97 : Tree := (.bad r6)
theorem valid97 : node97.valid ![0,3,0,0,0,1,0,4] ![5,3,0,0,0,6,4,4]=true := by decide +kernel
def node98 : Tree := .branch 7 4 node96 node97
theorem valid98 : node98.valid ![0,3,0,0,0,1,0,0] ![5,3,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid96,valid97⟩
def node99 : Tree := .branch 5 1 node93 node98
theorem valid99 : node99.valid ![0,3,0,0,0,0,0,0] ![5,3,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid93,valid98⟩
def node100 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid100 : node100.valid ![0,3,0,0,1,0,0,0] ![0,3,0,0,1,5,4,3]=true := by decide +kernel
def node101 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24)))
theorem valid101 : node101.valid ![1,3,0,0,1,0,0,0] ![5,3,0,0,1,5,4,3]=true := by decide +kernel
def node102 : Tree := .branch 0 1 node100 node101
theorem valid102 : node102.valid ![0,3,0,0,1,0,0,0] ![5,3,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid100,valid101⟩
def node103 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r40)) (.bad r39))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 7 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58))) (.branch 7 1 (.branch 4 7 (.branch 5 2 .skip (.bad r54)) (.bad r63)) (.bad r56))) (.bad r59)) (.bad r55)) (.bad r57))) (.bad r50))) (.bad r49)) (.bad r42)))
theorem valid103 : node103.valid ![0,3,0,0,2,0,0,0] ![0,3,0,0,7,4,3,3]=true := by decide +kernel
def node104 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r40)) (.bad r39))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r33)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38)))) (.bad r24)) (.bad r37))))
theorem valid104 : node104.valid ![1,3,0,0,2,0,0,0] ![5,3,0,0,2,4,3,3]=true := by decide +kernel
def node105 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r36)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r64))) (.branch 5 1 (.branch 4 7 .skip (.bad r62)) (.bad r58))) (.branch 7 1 (.branch 4 7 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r54)) (.bad r60))) (.bad r63)) (.bad r56))) (.bad r59)) (.bad r55)) (.bad r57))) (.bad r50)))
theorem valid105 : node105.valid ![1,3,0,0,3,0,0,0] ![1,3,0,0,7,3,3,2]=true := by decide +kernel
def node106 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r48))) (.bad r45))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r47))) (.bad r37)) (.bad r45))))
theorem valid106 : node106.valid ![2,3,0,0,3,0,0,0] ![5,3,0,0,3,3,3,2]=true := by decide +kernel
def node107 : Tree := (.branch 4 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r61))) (.branch 5 1 (.branch 4 7 .skip (.bad r62)) (.bad r58))) (.branch 7 1 (.branch 4 7 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r54)) (.bad r60))) (.bad r63)) (.bad r56))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid107 : node107.valid ![2,3,0,0,4,0,0,0] ![2,3,0,0,7,3,2,2]=true := by decide +kernel
def node108 : Tree := (.branch 5 3 (.branch 4 5 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r51)) (.bad r53))) (.bad r52))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r51)) (.bad r53))) (.bad r52))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r51))) (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r61)) (.bad r64)))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r4594))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r4593))) (.bad r55)) (.bad r57))) (.bad r4592))
theorem valid108 : node108.valid ![3,3,0,0,4,0,0,0] ![5,3,0,0,7,3,2,2]=true := by decide +kernel
def node109 : Tree := .branch 0 3 node107 node108
theorem valid109 : node109.valid ![2,3,0,0,4,0,0,0] ![5,3,0,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid107,valid108⟩
def node110 : Tree := (.bad r50)
theorem valid110 : node110.valid ![2,3,0,0,4,0,3,0] ![5,3,0,0,7,3,3,2]=true := by decide +kernel
def node111 : Tree := .branch 6 3 node109 node110
theorem valid111 : node111.valid ![2,3,0,0,4,0,0,0] ![5,3,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid109,valid110⟩
def node112 : Tree := .branch 4 4 node106 node111
theorem valid112 : node112.valid ![2,3,0,0,3,0,0,0] ![5,3,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid106,valid111⟩
def node113 : Tree := .branch 0 2 node105 node112
theorem valid113 : node113.valid ![1,3,0,0,3,0,0,0] ![5,3,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid105,valid112⟩
def node114 : Tree := (.bad r49)
theorem valid114 : node114.valid ![1,3,0,0,3,4,0,0] ![5,3,0,0,7,4,3,2]=true := by decide +kernel
def node115 : Tree := .branch 5 4 node113 node114
theorem valid115 : node115.valid ![1,3,0,0,3,0,0,0] ![5,3,0,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid113,valid114⟩
def node116 : Tree := (.bad r42)
theorem valid116 : node116.valid ![1,3,0,0,3,0,0,3] ![5,3,0,0,7,4,3,3]=true := by decide +kernel
def node117 : Tree := .branch 7 3 node115 node116
theorem valid117 : node117.valid ![1,3,0,0,3,0,0,0] ![5,3,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid115,valid116⟩
def node118 : Tree := .branch 4 3 node104 node117
theorem valid118 : node118.valid ![1,3,0,0,2,0,0,0] ![5,3,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid104,valid117⟩
def node119 : Tree := .branch 0 1 node103 node118
theorem valid119 : node119.valid ![0,3,0,0,2,0,0,0] ![5,3,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid103,valid118⟩
def node120 : Tree := (.bad r41)
theorem valid120 : node120.valid ![0,3,0,0,2,5,0,0] ![5,3,0,0,7,5,3,3]=true := by decide +kernel
def node121 : Tree := .branch 5 5 node119 node120
theorem valid121 : node121.valid ![0,3,0,0,2,0,0,0] ![5,3,0,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid119,valid120⟩
def node122 : Tree := (.bad r34)
theorem valid122 : node122.valid ![0,3,0,0,2,0,4,0] ![5,3,0,0,7,5,4,3]=true := by decide +kernel
def node123 : Tree := .branch 6 4 node121 node122
theorem valid123 : node123.valid ![0,3,0,0,2,0,0,0] ![5,3,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid121,valid122⟩
def node124 : Tree := .branch 4 2 node102 node123
theorem valid124 : node124.valid ![0,3,0,0,1,0,0,0] ![5,3,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid102,valid123⟩
def node125 : Tree := (.bad r32)
theorem valid125 : node125.valid ![0,3,0,0,1,6,0,0] ![5,3,0,0,7,6,4,3]=true := by decide +kernel
def node126 : Tree := .branch 5 6 node124 node125
theorem valid126 : node126.valid ![0,3,0,0,1,0,0,0] ![5,3,0,0,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid124,valid125⟩
def node127 : Tree := (.bad r21)
theorem valid127 : node127.valid ![0,3,0,0,1,0,0,4] ![5,3,0,0,7,6,4,4]=true := by decide +kernel
def node128 : Tree := .branch 7 4 node126 node127
theorem valid128 : node128.valid ![0,3,0,0,1,0,0,0] ![5,3,0,0,7,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid126,valid127⟩
def node129 : Tree := .branch 4 1 node99 node128
theorem valid129 : node129.valid ![0,3,0,0,0,0,0,0] ![5,3,0,0,7,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid99,valid128⟩
def node130 : Tree := (.branch 7 2 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.branch 6 2 (.branch 7 4 .skip (.bad r1)) (.bad r2))) (.bad r3))))
theorem valid130 : node130.valid ![0,4,0,0,0,0,0,0] ![5,4,0,0,0,0,4,4]=true := by decide +kernel
def node131 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10)))
theorem valid131 : node131.valid ![0,4,0,0,0,1,0,0] ![0,4,0,0,0,6,4,3]=true := by decide +kernel
def node132 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r7)) (.bad r9))))
theorem valid132 : node132.valid ![1,4,0,0,0,1,0,0] ![5,4,0,0,0,1,4,3]=true := by decide +kernel
def node133 : Tree := (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 4 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))) (.bad r14)))
theorem valid133 : node133.valid ![1,4,0,0,0,2,0,0] ![1,4,0,0,0,6,3,2]=true := by decide +kernel
def node134 : Tree := (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))) (.branch 5 6 (.branch 0 4 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 (.branch 7 2 .skip (.bad r15)) (.bad r16)) (.bad r18))) (.bad r17))) (.branch 0 5 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 (.branch 7 2 .skip (.bad r15)) (.bad r16)) (.bad r18))) (.bad r17))) (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 2 (.branch 5 5 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r16))) (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17))))) (.bad r4681))) (.bad r14)))
theorem valid134 : node134.valid ![2,4,0,0,0,2,0,0] ![5,4,0,0,0,6,3,2]=true := by decide +kernel
def node135 : Tree := .branch 0 2 node133 node134
theorem valid135 : node135.valid ![1,4,0,0,0,2,0,0] ![5,4,0,0,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid133,valid134⟩
def node136 : Tree := (.bad r12)
theorem valid136 : node136.valid ![1,4,0,0,0,2,4,0] ![5,4,0,0,0,6,4,2]=true := by decide +kernel
def node137 : Tree := .branch 6 4 node135 node136
theorem valid137 : node137.valid ![1,4,0,0,0,2,0,0] ![5,4,0,0,0,6,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid135,valid136⟩
def node138 : Tree := (.bad r10)
theorem valid138 : node138.valid ![1,4,0,0,0,2,0,3] ![5,4,0,0,0,6,4,3]=true := by decide +kernel
def node139 : Tree := .branch 7 3 node137 node138
theorem valid139 : node139.valid ![1,4,0,0,0,2,0,0] ![5,4,0,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid137,valid138⟩
def node140 : Tree := .branch 5 2 node132 node139
theorem valid140 : node140.valid ![1,4,0,0,0,1,0,0] ![5,4,0,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid132,valid139⟩
def node141 : Tree := .branch 0 1 node131 node140
theorem valid141 : node141.valid ![0,4,0,0,0,1,0,0] ![5,4,0,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid131,valid140⟩
def node142 : Tree := (.bad r6)
theorem valid142 : node142.valid ![0,4,0,0,0,1,0,4] ![5,4,0,0,0,6,4,4]=true := by decide +kernel
def node143 : Tree := .branch 7 4 node141 node142
theorem valid143 : node143.valid ![0,4,0,0,0,1,0,0] ![5,4,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid141,valid142⟩
def node144 : Tree := .branch 5 1 node130 node143
theorem valid144 : node144.valid ![0,4,0,0,0,0,0,0] ![5,4,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid130,valid143⟩
def node145 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 7 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 7 2 .skip (.bad r15)) (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10))) (.bad r6)))
theorem valid145 : node145.valid ![0,5,0,0,0,0,0,0] ![0,5,0,0,0,5,4,4]=true := by decide +kernel
def node146 : Tree := (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 1 7 (.branch 6 1 .skip (.branch 7 3 .skip (.branch 6 2 (.branch 7 4 .skip (.bad r1)) (.bad r2)))) (.branch 7 4 (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 3 .skip (.bad r2))) (.branch 7 3 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2450))) (.bad r2055)))) (.bad r1868))) (.bad r3))) (.bad r4)))
theorem valid146 : node146.valid ![0,6,0,0,0,0,0,0] ![0,10,0,0,0,0,4,4]=true := by decide +kernel
def node147 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1650))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r1651))) (.bad r10)))
theorem valid147 : node147.valid ![0,6,0,0,0,1,0,0] ![0,6,0,0,0,5,3,3]=true := by decide +kernel
def node148 : Tree := (.branch 5 2 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2451)) (.bad r7))) (.bad r8))) (.bad r9))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1650))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r1870))) (.bad r1651))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r1650)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r2056))) (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 5 .skip (.bad r2452))) (.bad r2056))) (.bad r2274))) (.branch 6 1 (.branch 5 4 .skip (.branch 1 9 (.branch 5 5 .skip (.bad r18)) (.bad r2275))) (.bad r1870))) (.bad r1651)))) (.bad r10)) (.bad r1869)))
theorem valid148 : node148.valid ![0,7,0,0,0,1,0,0] ![0,10,0,0,0,5,3,3]=true := by decide +kernel
def node149 : Tree := .branch 1 7 node147 node148
theorem valid149 : node149.valid ![0,6,0,0,0,1,0,0] ![0,10,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid147,valid148⟩
def node150 : Tree := (.bad r6)
theorem valid150 : node150.valid ![0,6,0,0,0,1,0,4] ![0,10,0,0,0,5,3,4]=true := by decide +kernel
def node151 : Tree := .branch 7 4 node149 node150
theorem valid151 : node151.valid ![0,6,0,0,0,1,0,0] ![0,10,0,0,0,5,3,4]=true := Bool.and_eq_true_iff.mpr ⟨valid149,valid150⟩
def node152 : Tree := (.bad r1649)
theorem valid152 : node152.valid ![0,6,0,0,0,1,4,0] ![0,10,0,0,0,5,4,4]=true := by decide +kernel
def node153 : Tree := .branch 6 4 node151 node152
theorem valid153 : node153.valid ![0,6,0,0,0,1,0,0] ![0,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid151,valid152⟩
def node154 : Tree := .branch 5 1 node146 node153
theorem valid154 : node154.valid ![0,6,0,0,0,0,0,0] ![0,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid146,valid153⟩
def node155 : Tree := .branch 1 6 node145 node154
theorem valid155 : node155.valid ![0,5,0,0,0,0,0,0] ![0,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid145,valid154⟩
def node156 : Tree := (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.branch 6 2 (.branch 7 4 .skip (.bad r1)) (.bad r2))) (.bad r3))) (.bad r4))))
theorem valid156 : node156.valid ![1,5,0,0,0,0,0,0] ![5,5,0,0,0,0,4,4]=true := by decide +kernel
def node157 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 (.branch 7 2 .skip (.bad r15)) (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10)))
theorem valid157 : node157.valid ![1,5,0,0,0,1,0,0] ![1,5,0,0,0,5,4,3]=true := by decide +kernel
def node158 : Tree := (.branch 5 2 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 7 3 (.branch 6 4 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r13)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 (.branch 7 2 .skip (.bad r15)) (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.branch 5 3 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r11)))) (.bad r4760))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r4761)))) (.bad r12)) (.bad r10)))
theorem valid158 : node158.valid ![2,5,0,0,0,1,0,0] ![5,5,0,0,0,5,4,3]=true := by decide +kernel
def node159 : Tree := .branch 0 2 node157 node158
theorem valid159 : node159.valid ![1,5,0,0,0,1,0,0] ![5,5,0,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid157,valid158⟩
def node160 : Tree := (.bad r6)
theorem valid160 : node160.valid ![1,5,0,0,0,1,0,4] ![5,5,0,0,0,5,4,4]=true := by decide +kernel
def node161 : Tree := .branch 7 4 node159 node160
theorem valid161 : node161.valid ![1,5,0,0,0,1,0,0] ![5,5,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid159,valid160⟩
def node162 : Tree := .branch 5 1 node156 node161
theorem valid162 : node162.valid ![1,5,0,0,0,0,0,0] ![5,5,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid156,valid161⟩
def node163 : Tree := (.branch 0 2 (.branch 7 1 .skip (.branch 6 4 (.branch 1 7 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.branch 6 2 (.branch 7 4 .skip (.bad r1)) (.bad r2))) (.bad r3)))) (.branch 7 4 (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2272))) (.bad r3300))) (.bad r2055)))) (.bad r1868))) (.bad r4))) (.branch 1 10 (.branch 6 1 (.branch 7 4 .skip (.branch 1 7 .skip (.bad r1868))) (.branch 7 4 (.branch 0 3 (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 1 7 (.branch 6 2 .skip (.branch 7 3 .skip (.bad r2))) (.branch 7 3 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r3300))) (.bad r4147))) (.bad r3))) (.bad r4))) (.branch 1 9 (.branch 7 1 .skip (.branch 6 4 (.branch 0 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.branch 1 7 (.branch 6 2 .skip (.bad r2)) (.bad r4147))) (.bad r3))) (.branch 1 8 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.branch 0 5 (.branch 6 2 .skip (.bad r2)) (.bad r7053))) (.bad r3))) .skip)) (.bad r4))) .skip)) (.bad r1))) .skip))
theorem valid163 : node163.valid ![1,6,0,0,0,0,0,0] ![5,10,0,0,0,0,4,4]=true := by decide +kernel
def node164 : Tree := (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1650))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r1651))) (.bad r10)))
theorem valid164 : node164.valid ![1,6,0,0,0,1,0,0] ![1,6,0,0,0,5,3,3]=true := by decide +kernel
def node165 : Tree := (.branch 5 2 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 8 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.branch 7 3 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r2273))) (.bad r3301))) (.bad r8))) (.bad r9))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r3180))) (.bad r1651)) (.bad r3179))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r1650)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 5 .skip (.bad r2452))) (.bad r3180))) (.branch 5 4 (.branch 7 1 .skip (.bad r1870)) (.bad r2056))) (.bad r1651)) (.bad r3179)))) (.bad r10)) (.bad r1869)))
theorem valid165 : node165.valid ![1,7,0,0,0,1,0,0] ![1,10,0,0,0,5,3,3]=true := by decide +kernel
def node166 : Tree := .branch 1 7 node164 node165
theorem valid166 : node166.valid ![1,6,0,0,0,1,0,0] ![1,10,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid164,valid165⟩
def node167 : Tree := (.branch 0 3 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 1 8 (.branch 6 1 .skip (.bad r7)) (.bad r3301))) (.bad r8))) (.bad r9))) (.branch 1 9 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r7))) (.bad r8))) (.bad r9))) .skip))
theorem valid167 : node167.valid ![2,6,0,0,0,1,0,0] ![5,9,0,0,0,1,3,3]=true := by decide +kernel
def node168 : Tree := (.branch 1 7 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1650))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r4082))) (.bad r1651))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r1650)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 5 5 .skip (.bad r3391))) (.bad r3180))) (.branch 7 1 (.branch 5 4 .skip (.branch 1 8 (.branch 5 5 .skip (.bad r19)) (.bad r2056))) (.bad r1870))) (.bad r1651)) (.bad r3179))))
theorem valid168 : node168.valid ![2,6,0,0,0,2,0,0] ![2,9,0,0,0,5,2,2]=true := by decide +kernel
def node169 : Tree := (.branch 1 9 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r1650)))) (.branch 7 2 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 5 (.branch 5 4 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3179))) (.branch 6 2 (.branch 1 8 .skip (.bad r2056)) (.bad r17))) (.bad r19))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 0 5 (.branch 5 5 .skip (.bad r19)) (.bad r7054))) (.bad r5970))) .skip)) (.branch 6 1 (.branch 5 4 .skip (.branch 0 4 (.branch 1 7 (.branch 5 5 .skip (.bad r18)) (.bad r3180)) (.bad r5971))) (.bad r4082))) (.bad r1651))) .skip)
theorem valid169 : node169.valid ![3,6,0,0,0,2,0,0] ![5,9,0,0,0,5,2,2]=true := by decide +kernel
def node170 : Tree := .branch 0 3 node168 node169
theorem valid170 : node170.valid ![2,6,0,0,0,2,0,0] ![5,9,0,0,0,5,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid168,valid169⟩
def node171 : Tree := (.bad r10)
theorem valid171 : node171.valid ![2,6,0,0,0,2,0,3] ![5,9,0,0,0,5,2,3]=true := by decide +kernel
def node172 : Tree := .branch 7 3 node170 node171
theorem valid172 : node172.valid ![2,6,0,0,0,2,0,0] ![5,9,0,0,0,5,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid170,valid171⟩
def node173 : Tree := (.bad r4081)
theorem valid173 : node173.valid ![2,6,0,0,0,2,3,0] ![5,9,0,0,0,5,3,3]=true := by decide +kernel
def node174 : Tree := .branch 6 3 node172 node173
theorem valid174 : node174.valid ![2,6,0,0,0,2,0,0] ![5,9,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid172,valid173⟩
def node175 : Tree := .branch 5 2 node167 node174
theorem valid175 : node175.valid ![2,6,0,0,0,1,0,0] ![5,9,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid167,valid174⟩
def node176 : Tree := .skip
theorem valid176 : node176.valid ![2,10,0,0,0,1,0,0] ![5,10,0,0,0,5,3,3]=true := by decide +kernel
def node177 : Tree := .branch 1 10 node175 node176
theorem valid177 : node177.valid ![2,6,0,0,0,1,0,0] ![5,10,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid175,valid176⟩
def node178 : Tree := .branch 0 2 node166 node177
theorem valid178 : node178.valid ![1,6,0,0,0,1,0,0] ![5,10,0,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid166,valid177⟩
def node179 : Tree := (.bad r6)
theorem valid179 : node179.valid ![1,6,0,0,0,1,0,4] ![5,10,0,0,0,5,3,4]=true := by decide +kernel

end
end Profile61

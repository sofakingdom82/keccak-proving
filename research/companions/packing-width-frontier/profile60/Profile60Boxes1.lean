import Profile60Boxes0
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows19
import Profile60Rows20
import Profile60Rows21
import Profile60Rows4
import Profile60Rows5
import Profile60Rows6
import Profile60Rows7
import Profile60Rows8
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node90 : Tree := .branch 5 5 node88 node89
theorem valid90 : node90.valid ![0,5,0,0,1,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid88,valid89⟩
def node91 : Tree := .branch 1 5 node49 node90
theorem valid91 : node91.valid ![0,4,0,0,1,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid49,valid90⟩
def node92 : Tree := .branch 4 1 node40 node91
theorem valid92 : node92.valid ![0,4,0,0,0,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid40,valid91⟩
def node93 : Tree := .branch 1 4 node35 node92
theorem valid93 : node93.valid ![0,3,0,0,0,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid35,valid92⟩
def node94 : Tree := .branch 1 3 node24 node93
theorem valid94 : node94.valid ![0,2,0,0,0,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid24,valid93⟩
def node95 : Tree := .branch 1 2 node13 node94
theorem valid95 : node95.valid ![0,1,0,0,0,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid13,valid94⟩
def node96 : Tree := .branch 1 1 node2 node95
theorem valid96 : node96.valid ![0,0,0,0,0,0,0] ![5,10,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2,valid95⟩
def node97 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 3 (.branch 0 5 .skip (.branch 5 2 .skip (.branch 6 3 .skip (.bad r25)))) (.bad r26))) (.branch 6 4 (.branch 5 5 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r7)))) (.branch 5 4 (.branch 0 1 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 6 3 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 3 .skip (.bad r18)) (.bad r37))) (.bad r34))) (.bad r13))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 6 1 .skip (.branch 5 2 .skip (.bad r17))) (.bad r37))) (.bad r34))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r36)) (.bad r37))) (.bad r35))) (.bad r18)) (.bad r34)))) (.bad r13)))) (.bad r31))) (.bad r29)) (.bad r27)))
theorem valid97 : node97.valid ![0,0,0,1,0,0,0] ![5,0,0,1,7,5,4]=true := by decide +kernel
def node98 : Tree := (.branch 6 2 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r25))) (.bad r26)))
theorem valid98 : node98.valid ![0,1,0,1,0,0,0] ![5,1,0,1,0,5,4]=true := by decide +kernel
def node99 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7)))) (.branch 5 4 (.branch 0 1 (.branch 4 3 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r10))) (.branch 6 3 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.branch 4 5 (.branch 5 3 .skip (.bad r18)) (.bad r35))) (.bad r37))) (.bad r34))) (.bad r13))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r36))) (.bad r35))) (.bad r18)) (.bad r34))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r36)) (.bad r37))) (.bad r35))) (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 .skip (.bad r22))) (.branch 4 6 (.branch 6 1 .skip (.bad r20)) (.bad r37))) (.bad r35)))) (.bad r18)) (.bad r34)))) (.bad r13)))) (.bad r31)))
theorem valid99 : node99.valid ![0,1,0,1,1,0,0] ![5,1,0,1,7,4,3]=true := by decide +kernel
def node100 : Tree := (.bad r29)
theorem valid100 : node100.valid ![0,1,0,1,1,5,0] ![5,1,0,1,7,5,3]=true := by decide +kernel
def node101 : Tree := .branch 5 5 node99 node100
theorem valid101 : node101.valid ![0,1,0,1,1,0,0] ![5,1,0,1,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid99,valid100⟩
def node102 : Tree := (.bad r27)
theorem valid102 : node102.valid ![0,1,0,1,1,0,4] ![5,1,0,1,7,5,4]=true := by decide +kernel
def node103 : Tree := .branch 6 4 node101 node102
theorem valid103 : node103.valid ![0,1,0,1,1,0,0] ![5,1,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid101,valid102⟩
def node104 : Tree := .branch 4 1 node98 node103
theorem valid104 : node104.valid ![0,1,0,1,0,0,0] ![5,1,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid98,valid103⟩
def node105 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r26))) (.bad r1))))
theorem valid105 : node105.valid ![0,2,0,1,0,0,0] ![5,2,0,1,0,5,4]=true := by decide +kernel
def node106 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid106 : node106.valid ![0,2,0,1,1,0,0] ![5,2,0,1,1,4,3]=true := by decide +kernel
def node107 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r36)) (.bad r37))) (.bad r35))) (.bad r18)) (.bad r34))) (.bad r13)))
theorem valid107 : node107.valid ![0,2,0,1,2,0,0] ![0,2,0,1,7,3,3]=true := by decide +kernel
def node108 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 6 3 (.branch 0 2 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r36)) (.bad r37))) (.bad r35))) (.bad r18)) (.bad r34))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r36)) (.bad r37))) (.bad r35))) (.branch 4 7 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r36))) (.bad r2571))) (.bad r18)) (.bad r34)))) (.bad r13)))
theorem valid108 : node108.valid ![1,2,0,1,2,0,0] ![5,2,0,1,7,3,3]=true := by decide +kernel
def node109 : Tree := .branch 0 1 node107 node108
theorem valid109 : node109.valid ![0,2,0,1,2,0,0] ![5,2,0,1,7,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid107,valid108⟩
def node110 : Tree := (.bad r31)
theorem valid110 : node110.valid ![0,2,0,1,2,4,0] ![5,2,0,1,7,4,3]=true := by decide +kernel
def node111 : Tree := .branch 5 4 node109 node110
theorem valid111 : node111.valid ![0,2,0,1,2,0,0] ![5,2,0,1,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid109,valid110⟩
def node112 : Tree := .branch 4 2 node106 node111
theorem valid112 : node112.valid ![0,2,0,1,1,0,0] ![5,2,0,1,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid106,valid111⟩
def node113 : Tree := (.bad r29)
theorem valid113 : node113.valid ![0,2,0,1,1,5,0] ![5,2,0,1,7,5,3]=true := by decide +kernel
def node114 : Tree := .branch 5 5 node112 node113
theorem valid114 : node114.valid ![0,2,0,1,1,0,0] ![5,2,0,1,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid112,valid113⟩
def node115 : Tree := (.bad r27)
theorem valid115 : node115.valid ![0,2,0,1,1,0,4] ![5,2,0,1,7,5,4]=true := by decide +kernel
def node116 : Tree := .branch 6 4 node114 node115
theorem valid116 : node116.valid ![0,2,0,1,1,0,0] ![5,2,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid114,valid115⟩
def node117 : Tree := .branch 4 1 node105 node116
theorem valid117 : node117.valid ![0,2,0,1,0,0,0] ![5,2,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid105,valid116⟩
def node118 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r26))) (.bad r1))))
theorem valid118 : node118.valid ![0,3,0,1,0,0,0] ![5,3,0,1,0,5,4]=true := by decide +kernel
def node119 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r7)))) (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.branch 4 5 (.branch 6 1 .skip (.bad r17)) (.bad r35))) (.bad r37))) (.bad r34))) (.bad r13))) (.bad r31)))
theorem valid119 : node119.valid ![0,3,0,1,1,0,0] ![0,3,0,1,6,4,3]=true := by decide +kernel
def node120 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid120 : node120.valid ![1,3,0,1,1,0,0] ![5,3,0,1,1,4,3]=true := by decide +kernel
def node121 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 3 (.branch 6 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r18)) (.bad r37))) (.bad r34))) (.bad r13))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r30)))) (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r35))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r36))) (.bad r18)) (.bad r34))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r2618))) (.bad r34))) (.bad r2617))) (.bad r13)))) (.bad r31))
theorem valid121 : node121.valid ![1,3,0,1,2,0,0] ![5,3,0,1,6,4,3]=true := by decide +kernel
def node122 : Tree := .branch 4 2 node120 node121
theorem valid122 : node122.valid ![1,3,0,1,1,0,0] ![5,3,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid120,valid121⟩
def node123 : Tree := .branch 0 1 node119 node122
theorem valid123 : node123.valid ![0,3,0,1,1,0,0] ![5,3,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid119,valid122⟩
def node124 : Tree := (.bad r29)
theorem valid124 : node124.valid ![0,3,0,1,1,5,0] ![5,3,0,1,6,5,3]=true := by decide +kernel
def node125 : Tree := .branch 5 5 node123 node124
theorem valid125 : node125.valid ![0,3,0,1,1,0,0] ![5,3,0,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid123,valid124⟩
def node126 : Tree := (.bad r27)
theorem valid126 : node126.valid ![0,3,0,1,1,0,4] ![5,3,0,1,6,5,4]=true := by decide +kernel
def node127 : Tree := .branch 6 4 node125 node126
theorem valid127 : node127.valid ![0,3,0,1,1,0,0] ![5,3,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid125,valid126⟩
def node128 : Tree := .branch 4 1 node118 node127
theorem valid128 : node128.valid ![0,3,0,1,0,0,0] ![5,3,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid118,valid127⟩
def node129 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r26))) (.bad r25))) (.bad r1))))
theorem valid129 : node129.valid ![0,4,0,1,0,0,0] ![5,4,0,1,0,5,4]=true := by decide +kernel
def node130 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7)))) (.branch 5 4 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r35))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r681))) (.bad r34))) (.bad r13)) (.bad r680))) (.bad r31)))
theorem valid130 : node130.valid ![0,4,0,1,1,0,0] ![0,4,0,1,6,4,3]=true := by decide +kernel
def node131 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8))) (.bad r28))))
theorem valid131 : node131.valid ![1,4,0,1,1,0,0] ![5,4,0,1,1,4,3]=true := by decide +kernel
def node132 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r681))) (.bad r34))) (.bad r13)) (.bad r680))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r30)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r2215))) (.bad r34)) (.bad r2214))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r2215))) (.branch 6 1 (.branch 4 6 .skip (.bad r37)) (.bad r681))) (.bad r34)) (.bad r2214)))) (.bad r13)) (.bad r680)))) (.bad r31))
theorem valid132 : node132.valid ![1,4,0,1,2,0,0] ![5,4,0,1,6,4,3]=true := by decide +kernel
def node133 : Tree := .branch 4 2 node131 node132
theorem valid133 : node133.valid ![1,4,0,1,1,0,0] ![5,4,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid131,valid132⟩
def node134 : Tree := .branch 0 1 node130 node133
theorem valid134 : node134.valid ![0,4,0,1,1,0,0] ![5,4,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid130,valid133⟩
def node135 : Tree := (.bad r29)
theorem valid135 : node135.valid ![0,4,0,1,1,5,0] ![5,4,0,1,6,5,3]=true := by decide +kernel
def node136 : Tree := .branch 5 5 node134 node135
theorem valid136 : node136.valid ![0,4,0,1,1,0,0] ![5,4,0,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid134,valid135⟩
def node137 : Tree := (.bad r27)
theorem valid137 : node137.valid ![0,4,0,1,1,0,4] ![5,4,0,1,6,5,4]=true := by decide +kernel
def node138 : Tree := .branch 6 4 node136 node137
theorem valid138 : node138.valid ![0,4,0,1,1,0,0] ![5,4,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid136,valid137⟩
def node139 : Tree := .branch 4 1 node129 node138
theorem valid139 : node139.valid ![0,4,0,1,0,0,0] ![5,4,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid129,valid138⟩
def node140 : Tree := (.branch 1 6 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r798))) (.bad r1)))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 1 7 (.branch 6 3 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 4 .skip (.bad r1))) (.bad r25))) (.branch 6 4 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 1 9 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r1140))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r1371))) (.bad r1140))) (.bad r1268))))) (.bad r1033))) (.bad r798))) (.bad r910)))
theorem valid140 : node140.valid ![0,5,0,1,0,0,0] ![0,10,0,1,0,5,4]=true := by decide +kernel
def node141 : Tree := (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 5 .skip (.bad r2285))) (.bad r798))) (.bad r26))) (.bad r25))) (.bad r1)))
theorem valid141 : node141.valid ![1,5,0,1,0,0,0] ![5,5,0,1,0,5,4]=true := by decide +kernel
def node142 : Tree := (.branch 1 7 (.branch 6 2 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.bad r1)) (.bad r25))) (.bad r26)))) (.branch 6 4 (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r798)))) (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r1371))) (.branch 6 1 (.branch 1 10 .skip (.bad r1372)) (.bad r798)))) (.bad r1140)))) (.bad r1799))) (.bad r1033)))
theorem valid142 : node142.valid ![1,6,0,1,0,0,0] ![1,10,0,1,0,4,4]=true := by decide +kernel
def node143 : Tree := (.branch 1 10 (.branch 6 4 (.branch 5 1 .skip (.branch 0 3 (.branch 6 1 .skip (.branch 5 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 6 3 (.branch 5 2 .skip (.branch 5 3 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1140))) (.branch 6 2 (.branch 1 9 .skip (.bad r1922)) (.bad r26)))) (.bad r1799))) (.bad r798))) (.branch 1 9 (.branch 5 2 (.branch 6 3 .skip (.branch 1 7 .skip (.bad r1799))) (.branch 6 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 8 .skip (.bad r1140)) (.bad r26))) (.bad r798))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r26)) (.bad r4039))) (.bad r798))) .skip)) (.bad r25))) .skip))) (.bad r2325)) .skip)
theorem valid143 : node143.valid ![2,6,0,1,0,0,0] ![5,10,0,1,0,4,4]=true := by decide +kernel
def node144 : Tree := .branch 0 2 node142 node143
theorem valid144 : node144.valid ![1,6,0,1,0,0,0] ![5,10,0,1,0,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid142,valid143⟩
def node145 : Tree := (.bad r910)
theorem valid145 : node145.valid ![1,6,0,1,0,5,0] ![5,10,0,1,0,5,4]=true := by decide +kernel
def node146 : Tree := .branch 5 5 node144 node145
theorem valid146 : node146.valid ![1,6,0,1,0,0,0] ![5,10,0,1,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid144,valid145⟩
def node147 : Tree := .branch 1 6 node141 node146
theorem valid147 : node147.valid ![1,5,0,1,0,0,0] ![5,10,0,1,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid141,valid146⟩
def node148 : Tree := .branch 0 1 node140 node147
theorem valid148 : node148.valid ![0,5,0,1,0,0,0] ![5,10,0,1,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid140,valid147⟩
def node149 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r799))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r802))) (.bad r34)) (.bad r801))) (.bad r680))) (.bad r31)) (.bad r800)))
theorem valid149 : node149.valid ![0,5,0,1,1,0,0] ![0,5,0,1,6,4,3]=true := by decide +kernel
def node150 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r799))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r34)) (.bad r681)) (.bad r802))) (.bad r801))) (.bad r680))) (.bad r31)) (.bad r800)))
theorem valid150 : node150.valid ![0,6,0,1,1,0,0] ![0,6,0,1,5,4,3]=true := by decide +kernel
def node151 : Tree := (.branch 4 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1141))) (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r799))) (.bad r911))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 10 .skip (.bad r1373)) (.bad r799))) (.bad r911))) (.bad r1142))) (.bad r28))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1035))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r681))) (.branch 5 1 (.branch 6 1 .skip (.bad r802)) (.bad r1036))) (.bad r34)) (.bad r801)))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r912)) (.bad r1143)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r801)) (.bad r1036)))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 5 .skip (.bad r1376))) (.bad r1271))) (.bad r1269))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r802)) (.bad r1270))) (.bad r1035))) (.bad r1144)))) (.bad r1034)) (.bad r31)) (.bad r800)))
theorem valid151 : node151.valid ![0,7,0,1,1,0,0] ![0,10,0,1,5,4,3]=true := by decide +kernel
def node152 : Tree := .branch 1 7 node150 node151
theorem valid152 : node152.valid ![0,6,0,1,1,0,0] ![0,10,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid150,valid151⟩
def node153 : Tree := (.bad r913)
theorem valid153 : node153.valid ![0,6,0,1,6,0,0] ![0,10,0,1,6,4,3]=true := by decide +kernel
def node154 : Tree := .branch 4 6 node152 node153
theorem valid154 : node154.valid ![0,6,0,1,1,0,0] ![0,10,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid152,valid153⟩
def node155 : Tree := .branch 1 6 node149 node154
theorem valid155 : node155.valid ![0,5,0,1,1,0,0] ![0,10,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid149,valid154⟩
def node156 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 2 (.branch 5 4 .skip (.bad r8)) (.bad r2286))) (.bad r799))) (.bad r28))))
theorem valid156 : node156.valid ![1,5,0,1,1,0,0] ![5,5,0,1,1,4,3]=true := by decide +kernel
def node157 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r802)) (.bad r1641))) (.bad r34)) (.bad r801))) (.bad r680))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r30)) (.bad r2287)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r36))) (.branch 4 5 (.branch 6 1 .skip (.bad r681)) (.bad r1641))) (.bad r34)) (.bad r801))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 6 .skip (.bad r3305))) (.bad r802))) (.branch 4 5 (.branch 6 1 .skip (.bad r681)) (.bad r1641))) (.bad r34)) (.bad r801)))) (.bad r680)))) (.bad r31)) (.bad r800))
theorem valid157 : node157.valid ![1,5,0,1,2,0,0] ![5,5,0,1,6,4,3]=true := by decide +kernel
def node158 : Tree := .branch 4 2 node156 node157
theorem valid158 : node158.valid ![1,5,0,1,1,0,0] ![5,5,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid156,valid157⟩
def node159 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r799))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1728))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r801))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r681))) (.bad r802))) (.bad r680)) (.bad r1729))) (.bad r800)))
theorem valid159 : node159.valid ![1,6,0,1,1,0,0] ![1,6,0,1,5,3,3]=true := by decide +kernel
def node160 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 3 (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r799)))) (.branch 6 3 (.branch 5 1 .skip (.branch 5 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1373))) (.branch 6 2 (.branch 1 10 .skip (.bad r1374)) (.bad r799)))) (.bad r1141))) (.bad r911))) (.branch 5 3 (.branch 6 3 (.branch 1 8 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r912))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r801)) (.bad r1036)))) (.branch 5 1 (.branch 4 5 .skip (.bad r802)) (.bad r1035))) (.bad r1729))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1375)) (.bad r912))) (.bad r1143))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 5 .skip (.bad r1376))) (.bad r1869))) (.branch 6 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1036)) (.bad r1271))) (.bad r1035))) (.bad r1144)) (.bad r1868)))) (.bad r800)) (.bad r1034)))
theorem valid160 : node160.valid ![1,7,0,1,1,0,0] ![1,10,0,1,5,3,3]=true := by decide +kernel
def node161 : Tree := .branch 1 7 node159 node160
theorem valid161 : node161.valid ![1,6,0,1,1,0,0] ![1,10,0,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid159,valid160⟩
def node162 : Tree := (.branch 0 3 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 7 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.branch 5 1 (.branch 1 9 .skip (.branch 6 3 .skip (.bad r1141))) (.branch 6 3 (.branch 1 9 .skip (.bad r1923)) (.bad r28)))) (.bad r799))) (.bad r911))) (.branch 1 9 (.branch 6 1 .skip (.branch 5 3 (.branch 0 4 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 5 1 (.branch 1 8 .skip (.bad r1141)) (.bad r28))) (.bad r799))) (.branch 1 8 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 0 5 (.branch 5 1 .skip (.bad r28)) (.bad r4040))) (.bad r799))) .skip)) (.bad r911))) .skip))
theorem valid162 : node162.valid ![2,6,0,1,1,0,0] ![5,9,0,1,1,3,3]=true := by decide +kernel
def node163 : Tree := (.branch 1 7 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1728))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r801)) (.bad r1641)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r681))) (.bad r802))) (.bad r680)) (.bad r1729))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r912)) (.bad r1728)))) (.branch 6 2 (.branch 6 1 (.branch 1 8 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r801)) (.bad r1036)))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 5 .skip (.bad r1924))) (.bad r2400))) (.bad r1868))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 8 (.branch 4 5 .skip (.bad r802)) (.bad r1869))) (.bad r1035))) (.bad r1729))) (.bad r1034)))
theorem valid163 : node163.valid ![2,6,0,1,2,0,0] ![2,9,0,1,5,3,2]=true := by decide +kernel
def node164 : Tree := (.branch 1 9 (.branch 4 3 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1034)) (.bad r3424))) (.bad r1728))) (.bad r912))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r1868))) (.branch 5 2 (.branch 1 8 .skip (.bad r2400)) (.bad r801))) (.bad r1641))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 0 5 (.branch 4 5 .skip (.bad r1641)) (.bad r4041))) (.bad r3426))) .skip)) (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1035)) (.bad r3425))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r681)) (.bad r2803)) (.bad r3427))) (.bad r33)) (.bad r802))) (.bad r680)) (.bad r1729))) .skip)
theorem valid164 : node164.valid ![3,6,0,1,2,0,0] ![5,9,0,1,5,3,2]=true := by decide +kernel
def node165 : Tree := .branch 0 3 node163 node164
theorem valid165 : node165.valid ![2,6,0,1,2,0,0] ![5,9,0,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid163,valid164⟩
def node166 : Tree := (.bad r800)
theorem valid166 : node166.valid ![2,6,0,1,2,0,3] ![5,9,0,1,5,3,3]=true := by decide +kernel
def node167 : Tree := .branch 6 3 node165 node166
theorem valid167 : node167.valid ![2,6,0,1,2,0,0] ![5,9,0,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid165,valid166⟩
def node168 : Tree := .branch 4 2 node162 node167
theorem valid168 : node168.valid ![2,6,0,1,1,0,0] ![5,9,0,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid162,valid167⟩
def node169 : Tree := .skip
theorem valid169 : node169.valid ![2,10,0,1,1,0,0] ![5,10,0,1,5,3,3]=true := by decide +kernel
def node170 : Tree := .branch 1 10 node168 node169
theorem valid170 : node170.valid ![2,6,0,1,1,0,0] ![5,10,0,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid168,valid169⟩
def node171 : Tree := .branch 0 2 node161 node170
theorem valid171 : node171.valid ![1,6,0,1,1,0,0] ![5,10,0,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid161,valid170⟩
def node172 : Tree := (.bad r913)
theorem valid172 : node172.valid ![1,6,0,1,6,0,0] ![5,10,0,1,6,3,3]=true := by decide +kernel
def node173 : Tree := .branch 4 6 node171 node172
theorem valid173 : node173.valid ![1,6,0,1,1,0,0] ![5,10,0,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid171,valid172⟩
def node174 : Tree := (.bad r1727)
theorem valid174 : node174.valid ![1,6,0,1,1,4,0] ![5,10,0,1,6,4,3]=true := by decide +kernel
def node175 : Tree := .branch 5 4 node173 node174
theorem valid175 : node175.valid ![1,6,0,1,1,0,0] ![5,10,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid173,valid174⟩
def node176 : Tree := .branch 1 6 node158 node175
theorem valid176 : node176.valid ![1,5,0,1,1,0,0] ![5,10,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid158,valid175⟩
def node177 : Tree := .branch 0 1 node155 node176
theorem valid177 : node177.valid ![0,5,0,1,1,0,0] ![5,10,0,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid155,valid176⟩
def node178 : Tree := (.bad r29)
theorem valid178 : node178.valid ![0,5,0,1,1,5,0] ![5,10,0,1,6,5,3]=true := by decide +kernel
def node179 : Tree := .branch 5 5 node177 node178
theorem valid179 : node179.valid ![0,5,0,1,1,0,0] ![5,10,0,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid177,valid178⟩

end
end Profile60

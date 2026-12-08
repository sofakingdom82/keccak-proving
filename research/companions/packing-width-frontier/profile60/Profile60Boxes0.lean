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
def node0 : Tree := (.branch 5 3 .skip (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))))
theorem valid0 : node0.valid ![0,0,0,0,0,0,0] ![5,0,0,0,0,5,4]=true := by decide +kernel
def node1 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r6))) (.bad r7))) (.branch 6 4 (.branch 5 5 (.branch 0 1 (.branch 4 3 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r10))) (.branch 6 3 (.branch 5 4 (.branch 4 4 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 6 2 .skip (.bad r19))) (.bad r17))) (.bad r18))) (.bad r15)) (.bad r13))) (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 4 7 (.branch 5 1 .skip (.bad r20)) (.bad r22))) (.bad r17))) (.bad r18))) (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 0 3 (.branch 4 5 .skip (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.bad r19))) (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 7 .skip (.bad r23)) (.bad r20))) (.bad r19)))) (.bad r18)))) (.bad r15)) (.bad r13)))) (.bad r12)) (.bad r9)))
theorem valid1 : node1.valid ![0,0,0,0,1,0,0] ![5,0,0,0,7,5,4]=true := by decide +kernel
def node2 : Tree := .branch 4 1 node0 node1
theorem valid2 : node2.valid ![0,0,0,0,0,0,0] ![5,0,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid0,valid1⟩
def node3 : Tree := (.branch 5 3 .skip (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))))
theorem valid3 : node3.valid ![0,1,0,0,0,0,0] ![5,1,0,0,0,5,4]=true := by decide +kernel
def node4 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8))) (.bad r1))))
theorem valid4 : node4.valid ![0,1,0,0,1,0,0] ![5,1,0,0,1,5,4]=true := by decide +kernel
def node5 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 .skip (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.bad r19))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid5 : node5.valid ![0,1,0,0,2,0,0] ![0,1,0,0,7,4,3]=true := by decide +kernel
def node6 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.bad r19))) (.bad r18))) (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.bad r19))) (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r21))) (.branch 5 1 (.branch 4 7 .skip (.bad r22)) (.bad r20))) (.bad r19)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid6 : node6.valid ![1,1,0,0,2,0,0] ![5,1,0,0,7,4,3]=true := by decide +kernel
def node7 : Tree := .branch 0 1 node5 node6
theorem valid7 : node7.valid ![0,1,0,0,2,0,0] ![5,1,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5,valid6⟩
def node8 : Tree := (.bad r12)
theorem valid8 : node8.valid ![0,1,0,0,2,5,0] ![5,1,0,0,7,5,3]=true := by decide +kernel
def node9 : Tree := .branch 5 5 node7 node8
theorem valid9 : node9.valid ![0,1,0,0,2,0,0] ![5,1,0,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid7,valid8⟩
def node10 : Tree := (.bad r9)
theorem valid10 : node10.valid ![0,1,0,0,2,0,4] ![5,1,0,0,7,5,4]=true := by decide +kernel
def node11 : Tree := .branch 6 4 node9 node10
theorem valid11 : node11.valid ![0,1,0,0,2,0,0] ![5,1,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid9,valid10⟩
def node12 : Tree := .branch 4 2 node4 node11
theorem valid12 : node12.valid ![0,1,0,0,1,0,0] ![5,1,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid4,valid11⟩
def node13 : Tree := .branch 4 1 node3 node12
theorem valid13 : node13.valid ![0,1,0,0,0,0,0] ![5,1,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid3,valid12⟩
def node14 : Tree := (.branch 6 2 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 .skip (.bad r3))) (.bad r1))))
theorem valid14 : node14.valid ![0,2,0,0,0,0,0] ![5,2,0,0,0,5,4]=true := by decide +kernel
def node15 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8))) (.bad r1))))
theorem valid15 : node15.valid ![0,2,0,0,1,0,0] ![5,2,0,0,1,5,4]=true := by decide +kernel
def node16 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.bad r19))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid16 : node16.valid ![0,2,0,0,2,0,0] ![0,2,0,0,7,4,3]=true := by decide +kernel
def node17 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 7 .skip (.bad r23)) (.bad r20))) (.bad r19))) (.bad r18))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 7 .skip (.bad r23)) (.bad r20))) (.bad r19))) (.branch 4 5 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r16))) (.branch 6 2 (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.branch 5 1 (.branch 4 7 .skip (.bad r22)) (.bad r20))) (.bad r19)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid17 : node17.valid ![1,2,0,0,2,0,0] ![5,2,0,0,7,4,3]=true := by decide +kernel
def node18 : Tree := .branch 0 1 node16 node17
theorem valid18 : node18.valid ![0,2,0,0,2,0,0] ![5,2,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid16,valid17⟩
def node19 : Tree := (.bad r12)
theorem valid19 : node19.valid ![0,2,0,0,2,5,0] ![5,2,0,0,7,5,3]=true := by decide +kernel
def node20 : Tree := .branch 5 5 node18 node19
theorem valid20 : node20.valid ![0,2,0,0,2,0,0] ![5,2,0,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid18,valid19⟩
def node21 : Tree := (.bad r9)
theorem valid21 : node21.valid ![0,2,0,0,2,0,4] ![5,2,0,0,7,5,4]=true := by decide +kernel
def node22 : Tree := .branch 6 4 node20 node21
theorem valid22 : node22.valid ![0,2,0,0,2,0,0] ![5,2,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid20,valid21⟩
def node23 : Tree := .branch 4 2 node15 node22
theorem valid23 : node23.valid ![0,2,0,0,1,0,0] ![5,2,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid15,valid22⟩
def node24 : Tree := .branch 4 1 node14 node23
theorem valid24 : node24.valid ![0,2,0,0,0,0,0] ![5,2,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid14,valid23⟩
def node25 : Tree := (.branch 6 2 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r1))))
theorem valid25 : node25.valid ![0,3,0,0,0,0,0] ![5,3,0,0,0,5,4]=true := by decide +kernel
def node26 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r6)) (.bad r8))) (.bad r1))))
theorem valid26 : node26.valid ![0,3,0,0,1,0,0] ![5,3,0,0,1,5,4]=true := by decide +kernel
def node27 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 7 .skip (.bad r23)) (.bad r20))) (.bad r19))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid27 : node27.valid ![0,3,0,0,2,0,0] ![0,3,0,0,7,4,3]=true := by decide +kernel
def node28 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r21))) (.branch 5 1 (.branch 4 7 .skip (.bad r22)) (.bad r20))) (.bad r19))) (.bad r18))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 6 2 (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r21)) (.bad r23)))) (.branch 5 1 (.branch 4 7 .skip (.bad r22)) (.bad r20))) (.bad r19))) (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 .skip (.bad r22))) (.branch 6 1 (.branch 4 7 .skip (.bad r23)) (.bad r20))) (.bad r19)) (.bad r2615)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid28 : node28.valid ![1,3,0,0,2,0,0] ![5,3,0,0,7,4,3]=true := by decide +kernel
def node29 : Tree := .branch 0 1 node27 node28
theorem valid29 : node29.valid ![0,3,0,0,2,0,0] ![5,3,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid27,valid28⟩
def node30 : Tree := (.bad r12)
theorem valid30 : node30.valid ![0,3,0,0,2,5,0] ![5,3,0,0,7,5,3]=true := by decide +kernel
def node31 : Tree := .branch 5 5 node29 node30
theorem valid31 : node31.valid ![0,3,0,0,2,0,0] ![5,3,0,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid29,valid30⟩
def node32 : Tree := (.bad r9)
theorem valid32 : node32.valid ![0,3,0,0,2,0,4] ![5,3,0,0,7,5,4]=true := by decide +kernel
def node33 : Tree := .branch 6 4 node31 node32
theorem valid33 : node33.valid ![0,3,0,0,2,0,0] ![5,3,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid31,valid32⟩
def node34 : Tree := .branch 4 2 node26 node33
theorem valid34 : node34.valid ![0,3,0,0,1,0,0] ![5,3,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid26,valid33⟩
def node35 : Tree := .branch 4 1 node25 node34
theorem valid35 : node35.valid ![0,3,0,0,0,0,0] ![5,3,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid25,valid34⟩
def node36 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r4))) (.bad r1))))
theorem valid36 : node36.valid ![0,4,0,0,0,0,0] ![5,4,0,0,0,5,4]=true := by decide +kernel
def node37 : Tree := (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 1 6 (.branch 6 2 .skip (.branch 5 4 (.branch 5 3 .skip (.branch 6 3 .skip (.bad r2))) (.bad r3))) (.branch 6 3 (.branch 5 3 .skip (.branch 1 7 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r3)) (.bad r4)))) (.branch 6 2 (.branch 5 4 .skip (.branch 1 8 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r4))) (.branch 5 5 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1263))) (.bad r1135)))) (.bad r1028)))) (.bad r905)))) (.bad r1)))
theorem valid37 : node37.valid ![0,5,0,0,0,0,0] ![0,10,0,0,0,5,4]=true := by decide +kernel
def node38 : Tree := (.branch 1 6 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r4))) (.bad r1)))) (.branch 5 1 (.branch 6 4 .skip (.branch 1 8 .skip (.branch 1 9 (.branch 0 5 .skip .skip) (.bad r1262)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 1 7 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r3)) (.bad r4)))) (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 5 .skip (.bad r1135))) (.bad r1796))) (.bad r1028)))) (.bad r905))) (.branch 1 10 (.branch 5 2 (.branch 1 9 .skip (.branch 0 3 .skip .skip)) (.branch 6 3 (.branch 0 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 1 7 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r4))) (.branch 6 1 (.branch 1 9 .skip (.branch 5 5 .skip (.bad r1135))) (.bad r1796)))) (.bad r2323))) (.branch 1 9 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 5 5 (.branch 6 1 .skip (.branch 1 7 .skip (.bad r1796))) (.branch 6 1 (.branch 0 5 (.branch 1 8 .skip (.bad r1135)) (.bad r4035)) (.bad r4)))) (.bad r2323))) .skip)) (.bad r905))) .skip)) (.bad r1))))
theorem valid38 : node38.valid ![1,5,0,0,0,0,0] ![5,10,0,0,0,5,4]=true := by decide +kernel
def node39 : Tree := .branch 0 1 node37 node38
theorem valid39 : node39.valid ![0,5,0,0,0,0,0] ![5,10,0,0,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid37,valid38⟩
def node40 : Tree := .branch 1 5 node36 node39
theorem valid40 : node40.valid ![0,4,0,0,0,0,0] ![5,10,0,0,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid36,valid39⟩
def node41 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))) (.bad r1))))
theorem valid41 : node41.valid ![0,4,0,0,1,0,0] ![5,4,0,0,1,5,4]=true := by decide +kernel
def node42 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23))) (.bad r679))) (.bad r19)) (.bad r678))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid42 : node42.valid ![0,4,0,0,2,0,0] ![0,4,0,0,7,4,3]=true := by decide +kernel
def node43 : Tree := (.branch 4 3 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r8)) (.bad r11))) (.bad r10)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r16))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23))) (.bad r679))) (.bad r19)) (.bad r678))) (.bad r18))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r679)) (.bad r2213))) (.bad r19)) (.bad r678))) (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r679))) (.branch 4 6 (.branch 6 1 .skip (.bad r20)) (.bad r2213))) (.bad r19)) (.bad r678)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid43 : node43.valid ![1,4,0,0,2,0,0] ![5,4,0,0,7,4,3]=true := by decide +kernel
def node44 : Tree := .branch 0 1 node42 node43
theorem valid44 : node44.valid ![0,4,0,0,2,0,0] ![5,4,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid42,valid43⟩
def node45 : Tree := (.bad r12)
theorem valid45 : node45.valid ![0,4,0,0,2,5,0] ![5,4,0,0,7,5,3]=true := by decide +kernel
def node46 : Tree := .branch 5 5 node44 node45
theorem valid46 : node46.valid ![0,4,0,0,2,0,0] ![5,4,0,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid44,valid45⟩
def node47 : Tree := (.bad r9)
theorem valid47 : node47.valid ![0,4,0,0,2,0,4] ![5,4,0,0,7,5,4]=true := by decide +kernel
def node48 : Tree := .branch 6 4 node46 node47
theorem valid48 : node48.valid ![0,4,0,0,2,0,0] ![5,4,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid46,valid47⟩
def node49 : Tree := .branch 4 2 node41 node48
theorem valid49 : node49.valid ![0,4,0,0,1,0,0] ![5,4,0,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid41,valid48⟩
def node50 : Tree := (.branch 1 6 (.branch 6 2 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 4 .skip (.bad r1)) (.bad r7)))) (.branch 6 4 (.branch 5 1 .skip (.branch 1 7 (.branch 6 2 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r6))) (.bad r7))) (.branch 6 3 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8)))) (.branch 1 9 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1136))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r1366))) (.bad r1136))) (.bad r1264))))) (.bad r1029)))) (.bad r906)))
theorem valid50 : node50.valid ![0,5,0,0,1,0,0] ![0,10,0,0,1,4,4]=true := by decide +kernel
def node51 : Tree := (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.bad r1)) (.bad r6))) (.bad r7))) (.bad r8))))
theorem valid51 : node51.valid ![1,5,0,0,1,0,0] ![5,5,0,0,1,4,4]=true := by decide +kernel
def node52 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8)))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 1 8 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.branch 6 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r1366))) (.bad r1136)))) (.bad r1797))) (.bad r1029)))) (.branch 1 10 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 3 (.branch 5 2 .skip (.branch 0 3 (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8)))) (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 1 9 .skip (.branch 6 1 .skip (.bad r1136))) (.branch 6 1 (.branch 1 9 .skip (.bad r1919)) (.bad r8)))) (.bad r1797))) (.branch 1 9 (.branch 0 4 (.branch 6 1 .skip (.branch 5 4 (.branch 5 3 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1797))) (.branch 6 2 (.branch 1 8 .skip (.bad r1136)) (.bad r7))) (.bad r8))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 5 (.branch 5 4 .skip (.bad r8)) (.bad r4036))) (.bad r3418))) .skip)) .skip))) (.bad r2324))) .skip)) (.bad r906))
theorem valid52 : node52.valid ![1,6,0,0,1,0,0] ![5,10,0,0,1,4,4]=true := by decide +kernel
def node53 : Tree := .branch 1 6 node51 node52
theorem valid53 : node53.valid ![1,5,0,0,1,0,0] ![5,10,0,0,1,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid51,valid52⟩
def node54 : Tree := .branch 0 1 node50 node53
theorem valid54 : node54.valid ![0,5,0,0,1,0,0] ![5,10,0,0,1,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid50,valid53⟩
def node55 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r679)) (.bad r797))) (.bad r19)) (.bad r678))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid55 : node55.valid ![0,5,0,0,2,0,0] ![0,5,0,0,7,4,3]=true := by decide +kernel
def node56 : Tree := (.branch 6 1 .skip (.branch 5 3 (.branch 1 7 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r10))) (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11)))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1137))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1367))) (.bad r1137))) (.bad r1265))))) (.bad r795)))
theorem valid56 : node56.valid ![0,6,0,0,2,0,0] ![0,10,0,0,2,3,3]=true := by decide +kernel
def node57 : Tree := (.branch 6 3 (.branch 1 7 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r908))) (.branch 6 2 (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r679))) (.branch 4 6 (.branch 6 1 .skip (.bad r20)) (.bad r797))) (.bad r678))) (.bad r18)) (.bad r909))) (.branch 4 7 (.branch 1 8 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r796))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r797))) (.bad r1031))) (.bad r909)) (.bad r1030))) (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1369)) (.bad r796))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 6 .skip (.bad r1267))) (.bad r1031))) (.branch 6 1 (.branch 4 5 .skip (.branch 1 9 (.branch 4 6 .skip (.bad r797)) (.bad r1266))) (.bad r1139))) (.bad r909)) (.bad r1030))) (.bad r1138))) (.bad r1032))) (.bad r13))
theorem valid57 : node57.valid ![0,6,0,0,3,0,0] ![0,10,0,0,7,3,3]=true := by decide +kernel
def node58 : Tree := .branch 4 3 node56 node57
theorem valid58 : node58.valid ![0,6,0,0,2,0,0] ![0,10,0,0,7,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid56,valid57⟩
def node59 : Tree := (.bad r907)
theorem valid59 : node59.valid ![0,6,0,0,2,4,0] ![0,10,0,0,7,4,3]=true := by decide +kernel
def node60 : Tree := .branch 5 4 node58 node59
theorem valid60 : node60.valid ![0,6,0,0,2,0,0] ![0,10,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid58,valid59⟩
def node61 : Tree := .branch 1 6 node55 node60
theorem valid61 : node61.valid ![0,5,0,0,2,0,0] ![0,10,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid55,valid60⟩
def node62 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r19)) (.bad r20)) (.bad r679))) (.bad r678))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid62 : node62.valid ![1,5,0,0,2,0,0] ![1,5,0,0,6,4,3]=true := by decide +kernel
def node63 : Tree := (.branch 5 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r795)))) (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2283))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r678))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r679))) (.bad r18)) (.bad r2284))) (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r796))) (.bad r2283))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r678)) (.bad r797)))) (.branch 4 6 (.branch 5 1 .skip (.branch 0 4 (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20)) (.bad r3301))) (.bad r679))) (.bad r18)) (.bad r2284)))) (.bad r13))) (.bad r2282))
theorem valid63 : node63.valid ![2,5,0,0,2,0,0] ![5,5,0,0,6,4,3]=true := by decide +kernel
def node64 : Tree := .branch 0 2 node62 node63
theorem valid64 : node64.valid ![1,5,0,0,2,0,0] ![5,5,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid62,valid63⟩
def node65 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r908))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r678)) (.bad r797)))) (.branch 5 1 (.branch 4 6 .skip (.bad r679)) (.bad r1726))) (.bad r909))) (.bad r13)) (.bad r1725)))
theorem valid65 : node65.valid ![1,6,0,0,2,0,0] ![1,6,0,0,6,3,3]=true := by decide +kernel
def node66 : Tree := (.branch 6 3 (.branch 4 3 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r795)))) (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r1367))) (.branch 6 1 (.branch 1 10 .skip (.bad r1368)) (.bad r795)))) (.bad r1137)))) (.branch 5 3 (.branch 1 8 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r796)) (.bad r908)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r797))) (.bad r1031))) (.bad r909)) (.bad r1030))) (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1369))) (.branch 6 2 (.branch 1 10 .skip (.bad r1370)) (.bad r796))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 1 9 .skip (.bad r1267))) (.bad r1031))) (.branch 4 5 (.branch 6 1 .skip (.bad r1139)) (.bad r1867))) (.bad r909)) (.bad r1030)))) (.bad r1725))) (.bad r1798))
theorem valid66 : node66.valid ![1,7,0,0,2,0,0] ![1,10,0,0,6,3,3]=true := by decide +kernel
def node67 : Tree := .branch 1 7 node65 node66
theorem valid67 : node67.valid ![1,6,0,0,2,0,0] ![1,10,0,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid65,valid66⟩
def node68 : Tree := (.branch 0 3 (.branch 6 1 .skip (.branch 5 3 (.branch 1 7 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11)))) (.branch 6 3 (.branch 5 1 .skip (.branch 5 2 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1137))) (.branch 6 2 (.branch 1 9 .skip (.bad r1920)) (.bad r11)))) (.bad r1798))) (.bad r795))) (.branch 1 9 (.branch 5 1 (.branch 6 3 .skip (.branch 1 7 .skip (.bad r1798))) (.branch 6 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 8 .skip (.bad r1137)) (.bad r11))) (.bad r795))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r11)) (.bad r4037))) (.bad r795))) .skip)) (.bad r10))) .skip))
theorem valid68 : node68.valid ![2,6,0,0,2,0,0] ![5,9,0,0,2,3,3]=true := by decide +kernel
def node69 : Tree := (.branch 1 7 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r796))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r678)) (.bad r797)))) (.branch 5 1 (.branch 4 6 .skip (.bad r679)) (.bad r1726))) (.bad r909))) (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 9 .skip (.bad r1921)) (.bad r796))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 4 6 .skip (.bad r1267))) (.bad r1031))) (.branch 6 1 (.branch 4 5 .skip (.branch 1 8 (.branch 4 6 .skip (.bad r797)) (.bad r1867))) (.bad r1726))) (.bad r909)) (.bad r1030))))
theorem valid69 : node69.valid ![2,6,0,0,3,0,0] ![2,9,0,0,6,2,2]=true := by decide +kernel
def node70 : Tree := (.branch 1 9 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 6 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r796))) (.bad r908))) (.branch 6 2 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r678)) (.bad r797)))) (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 6 .skip (.bad r2399))) (.bad r2801))) (.bad r1030))) (.branch 1 8 (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3422))) (.bad r3420)) .skip)) (.branch 5 1 (.branch 4 5 .skip (.branch 0 4 (.branch 1 7 (.branch 4 6 .skip (.bad r679)) (.bad r1031)) (.bad r3421))) (.bad r1726))) (.bad r909))) .skip)
theorem valid70 : node70.valid ![3,6,0,0,3,0,0] ![5,9,0,0,6,2,2]=true := by decide +kernel
def node71 : Tree := .branch 0 3 node69 node70
theorem valid71 : node71.valid ![2,6,0,0,3,0,0] ![5,9,0,0,6,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid69,valid70⟩
def node72 : Tree := (.bad r13)
theorem valid72 : node72.valid ![2,6,0,0,3,0,3] ![5,9,0,0,6,2,3]=true := by decide +kernel
def node73 : Tree := .branch 6 3 node71 node72
theorem valid73 : node73.valid ![2,6,0,0,3,0,0] ![5,9,0,0,6,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid71,valid72⟩
def node74 : Tree := (.bad r1725)
theorem valid74 : node74.valid ![2,6,0,0,3,3,0] ![5,9,0,0,6,3,3]=true := by decide +kernel
def node75 : Tree := .branch 5 3 node73 node74
theorem valid75 : node75.valid ![2,6,0,0,3,0,0] ![5,9,0,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid73,valid74⟩
def node76 : Tree := .branch 4 3 node68 node75
theorem valid76 : node76.valid ![2,6,0,0,2,0,0] ![5,9,0,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid68,valid75⟩
def node77 : Tree := .skip
theorem valid77 : node77.valid ![2,10,0,0,2,0,0] ![5,10,0,0,6,3,3]=true := by decide +kernel
def node78 : Tree := .branch 1 10 node76 node77
theorem valid78 : node78.valid ![2,6,0,0,2,0,0] ![5,10,0,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid76,valid77⟩
def node79 : Tree := .branch 0 2 node67 node78
theorem valid79 : node79.valid ![1,6,0,0,2,0,0] ![5,10,0,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid67,valid78⟩
def node80 : Tree := (.bad r907)
theorem valid80 : node80.valid ![1,6,0,0,2,4,0] ![5,10,0,0,6,4,3]=true := by decide +kernel
def node81 : Tree := .branch 5 4 node79 node80
theorem valid81 : node81.valid ![1,6,0,0,2,0,0] ![5,10,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid79,valid80⟩
def node82 : Tree := .branch 1 6 node64 node81
theorem valid82 : node82.valid ![1,5,0,0,2,0,0] ![5,10,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid64,valid81⟩
def node83 : Tree := (.bad r1640)
theorem valid83 : node83.valid ![1,5,0,0,7,0,0] ![5,10,0,0,7,4,3]=true := by decide +kernel
def node84 : Tree := .branch 4 7 node82 node83
theorem valid84 : node84.valid ![1,5,0,0,2,0,0] ![5,10,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid82,valid83⟩
def node85 : Tree := .branch 0 1 node61 node84
theorem valid85 : node85.valid ![0,5,0,0,2,0,0] ![5,10,0,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid61,valid84⟩
def node86 : Tree := (.bad r9)
theorem valid86 : node86.valid ![0,5,0,0,2,0,4] ![5,10,0,0,7,4,4]=true := by decide +kernel
def node87 : Tree := .branch 6 4 node85 node86
theorem valid87 : node87.valid ![0,5,0,0,2,0,0] ![5,10,0,0,7,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid85,valid86⟩
def node88 : Tree := .branch 4 2 node54 node87
theorem valid88 : node88.valid ![0,5,0,0,1,0,0] ![5,10,0,0,7,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid54,valid87⟩
def node89 : Tree := (.bad r794)
theorem valid89 : node89.valid ![0,5,0,0,1,5,0] ![5,10,0,0,7,5,4]=true := by decide +kernel

end
end Profile60

import Profile61Rows0
import Profile61Rows29
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node0 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.branch 7 3 .skip (.bad r2)))) (.branch 7 4 (.branch 0 1 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 .skip (.branch 6 3 (.branch 5 4 .skip (.branch 6 2 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 .skip (.branch 6 2 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.bad r17))) (.bad r14))) (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.bad r17))) (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17)))) (.bad r14)))) (.bad r12)) (.bad r10)))) (.bad r6)))
theorem valid0 : node0.valid ![0,0,0,0,0,0,0,0] ![5,0,0,0,0,6,4,4]=true := by decide +kernel
def node1 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r22))) (.branch 7 3 (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r31))) (.bad r27))) (.bad r25)) (.bad r24))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24))))
theorem valid1 : node1.valid ![0,0,0,0,1,0,0,0] ![5,0,0,0,1,5,4,3]=true := by decide +kernel
def node2 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 5 2 .skip (.bad r38))) (.bad r36))) (.bad r37))) (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 7 1 .skip (.branch 6 2 (.branch 7 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r24)) (.bad r36))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38)))) (.bad r24)) (.bad r37)))))
theorem valid2 : node2.valid ![0,0,0,0,2,0,0,0] ![5,0,0,0,2,4,3,3]=true := by decide +kernel
def node3 : Tree := (.branch 4 4 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r44)) (.bad r46))) (.bad r43))) (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 7 .skip (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57))) (.bad r50)))
theorem valid3 : node3.valid ![0,0,0,0,3,0,0,0] ![0,0,0,0,8,3,3,2]=true := by decide +kernel
def node4 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r45))) (.branch 0 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45)))))
theorem valid4 : node4.valid ![1,0,0,0,3,0,0,0] ![5,0,0,0,3,3,3,2]=true := by decide +kernel
def node5 : Tree := (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 7 .skip (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid5 : node5.valid ![1,0,0,0,4,0,0,0] ![1,0,0,0,8,3,2,2]=true := by decide +kernel
def node6 : Tree := (.branch 4 5 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 6 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 7 .skip (.bad r62))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.branch 4 6 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r58))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 8 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 7 (.branch 7 1 .skip (.bad r56)) (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61)))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid6 : node6.valid ![2,0,0,0,4,0,0,0] ![5,0,0,0,8,3,2,2]=true := by decide +kernel
def node7 : Tree := .branch 0 2 node5 node6
theorem valid7 : node7.valid ![1,0,0,0,4,0,0,0] ![5,0,0,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5,valid6⟩
def node8 : Tree := (.bad r50)
theorem valid8 : node8.valid ![1,0,0,0,4,0,3,0] ![5,0,0,0,8,3,3,2]=true := by decide +kernel
def node9 : Tree := .branch 6 3 node7 node8
theorem valid9 : node9.valid ![1,0,0,0,4,0,0,0] ![5,0,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid7,valid8⟩
def node10 : Tree := .branch 4 4 node4 node9
theorem valid10 : node10.valid ![1,0,0,0,3,0,0,0] ![5,0,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4,valid9⟩
def node11 : Tree := .branch 0 1 node3 node10
theorem valid11 : node11.valid ![0,0,0,0,3,0,0,0] ![5,0,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3,valid10⟩
def node12 : Tree := (.bad r49)
theorem valid12 : node12.valid ![0,0,0,0,3,4,0,0] ![5,0,0,0,8,4,3,2]=true := by decide +kernel
def node13 : Tree := .branch 5 4 node11 node12
theorem valid13 : node13.valid ![0,0,0,0,3,0,0,0] ![5,0,0,0,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid11,valid12⟩
def node14 : Tree := (.bad r42)
theorem valid14 : node14.valid ![0,0,0,0,3,0,0,3] ![5,0,0,0,8,4,3,3]=true := by decide +kernel
def node15 : Tree := .branch 7 3 node13 node14
theorem valid15 : node15.valid ![0,0,0,0,3,0,0,0] ![5,0,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid13,valid14⟩
def node16 : Tree := .branch 4 3 node2 node15
theorem valid16 : node16.valid ![0,0,0,0,2,0,0,0] ![5,0,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2,valid15⟩
def node17 : Tree := (.bad r41)
theorem valid17 : node17.valid ![0,0,0,0,2,5,0,0] ![5,0,0,0,8,5,3,3]=true := by decide +kernel
def node18 : Tree := .branch 5 5 node16 node17
theorem valid18 : node18.valid ![0,0,0,0,2,0,0,0] ![5,0,0,0,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid16,valid17⟩
def node19 : Tree := (.bad r34)
theorem valid19 : node19.valid ![0,0,0,0,2,0,4,0] ![5,0,0,0,8,5,4,3]=true := by decide +kernel
def node20 : Tree := .branch 6 4 node18 node19
theorem valid20 : node20.valid ![0,0,0,0,2,0,0,0] ![5,0,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid18,valid19⟩
def node21 : Tree := .branch 4 2 node1 node20
theorem valid21 : node21.valid ![0,0,0,0,1,0,0,0] ![5,0,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1,valid20⟩
def node22 : Tree := (.bad r32)
theorem valid22 : node22.valid ![0,0,0,0,1,6,0,0] ![5,0,0,0,8,6,4,3]=true := by decide +kernel
def node23 : Tree := .branch 5 6 node21 node22
theorem valid23 : node23.valid ![0,0,0,0,1,0,0,0] ![5,0,0,0,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid21,valid22⟩
def node24 : Tree := (.bad r21)
theorem valid24 : node24.valid ![0,0,0,0,1,0,0,4] ![5,0,0,0,8,6,4,4]=true := by decide +kernel
def node25 : Tree := .branch 7 4 node23 node24
theorem valid25 : node25.valid ![0,0,0,0,1,0,0,0] ![5,0,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid23,valid24⟩
def node26 : Tree := .branch 4 1 node0 node25
theorem valid26 : node26.valid ![0,0,0,0,0,0,0,0] ![5,0,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid0,valid25⟩
def node27 : Tree := (.branch 6 2 .skip (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))))
theorem valid27 : node27.valid ![0,1,0,0,0,0,0,0] ![5,1,0,0,0,0,4,4]=true := by decide +kernel
def node28 : Tree := (.branch 7 4 (.branch 0 1 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17)))) (.bad r14)))) (.bad r12)) (.bad r10)))) (.bad r6))
theorem valid28 : node28.valid ![0,1,0,0,0,1,0,0] ![5,1,0,0,0,6,4,4]=true := by decide +kernel
def node29 : Tree := .branch 5 1 node27 node28
theorem valid29 : node29.valid ![0,1,0,0,0,0,0,0] ![5,1,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid27,valid28⟩
def node30 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24))))
theorem valid30 : node30.valid ![0,1,0,0,1,0,0,0] ![5,1,0,0,1,5,4,3]=true := by decide +kernel
def node31 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r22))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r40)) (.bad r39))) (.bad r38)))) (.bad r24)) (.bad r37)))))
theorem valid31 : node31.valid ![0,1,0,0,2,0,0,0] ![5,1,0,0,2,4,3,3]=true := by decide +kernel
def node32 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 7 .skip (.bad r62))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57))) (.bad r50)))
theorem valid32 : node32.valid ![0,1,0,0,3,0,0,0] ![0,1,0,0,8,3,3,2]=true := by decide +kernel
def node33 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 0 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r36)) (.bad r46))) (.bad r48))) (.bad r45)))))
theorem valid33 : node33.valid ![1,1,0,0,3,0,0,0] ![5,1,0,0,3,3,3,2]=true := by decide +kernel
def node34 : Tree := (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r62)) (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid34 : node34.valid ![1,1,0,0,4,0,0,0] ![1,1,0,0,8,3,2,2]=true := by decide +kernel
def node35 : Tree := (.branch 4 5 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 6 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r56))) (.branch 5 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r62)) (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.branch 4 6 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r58))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 7 .skip (.bad r62))) (.branch 4 7 (.branch 7 1 .skip (.bad r56)) (.bad r63))) (.branch 4 7 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r60)) (.bad r64))) (.bad r61)))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid35 : node35.valid ![2,1,0,0,4,0,0,0] ![5,1,0,0,8,3,2,2]=true := by decide +kernel
def node36 : Tree := .branch 0 2 node34 node35
theorem valid36 : node36.valid ![1,1,0,0,4,0,0,0] ![5,1,0,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid34,valid35⟩
def node37 : Tree := (.bad r50)
theorem valid37 : node37.valid ![1,1,0,0,4,0,3,0] ![5,1,0,0,8,3,3,2]=true := by decide +kernel
def node38 : Tree := .branch 6 3 node36 node37
theorem valid38 : node38.valid ![1,1,0,0,4,0,0,0] ![5,1,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid36,valid37⟩
def node39 : Tree := .branch 4 4 node33 node38
theorem valid39 : node39.valid ![1,1,0,0,3,0,0,0] ![5,1,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid33,valid38⟩
def node40 : Tree := .branch 0 1 node32 node39
theorem valid40 : node40.valid ![0,1,0,0,3,0,0,0] ![5,1,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid32,valid39⟩
def node41 : Tree := (.bad r49)
theorem valid41 : node41.valid ![0,1,0,0,3,4,0,0] ![5,1,0,0,8,4,3,2]=true := by decide +kernel
def node42 : Tree := .branch 5 4 node40 node41
theorem valid42 : node42.valid ![0,1,0,0,3,0,0,0] ![5,1,0,0,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid40,valid41⟩
def node43 : Tree := (.bad r42)
theorem valid43 : node43.valid ![0,1,0,0,3,0,0,3] ![5,1,0,0,8,4,3,3]=true := by decide +kernel
def node44 : Tree := .branch 7 3 node42 node43
theorem valid44 : node44.valid ![0,1,0,0,3,0,0,0] ![5,1,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid42,valid43⟩
def node45 : Tree := .branch 4 3 node31 node44
theorem valid45 : node45.valid ![0,1,0,0,2,0,0,0] ![5,1,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid31,valid44⟩
def node46 : Tree := (.bad r41)
theorem valid46 : node46.valid ![0,1,0,0,2,5,0,0] ![5,1,0,0,8,5,3,3]=true := by decide +kernel
def node47 : Tree := .branch 5 5 node45 node46
theorem valid47 : node47.valid ![0,1,0,0,2,0,0,0] ![5,1,0,0,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid45,valid46⟩
def node48 : Tree := (.bad r34)
theorem valid48 : node48.valid ![0,1,0,0,2,0,4,0] ![5,1,0,0,8,5,4,3]=true := by decide +kernel
def node49 : Tree := .branch 6 4 node47 node48
theorem valid49 : node49.valid ![0,1,0,0,2,0,0,0] ![5,1,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid47,valid48⟩
def node50 : Tree := .branch 4 2 node30 node49
theorem valid50 : node50.valid ![0,1,0,0,1,0,0,0] ![5,1,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid30,valid49⟩
def node51 : Tree := (.bad r32)
theorem valid51 : node51.valid ![0,1,0,0,1,6,0,0] ![5,1,0,0,8,6,4,3]=true := by decide +kernel
def node52 : Tree := .branch 5 6 node50 node51
theorem valid52 : node52.valid ![0,1,0,0,1,0,0,0] ![5,1,0,0,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid50,valid51⟩
def node53 : Tree := (.bad r21)
theorem valid53 : node53.valid ![0,1,0,0,1,0,0,4] ![5,1,0,0,8,6,4,4]=true := by decide +kernel
def node54 : Tree := .branch 7 4 node52 node53
theorem valid54 : node54.valid ![0,1,0,0,1,0,0,0] ![5,1,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid52,valid53⟩
def node55 : Tree := .branch 4 1 node29 node54
theorem valid55 : node55.valid ![0,1,0,0,0,0,0,0] ![5,1,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid29,valid54⟩
def node56 : Tree := (.branch 6 2 .skip (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))))
theorem valid56 : node56.valid ![0,2,0,0,0,0,0,0] ![5,2,0,0,0,0,4,4]=true := by decide +kernel
def node57 : Tree := (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.bad r12)) (.bad r10)))
theorem valid57 : node57.valid ![0,2,0,0,0,1,0,0] ![0,2,0,0,0,6,4,3]=true := by decide +kernel
def node58 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r8))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.bad r14))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 4 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r13))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r17))) (.branch 5 4 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r18)) (.bad r19))) (.bad r15)) (.bad r17)))) (.bad r14)))) (.bad r12)) (.bad r10)))
theorem valid58 : node58.valid ![1,2,0,0,0,1,0,0] ![5,2,0,0,0,6,4,3]=true := by decide +kernel
def node59 : Tree := .branch 0 1 node57 node58
theorem valid59 : node59.valid ![0,2,0,0,0,1,0,0] ![5,2,0,0,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid57,valid58⟩
def node60 : Tree := (.bad r6)
theorem valid60 : node60.valid ![0,2,0,0,0,1,0,4] ![5,2,0,0,0,6,4,4]=true := by decide +kernel
def node61 : Tree := .branch 7 4 node59 node60
theorem valid61 : node61.valid ![0,2,0,0,0,1,0,0] ![5,2,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid59,valid60⟩
def node62 : Tree := .branch 5 1 node56 node61
theorem valid62 : node62.valid ![0,2,0,0,0,0,0,0] ![5,2,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid56,valid61⟩
def node63 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid63 : node63.valid ![0,2,0,0,1,0,0,0] ![0,2,0,0,1,5,4,3]=true := by decide +kernel
def node64 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 0 5 .skip (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4)))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24)))
theorem valid64 : node64.valid ![1,2,0,0,1,0,0,0] ![5,2,0,0,1,5,4,3]=true := by decide +kernel
def node65 : Tree := .branch 0 1 node63 node64
theorem valid65 : node65.valid ![0,2,0,0,1,0,0,0] ![5,2,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid63,valid64⟩
def node66 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.bad r24)) (.bad r37)))
theorem valid66 : node66.valid ![0,2,0,0,2,0,0,0] ![0,2,0,0,2,4,3,3]=true := by decide +kernel
def node67 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22)))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r40)) (.bad r39))) (.bad r38))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38)))) (.bad r24)) (.bad r37))))
theorem valid67 : node67.valid ![1,2,0,0,2,0,0,0] ![5,2,0,0,2,4,3,3]=true := by decide +kernel
def node68 : Tree := .branch 0 1 node66 node67
theorem valid68 : node68.valid ![0,2,0,0,2,0,0,0] ![5,2,0,0,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid66,valid67⟩
def node69 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r51)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r56))) (.branch 5 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r62)) (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57))) (.bad r50)))
theorem valid69 : node69.valid ![0,2,0,0,3,0,0,0] ![0,2,0,0,8,3,3,2]=true := by decide +kernel
def node70 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r46))) (.bad r48))) (.bad r45))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r46))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r47))) (.bad r37)) (.bad r45)))))
theorem valid70 : node70.valid ![1,2,0,0,3,0,0,0] ![5,2,0,0,3,3,3,2]=true := by decide +kernel
def node71 : Tree := (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 6 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r58))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 8 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 7 (.branch 7 1 .skip (.bad r56)) (.bad r63))) (.branch 4 7 (.branch 6 1 .skip (.bad r60)) (.bad r64))) (.bad r61))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid71 : node71.valid ![1,2,0,0,4,0,0,0] ![1,2,0,0,8,3,2,2]=true := by decide +kernel
def node72 : Tree := (.branch 4 5 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r53)) (.bad r54))) (.bad r45)) (.bad r52))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r47))) (.branch 5 2 (.branch 7 1 .skip (.bad r51)) (.bad r54))) (.bad r45)) (.bad r52)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 6 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r58))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 8 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 7 (.branch 7 1 .skip (.bad r56)) (.bad r63))) (.branch 4 7 (.branch 7 1 .skip (.bad r58)) (.bad r64))) (.bad r61))) (.branch 4 8 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r61)) (.bad r64)))) (.branch 5 1 (.branch 4 7 .skip (.bad r62)) (.bad r58))) (.branch 7 1 (.branch 4 7 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r54)) (.bad r60))) (.bad r63)) (.bad r56))) (.bad r4509))) (.bad r59)) (.bad r55)) (.bad r57)))
theorem valid72 : node72.valid ![2,2,0,0,4,0,0,0] ![5,2,0,0,8,3,2,2]=true := by decide +kernel
def node73 : Tree := .branch 0 2 node71 node72
theorem valid73 : node73.valid ![1,2,0,0,4,0,0,0] ![5,2,0,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid71,valid72⟩
def node74 : Tree := (.bad r50)
theorem valid74 : node74.valid ![1,2,0,0,4,0,3,0] ![5,2,0,0,8,3,3,2]=true := by decide +kernel
def node75 : Tree := .branch 6 3 node73 node74
theorem valid75 : node75.valid ![1,2,0,0,4,0,0,0] ![5,2,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid73,valid74⟩
def node76 : Tree := .branch 4 4 node70 node75
theorem valid76 : node76.valid ![1,2,0,0,3,0,0,0] ![5,2,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid70,valid75⟩
def node77 : Tree := .branch 0 1 node69 node76
theorem valid77 : node77.valid ![0,2,0,0,3,0,0,0] ![5,2,0,0,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid69,valid76⟩
def node78 : Tree := (.bad r49)
theorem valid78 : node78.valid ![0,2,0,0,3,4,0,0] ![5,2,0,0,8,4,3,2]=true := by decide +kernel
def node79 : Tree := .branch 5 4 node77 node78
theorem valid79 : node79.valid ![0,2,0,0,3,0,0,0] ![5,2,0,0,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid77,valid78⟩
def node80 : Tree := (.bad r42)
theorem valid80 : node80.valid ![0,2,0,0,3,0,0,3] ![5,2,0,0,8,4,3,3]=true := by decide +kernel
def node81 : Tree := .branch 7 3 node79 node80
theorem valid81 : node81.valid ![0,2,0,0,3,0,0,0] ![5,2,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid79,valid80⟩
def node82 : Tree := .branch 4 3 node68 node81
theorem valid82 : node82.valid ![0,2,0,0,2,0,0,0] ![5,2,0,0,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid68,valid81⟩
def node83 : Tree := (.bad r41)
theorem valid83 : node83.valid ![0,2,0,0,2,5,0,0] ![5,2,0,0,8,5,3,3]=true := by decide +kernel
def node84 : Tree := .branch 5 5 node82 node83
theorem valid84 : node84.valid ![0,2,0,0,2,0,0,0] ![5,2,0,0,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid82,valid83⟩
def node85 : Tree := (.bad r34)
theorem valid85 : node85.valid ![0,2,0,0,2,0,4,0] ![5,2,0,0,8,5,4,3]=true := by decide +kernel
def node86 : Tree := .branch 6 4 node84 node85
theorem valid86 : node86.valid ![0,2,0,0,2,0,0,0] ![5,2,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid84,valid85⟩
def node87 : Tree := .branch 4 2 node65 node86
theorem valid87 : node87.valid ![0,2,0,0,1,0,0,0] ![5,2,0,0,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid65,valid86⟩
def node88 : Tree := (.bad r32)
theorem valid88 : node88.valid ![0,2,0,0,1,6,0,0] ![5,2,0,0,8,6,4,3]=true := by decide +kernel
def node89 : Tree := .branch 5 6 node87 node88
theorem valid89 : node89.valid ![0,2,0,0,1,0,0,0] ![5,2,0,0,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid87,valid88⟩

end
end Profile61

import Profile61Boxes1
import Profile61Rows0
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows21
import Profile61Rows22
import Profile61Rows25
import Profile61Rows26
import Profile61Rows30
import Profile61Rows38
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node180 : Tree := .branch 7 4 node178 node179
theorem valid180 : node180.valid ![1,6,0,0,0,1,0,0] ![5,10,0,0,0,5,3,4]=true := Bool.and_eq_true_iff.mpr ⟨valid178,valid179⟩
def node181 : Tree := (.bad r1649)
theorem valid181 : node181.valid ![1,6,0,0,0,1,4,0] ![5,10,0,0,0,5,4,4]=true := by decide +kernel
def node182 : Tree := .branch 6 4 node180 node181
theorem valid182 : node182.valid ![1,6,0,0,0,1,0,0] ![5,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid180,valid181⟩
def node183 : Tree := .branch 5 1 node163 node182
theorem valid183 : node183.valid ![1,6,0,0,0,0,0,0] ![5,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid163,valid182⟩
def node184 : Tree := .branch 1 6 node162 node183
theorem valid184 : node184.valid ![1,5,0,0,0,0,0,0] ![5,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid162,valid183⟩
def node185 : Tree := .branch 0 1 node155 node184
theorem valid185 : node185.valid ![0,5,0,0,0,0,0,0] ![5,10,0,0,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid155,valid184⟩
def node186 : Tree := (.bad r1448)
theorem valid186 : node186.valid ![0,5,0,0,0,6,0,0] ![5,10,0,0,0,6,4,4]=true := by decide +kernel
def node187 : Tree := .branch 5 6 node185 node186
theorem valid187 : node187.valid ![0,5,0,0,0,0,0,0] ![5,10,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid185,valid186⟩
def node188 : Tree := .branch 1 5 node144 node187
theorem valid188 : node188.valid ![0,4,0,0,0,0,0,0] ![5,10,0,0,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid144,valid187⟩
def node189 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid189 : node189.valid ![0,4,0,0,1,0,0,0] ![0,4,0,0,1,5,4,3]=true := by decide +kernel
def node190 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r31))) (.bad r28)) (.bad r30))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r31))) (.branch 5 4 (.branch 7 1 .skip (.bad r29)) (.bad r4682))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24)))
theorem valid190 : node190.valid ![1,4,0,0,1,0,0,0] ![5,4,0,0,1,5,4,3]=true := by decide +kernel
def node191 : Tree := .branch 0 1 node189 node190
theorem valid191 : node191.valid ![0,4,0,0,1,0,0,0] ![5,4,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid189,valid190⟩
def node192 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 7 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r48))) (.bad r45))) (.branch 5 3 (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r45)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r61))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r1245))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r1244))) (.bad r55)) (.bad r57))) (.bad r50)) (.bad r1243))) (.bad r49)) (.bad r42)))
theorem valid192 : node192.valid ![0,4,0,0,2,0,0,0] ![0,4,0,0,7,4,3,3]=true := by decide +kernel
def node193 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38))) (.bad r24)) (.bad r37))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r33)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r40)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r39))) (.bad r38))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 7 1 (.branch 5 4 .skip (.bad r40)) (.bad r39))) (.bad r38)) (.bad r4683)))) (.bad r24)) (.bad r37))))
theorem valid193 : node193.valid ![1,4,0,0,2,0,0,0] ![5,4,0,0,2,4,3,3]=true := by decide +kernel
def node194 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r46))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r47))) (.bad r37)) (.bad r45))) (.branch 5 3 (.branch 6 3 (.branch 4 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r51)) (.bad r53))) (.bad r52))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r61)) (.bad r64)))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r1245))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r1244))) (.bad r55)) (.bad r57))) (.bad r50)) (.bad r1243)))
theorem valid194 : node194.valid ![1,4,0,0,3,0,0,0] ![1,4,0,0,7,3,3,2]=true := by decide +kernel
def node195 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r47))) (.bad r37)) (.bad r45))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r4686))) (.bad r45))) (.bad r4685)))
theorem valid195 : node195.valid ![2,4,0,0,3,0,0,0] ![5,4,0,0,3,3,3,2]=true := by decide +kernel
def node196 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r51)) (.bad r53))) (.bad r52))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r3888))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r1244))) (.bad r55)) (.bad r57)) (.bad r3887))) (.branch 7 2 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r1245))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r3888))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r1244))) (.bad r57)) (.bad r3887))) (.bad r4687))) (.bad r50)) (.bad r1243))
theorem valid196 : node196.valid ![2,4,0,0,4,0,0,0] ![5,4,0,0,7,3,3,2]=true := by decide +kernel
def node197 : Tree := .branch 4 4 node195 node196
theorem valid197 : node197.valid ![2,4,0,0,3,0,0,0] ![5,4,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid195,valid196⟩
def node198 : Tree := .branch 0 2 node194 node197
theorem valid198 : node198.valid ![1,4,0,0,3,0,0,0] ![5,4,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid194,valid197⟩
def node199 : Tree := (.bad r49)
theorem valid199 : node199.valid ![1,4,0,0,3,4,0,0] ![5,4,0,0,7,4,3,2]=true := by decide +kernel
def node200 : Tree := .branch 5 4 node198 node199
theorem valid200 : node200.valid ![1,4,0,0,3,0,0,0] ![5,4,0,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid198,valid199⟩
def node201 : Tree := (.bad r42)
theorem valid201 : node201.valid ![1,4,0,0,3,0,0,3] ![5,4,0,0,7,4,3,3]=true := by decide +kernel
def node202 : Tree := .branch 7 3 node200 node201
theorem valid202 : node202.valid ![1,4,0,0,3,0,0,0] ![5,4,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid200,valid201⟩
def node203 : Tree := .branch 4 3 node193 node202
theorem valid203 : node203.valid ![1,4,0,0,2,0,0,0] ![5,4,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid193,valid202⟩
def node204 : Tree := .branch 0 1 node192 node203
theorem valid204 : node204.valid ![0,4,0,0,2,0,0,0] ![5,4,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid192,valid203⟩
def node205 : Tree := (.bad r41)
theorem valid205 : node205.valid ![0,4,0,0,2,5,0,0] ![5,4,0,0,7,5,3,3]=true := by decide +kernel
def node206 : Tree := .branch 5 5 node204 node205
theorem valid206 : node206.valid ![0,4,0,0,2,0,0,0] ![5,4,0,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid204,valid205⟩
def node207 : Tree := (.bad r34)
theorem valid207 : node207.valid ![0,4,0,0,2,0,4,0] ![5,4,0,0,7,5,4,3]=true := by decide +kernel
def node208 : Tree := .branch 6 4 node206 node207
theorem valid208 : node208.valid ![0,4,0,0,2,0,0,0] ![5,4,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid206,valid207⟩
def node209 : Tree := .branch 4 2 node191 node208
theorem valid209 : node209.valid ![0,4,0,0,1,0,0,0] ![5,4,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid191,valid208⟩
def node210 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r1449))) (.bad r28)) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid210 : node210.valid ![0,5,0,0,1,0,0,0] ![0,5,0,0,1,5,4,3]=true := by decide +kernel
def node211 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid211 : node211.valid ![0,6,0,0,1,0,0,0] ![0,6,0,0,1,4,4,3]=true := by decide +kernel
def node212 : Tree := (.branch 6 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r1652)))) (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1872))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r1449)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r1873))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 9 .skip (.bad r2277))) (.bad r1872))) (.bad r1653))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2058))) (.branch 5 4 (.branch 5 3 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2278))) (.branch 7 1 (.branch 1 10 .skip (.bad r2453)) (.bad r29))) (.bad r1449))) (.bad r1873)) (.bad r2057)))) (.bad r24))) (.bad r1871))
theorem valid212 : node212.valid ![0,7,0,0,1,0,0,0] ![0,10,0,0,1,4,4,3]=true := by decide +kernel
def node213 : Tree := .branch 1 7 node211 node212
theorem valid213 : node213.valid ![0,6,0,0,1,0,0,0] ![0,10,0,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid211,valid212⟩
def node214 : Tree := (.bad r1654)
theorem valid214 : node214.valid ![0,6,0,0,1,5,0,0] ![0,10,0,0,1,5,4,3]=true := by decide +kernel
def node215 : Tree := .branch 5 5 node213 node214
theorem valid215 : node215.valid ![0,6,0,0,1,0,0,0] ![0,10,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid213,valid214⟩
def node216 : Tree := .branch 1 6 node210 node215
theorem valid216 : node216.valid ![0,5,0,0,1,0,0,0] ![0,10,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid210,valid215⟩
def node217 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.bad r4)) (.bad r23))) (.bad r22))))
theorem valid217 : node217.valid ![1,5,0,0,1,0,0,0] ![5,5,0,0,1,0,4,3]=true := by decide +kernel
def node218 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r1449))) (.bad r28)) (.bad r30))) (.bad r27)))
theorem valid218 : node218.valid ![1,5,0,0,1,1,0,0] ![1,5,0,0,1,5,3,2]=true := by decide +kernel
def node219 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27)))
theorem valid219 : node219.valid ![2,5,0,0,1,1,0,0] ![2,5,0,0,1,4,3,2]=true := by decide +kernel
def node220 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r29))) (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r1449))) (.bad r28)) (.bad r30))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r1449)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r6957)))) (.bad r27)))
theorem valid220 : node220.valid ![3,5,0,0,1,1,0,0] ![5,5,0,0,1,4,3,2]=true := by decide +kernel
def node221 : Tree := .branch 0 3 node219 node220
theorem valid221 : node221.valid ![2,5,0,0,1,1,0,0] ![5,5,0,0,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid219,valid220⟩
def node222 : Tree := (.bad r4007)
theorem valid222 : node222.valid ![2,5,0,0,1,5,0,0] ![5,5,0,0,1,5,3,2]=true := by decide +kernel
def node223 : Tree := .branch 5 5 node221 node222
theorem valid223 : node223.valid ![2,5,0,0,1,1,0,0] ![5,5,0,0,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid221,valid222⟩
def node224 : Tree := .branch 0 2 node218 node223
theorem valid224 : node224.valid ![1,5,0,0,1,1,0,0] ![5,5,0,0,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid218,valid223⟩
def node225 : Tree := (.bad r25)
theorem valid225 : node225.valid ![1,5,0,0,1,1,4,0] ![5,5,0,0,1,5,4,2]=true := by decide +kernel
def node226 : Tree := .branch 6 4 node224 node225
theorem valid226 : node226.valid ![1,5,0,0,1,1,0,0] ![5,5,0,0,1,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid224,valid225⟩
def node227 : Tree := (.bad r24)
theorem valid227 : node227.valid ![1,5,0,0,1,1,0,3] ![5,5,0,0,1,5,4,3]=true := by decide +kernel
def node228 : Tree := .branch 7 3 node226 node227
theorem valid228 : node228.valid ![1,5,0,0,1,1,0,0] ![5,5,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid226,valid227⟩
def node229 : Tree := .branch 5 1 node217 node228
theorem valid229 : node229.valid ![1,5,0,0,1,0,0,0] ![5,5,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid217,valid228⟩
def node230 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid230 : node230.valid ![1,6,0,0,1,0,0,0] ![1,6,0,0,1,4,4,3]=true := by decide +kernel
def node231 : Tree := (.branch 6 4 (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 1 9 (.branch 6 1 .skip (.bad r22)) (.bad r2276))) (.bad r23))) (.bad r1652))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1872))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r1449)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r3182))) (.bad r1873))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1653)) (.bad r1872)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r2454))) (.bad r2058))) (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 (.branch 5 4 .skip (.bad r1449)) (.bad r3392))) (.bad r3182))) (.bad r1873)) (.bad r2057)))) (.bad r24)) (.bad r3181))) (.bad r1871))
theorem valid231 : node231.valid ![1,7,0,0,1,0,0,0] ![1,10,0,0,1,4,4,3]=true := by decide +kernel
def node232 : Tree := .branch 1 7 node230 node231
theorem valid232 : node232.valid ![1,6,0,0,1,0,0,0] ![1,10,0,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid230,valid231⟩
def node233 : Tree := (.branch 7 1 .skip (.branch 6 3 (.branch 0 3 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23)))) (.branch 1 9 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r22))) (.bad r23))) .skip)) (.bad r1652)))
theorem valid233 : node233.valid ![2,6,0,0,1,0,0,0] ![5,9,0,0,1,0,3,3]=true := by decide +kernel
def node234 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r4084))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r1449)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r4085))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1653)) (.bad r1872)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 4 (.branch 5 3 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2057))) (.branch 6 2 (.branch 1 9 .skip (.bad r3392)) (.bad r30))) (.bad r1449))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 8 (.branch 5 4 .skip (.bad r31)) (.bad r2058))) (.bad r3182))) (.bad r1873))) (.bad r3181)))
theorem valid234 : node234.valid ![2,6,0,0,1,1,0,0] ![2,9,0,0,1,4,3,2]=true := by decide +kernel
def node235 : Tree := (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 7 .skip (.bad r3181))) (.bad r4084))) (.bad r1653))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 8 .skip (.bad r2057)) (.bad r30))) (.bad r1449))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r30)) (.bad r7055))) (.bad r1449))) .skip)) (.branch 5 4 (.branch 6 2 (.branch 5 3 (.branch 6 1 .skip (.branch 1 7 .skip (.bad r3182))) (.branch 6 1 (.branch 0 5 (.branch 1 8 .skip (.bad r2058)) (.bad r7056)) (.bad r29))) (.bad r26)) (.bad r31))) (.bad r27)) (.bad r4085))) .skip)
theorem valid235 : node235.valid ![3,6,0,0,1,1,0,0] ![5,9,0,0,1,4,3,2]=true := by decide +kernel
def node236 : Tree := .branch 0 3 node234 node235
theorem valid236 : node236.valid ![2,6,0,0,1,1,0,0] ![5,9,0,0,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid234,valid235⟩
def node237 : Tree := (.bad r24)
theorem valid237 : node237.valid ![2,6,0,0,1,1,0,3] ![5,9,0,0,1,4,3,3]=true := by decide +kernel
def node238 : Tree := .branch 7 3 node236 node237
theorem valid238 : node238.valid ![2,6,0,0,1,1,0,0] ![5,9,0,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid236,valid237⟩
def node239 : Tree := .branch 5 1 node233 node238
theorem valid239 : node239.valid ![2,6,0,0,1,0,0,0] ![5,9,0,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid233,valid238⟩
def node240 : Tree := (.bad r4083)
theorem valid240 : node240.valid ![2,6,0,0,1,0,4,0] ![5,9,0,0,1,4,4,3]=true := by decide +kernel
def node241 : Tree := .branch 6 4 node239 node240
theorem valid241 : node241.valid ![2,6,0,0,1,0,0,0] ![5,9,0,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid239,valid240⟩
def node242 : Tree := .skip
theorem valid242 : node242.valid ![2,10,0,0,1,0,0,0] ![5,10,0,0,1,4,4,3]=true := by decide +kernel
def node243 : Tree := .branch 1 10 node241 node242
theorem valid243 : node243.valid ![2,6,0,0,1,0,0,0] ![5,10,0,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid241,valid242⟩
def node244 : Tree := .branch 0 2 node232 node243
theorem valid244 : node244.valid ![1,6,0,0,1,0,0,0] ![5,10,0,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid232,valid243⟩
def node245 : Tree := (.bad r1654)
theorem valid245 : node245.valid ![1,6,0,0,1,5,0,0] ![5,10,0,0,1,5,4,3]=true := by decide +kernel
def node246 : Tree := .branch 5 5 node244 node245
theorem valid246 : node246.valid ![1,6,0,0,1,0,0,0] ![5,10,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid244,valid245⟩
def node247 : Tree := .branch 1 6 node229 node246
theorem valid247 : node247.valid ![1,5,0,0,1,0,0,0] ![5,10,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid229,valid246⟩
def node248 : Tree := .branch 0 1 node216 node247
theorem valid248 : node248.valid ![0,5,0,0,1,0,0,0] ![5,10,0,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid216,valid247⟩
def node249 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r1451))) (.bad r38)) (.bad r1450))) (.bad r24)) (.bad r37))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r1453))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1456))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r1244))) (.bad r57)) (.bad r1455))) (.bad r1243)) (.bad r1454))) (.bad r49)) (.bad r42)) (.bad r1452)))
theorem valid249 : node249.valid ![0,5,0,0,2,0,0,0] ![0,5,0,0,7,4,3,3]=true := by decide +kernel
def node250 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1451)) (.bad r1656))) (.bad r38)) (.bad r1450))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r1658))) (.bad r45)) (.bad r1657))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r57)) (.bad r1244)) (.bad r1456))) (.bad r1455))) (.branch 6 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r53)) (.bad r58))) (.bad r1245)) (.bad r1659))) (.bad r1243)) (.bad r1454))) (.bad r49)) (.bad r1452)))
theorem valid250 : node250.valid ![0,6,0,0,2,0,0,0] ![0,6,0,0,6,4,3,2]=true := by decide +kernel
def node251 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 1 8 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2279))) (.bad r2059)))) (.bad r1874))) (.branch 6 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1451))) (.branch 5 3 (.branch 7 1 .skip (.bad r39)) (.bad r1656))) (.bad r38)) (.bad r1450))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r2060))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r39))) (.branch 6 1 (.branch 7 1 .skip (.bad r1451)) (.bad r1656))) (.bad r38)) (.bad r1450))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1450)) (.bad r1656)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1451)) (.bad r2060))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2456))) (.branch 5 2 (.branch 7 1 .skip (.bad r2060)) (.bad r2457))) (.bad r2455))) (.bad r2280))) (.bad r2061))) (.bad r37)))
theorem valid251 : node251.valid ![0,7,0,0,2,0,0,0] ![0,10,0,0,2,4,3,2]=true := by decide +kernel
def node252 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r1453)) (.bad r1658))) (.bad r1657))) (.branch 7 2 (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1876))) (.branch 5 2 (.branch 6 2 (.branch 4 6 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1244))) (.branch 5 1 (.branch 6 1 .skip (.bad r1456)) (.bad r1878))) (.bad r57)) (.bad r1455))) (.branch 4 5 (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r1659)) (.bad r1877))) (.bad r1454)))
theorem valid252 : node252.valid ![0,7,0,0,3,0,0,0] ![0,7,0,0,6,2,2,2]=true := by decide +kernel
def node253 : Tree := (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1657)) (.bad r2063)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 (.branch 1 10 .skip (.bad r2458)) (.bad r44)) (.bad r1453))) (.bad r1658))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1455)) (.bad r1878)))) (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 6 .skip (.bad r2461))) (.bad r2283))) (.bad r2281))) (.branch 4 5 (.branch 5 1 .skip (.bad r2065)) (.bad r1877))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 9 (.branch 4 6 .skip (.bad r1456)) (.bad r2282))) (.bad r1659)) (.bad r1876))) (.bad r2064))) (.bad r2062))
theorem valid253 : node253.valid ![0,8,0,0,3,0,0,0] ![0,10,0,0,6,2,2,2]=true := by decide +kernel
def node254 : Tree := .branch 1 8 node252 node253
theorem valid254 : node254.valid ![0,7,0,0,3,0,0,0] ![0,10,0,0,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid252,valid253⟩
def node255 : Tree := (.bad r1875)
theorem valid255 : node255.valid ![0,7,0,0,3,3,0,0] ![0,10,0,0,6,3,2,2]=true := by decide +kernel
def node256 : Tree := .branch 5 3 node254 node255
theorem valid256 : node256.valid ![0,7,0,0,3,0,0,0] ![0,10,0,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid254,valid255⟩
def node257 : Tree := (.bad r49)
theorem valid257 : node257.valid ![0,7,0,0,3,4,0,0] ![0,10,0,0,6,4,2,2]=true := by decide +kernel
def node258 : Tree := .branch 5 4 node256 node257
theorem valid258 : node258.valid ![0,7,0,0,3,0,0,0] ![0,10,0,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid256,valid257⟩
def node259 : Tree := (.bad r1452)
theorem valid259 : node259.valid ![0,7,0,0,3,0,3,0] ![0,10,0,0,6,4,3,2]=true := by decide +kernel
def node260 : Tree := .branch 6 3 node258 node259
theorem valid260 : node260.valid ![0,7,0,0,3,0,0,0] ![0,10,0,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid258,valid259⟩
def node261 : Tree := .branch 4 3 node251 node260
theorem valid261 : node261.valid ![0,7,0,0,2,0,0,0] ![0,10,0,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid251,valid260⟩
def node262 : Tree := .branch 1 7 node250 node261
theorem valid262 : node262.valid ![0,6,0,0,2,0,0,0] ![0,10,0,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid250,valid261⟩
def node263 : Tree := (.bad r1660)
theorem valid263 : node263.valid ![0,6,0,0,7,0,0,0] ![0,10,0,0,7,4,3,2]=true := by decide +kernel
def node264 : Tree := .branch 4 7 node262 node263
theorem valid264 : node264.valid ![0,6,0,0,2,0,0,0] ![0,10,0,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid262,valid263⟩
def node265 : Tree := (.bad r1655)
theorem valid265 : node265.valid ![0,6,0,0,2,0,0,3] ![0,10,0,0,7,4,3,3]=true := by decide +kernel
def node266 : Tree := .branch 7 3 node264 node265
theorem valid266 : node266.valid ![0,6,0,0,2,0,0,0] ![0,10,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid264,valid265⟩
def node267 : Tree := .branch 1 6 node249 node266
theorem valid267 : node267.valid ![0,5,0,0,2,0,0,0] ![0,10,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid249,valid266⟩
def node268 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r33)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r1451))) (.bad r38)) (.bad r1450))) (.bad r24)) (.bad r37))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r33)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1451)) (.bad r4008))) (.bad r38)) (.bad r1450))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1451))) (.branch 5 3 (.branch 7 1 .skip (.bad r39)) (.bad r4008))) (.bad r38)) (.bad r1450)))) (.bad r24)) (.bad r37))))
theorem valid268 : node268.valid ![1,5,0,0,2,0,0,0] ![5,5,0,0,2,4,3,3]=true := by decide +kernel
def node269 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r1453))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1456))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r2912))) (.bad r57)) (.bad r1455))) (.bad r1243)) (.bad r1454)))
theorem valid269 : node269.valid ![1,5,0,0,3,0,0,0] ![1,5,0,0,7,3,2,2]=true := by decide +kernel

end
end Profile61

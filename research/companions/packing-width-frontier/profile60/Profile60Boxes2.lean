import Profile60Boxes1
import Profile60Rows0
import Profile60Rows13
import Profile60Rows16
import Profile60Rows2
import Profile60Rows3
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node180 : Tree := (.bad r27)
theorem valid180 : node180.valid ![0,5,0,1,1,0,4] ![5,10,0,1,6,5,4]=true := by decide +kernel
def node181 : Tree := .branch 6 4 node179 node180
theorem valid181 : node181.valid ![0,5,0,1,1,0,0] ![5,10,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid179,valid180⟩
def node182 : Tree := .branch 4 1 node148 node181
theorem valid182 : node182.valid ![0,5,0,1,0,0,0] ![5,10,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid148,valid181⟩
def node183 : Tree := .branch 1 5 node139 node182
theorem valid183 : node183.valid ![0,4,0,1,0,0,0] ![5,10,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid139,valid182⟩
def node184 : Tree := .branch 1 4 node128 node183
theorem valid184 : node184.valid ![0,3,0,1,0,0,0] ![5,10,0,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid128,valid183⟩
def node185 : Tree := (.bad r567)
theorem valid185 : node185.valid ![0,3,0,1,7,0,0] ![5,10,0,1,7,5,4]=true := by decide +kernel
def node186 : Tree := .branch 4 7 node184 node185
theorem valid186 : node186.valid ![0,3,0,1,0,0,0] ![5,10,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid184,valid185⟩
def node187 : Tree := .branch 1 3 node117 node186
theorem valid187 : node187.valid ![0,2,0,1,0,0,0] ![5,10,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid117,valid186⟩
def node188 : Tree := .branch 1 2 node104 node187
theorem valid188 : node188.valid ![0,1,0,1,0,0,0] ![5,10,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid104,valid187⟩
def node189 : Tree := .branch 1 1 node97 node188
theorem valid189 : node189.valid ![0,0,0,1,0,0,0] ![5,10,0,1,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid97,valid188⟩
def node190 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r26))))
theorem valid190 : node190.valid ![0,0,0,2,0,0,0] ![5,0,0,2,0,4,3]=true := by decide +kernel
def node191 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.bad r47))) (.bad r45))) (.bad r31)) (.bad r43)))
theorem valid191 : node191.valid ![0,0,0,2,1,0,0] ![0,0,0,2,6,4,3]=true := by decide +kernel
def node192 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8)))) (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.bad r45))) (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37)))) (.bad r48))) (.bad r34)) (.bad r47)))) (.bad r45)))) (.bad r31)) (.bad r43)))
theorem valid192 : node192.valid ![1,0,0,2,1,0,0] ![5,0,0,2,6,4,3]=true := by decide +kernel
def node193 : Tree := .branch 0 1 node191 node192
theorem valid193 : node193.valid ![0,0,0,2,1,0,0] ![5,0,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid191,valid192⟩
def node194 : Tree := .branch 4 1 node190 node193
theorem valid194 : node194.valid ![0,0,0,2,0,0,0] ![5,0,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid190,valid193⟩
def node195 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 .skip (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.bad r56))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid195 : node195.valid ![0,0,0,3,0,0,0] ![0,0,0,3,5,4,3]=true := by decide +kernel
def node196 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.bad r56))) (.bad r55))) (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.bad r56))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r57))) (.bad r56)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid196 : node196.valid ![1,0,0,3,0,0,0] ![5,0,0,3,5,4,3]=true := by decide +kernel
def node197 : Tree := .branch 0 1 node195 node196
theorem valid197 : node197.valid ![0,0,0,3,0,0,0] ![5,0,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid195,valid196⟩
def node198 : Tree := (.branch 0 1 (.branch 4 1 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r50))) (.branch 6 3 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 4 3 (.branch 5 3 .skip (.bad r55)) (.bad r65))) (.bad r67))) (.bad r64))) (.bad r52))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 6 2 (.branch 5 3 (.branch 4 3 .skip (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r66))) (.bad r65))) (.bad r55)) (.bad r64))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r66)) (.bad r67))) (.bad r65))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.branch 4 4 (.branch 6 1 .skip (.bad r57)) (.bad r67))) (.bad r65)))) (.bad r55)) (.bad r64)))) (.bad r52))))
theorem valid198 : node198.valid ![0,0,0,4,0,0,0] ![5,0,0,4,5,3,3]=true := by decide +kernel
def node199 : Tree := (.branch 0 1 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 .skip (.bad r71)) (.bad r73))) (.bad r72))) (.bad r70))) (.branch 0 2 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 .skip (.bad r71)) (.bad r73))) (.bad r72))) (.bad r70))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 .skip (.bad r71)) (.bad r73))) (.bad r72))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r73))) (.bad r64)) (.bad r72)))) (.bad r70)))))
theorem valid199 : node199.valid ![0,0,0,5,0,0,0] ![5,0,0,5,4,3,2]=true := by decide +kernel
def node200 : Tree := (.branch 0 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r79)))) (.bad r77))) (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 3 .skip (.bad r79)) (.bad r78))) (.bad r77))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 3 .skip (.bad r79)) (.bad r78))) (.bad r77))) (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r79)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r78))) (.bad r77))))))
theorem valid200 : node200.valid ![0,0,0,6,0,0,0] ![5,0,0,6,3,2,2]=true := by decide +kernel
def node201 : Tree := (.branch 3 8 (.branch 4 1 .skip (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r83)) (.bad r84))) (.bad r82))) (.branch 5 2 (.branch 4 3 (.branch 3 9 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r87))) (.branch 4 2 (.branch 3 10 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r85))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r91)) (.bad r92)) (.bad r93))) (.bad r90))) (.bad r88)) (.bad r86)))
theorem valid201 : node201.valid ![0,0,0,7,0,0,0] ![0,0,0,12,3,2,1]=true := by decide +kernel
def node202 : Tree := (.branch 0 2 (.branch 4 1 .skip (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r83)) (.bad r84))) (.bad r82))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r83)) (.bad r84))) (.bad r82))) (.branch 4 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r82)) (.bad r84)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r83))) (.bad r2486))))
theorem valid202 : node202.valid ![1,0,0,7,0,0,0] ![5,0,0,7,3,2,1]=true := by decide +kernel
def node203 : Tree := (.branch 5 2 (.branch 4 3 (.branch 0 2 (.branch 3 9 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r84))) (.bad r87))) (.branch 4 2 (.branch 3 10 (.branch 6 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad r85)) (.bad r87))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r91)) (.bad r92)) (.bad r93))) (.bad r90))) (.branch 3 12 (.branch 3 11 (.branch 0 3 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 3 10 .skip (.bad r93)) (.bad r87))) (.branch 6 1 (.branch 3 10 (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r84)) (.bad r89))) (.bad r92)) (.bad r85))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 4 1 .skip (.branch 3 10 (.branch 4 2 .skip (.bad r90)) (.bad r93)))) (.branch 3 9 (.branch 4 1 .skip (.bad r87)) (.bad r2488))) (.branch 4 1 (.branch 6 1 (.branch 3 10 .skip (.bad r92)) (.bad r85)) (.bad r2487)))) (.bad r2003)) (.bad r2003))) (.bad r88)) (.bad r86))
theorem valid203 : node203.valid ![1,0,0,8,0,0,0] ![5,0,0,12,3,2,1]=true := by decide +kernel
def node204 : Tree := .branch 3 8 node202 node203
theorem valid204 : node204.valid ![1,0,0,7,0,0,0] ![5,0,0,12,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid202,valid203⟩
def node205 : Tree := .branch 0 1 node201 node204
theorem valid205 : node205.valid ![0,0,0,7,0,0,0] ![5,0,0,12,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid201,valid204⟩
def node206 : Tree := (.bad r81)
theorem valid206 : node206.valid ![0,0,0,7,0,0,2] ![5,0,0,12,3,2,2]=true := by decide +kernel
def node207 : Tree := .branch 6 2 node205 node206
theorem valid207 : node207.valid ![0,0,0,7,0,0,0] ![5,0,0,12,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid205,valid206⟩
def node208 : Tree := .branch 3 7 node200 node207
theorem valid208 : node208.valid ![0,0,0,6,0,0,0] ![5,0,0,12,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid200,valid207⟩
def node209 : Tree := (.bad r80)
theorem valid209 : node209.valid ![0,0,0,6,4,0,0] ![5,0,0,12,4,2,2]=true := by decide +kernel
def node210 : Tree := .branch 4 4 node208 node209
theorem valid210 : node210.valid ![0,0,0,6,0,0,0] ![5,0,0,12,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid208,valid209⟩
def node211 : Tree := (.bad r76)
theorem valid211 : node211.valid ![0,0,0,6,0,3,0] ![5,0,0,12,4,3,2]=true := by decide +kernel
def node212 : Tree := .branch 5 3 node210 node211
theorem valid212 : node212.valid ![0,0,0,6,0,0,0] ![5,0,0,12,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid210,valid211⟩
def node213 : Tree := .branch 3 6 node199 node212
theorem valid213 : node213.valid ![0,0,0,5,0,0,0] ![5,0,0,12,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid199,valid212⟩
def node214 : Tree := (.bad r74)
theorem valid214 : node214.valid ![0,0,0,5,5,0,0] ![5,0,0,12,5,3,2]=true := by decide +kernel
def node215 : Tree := .branch 4 5 node213 node214
theorem valid215 : node215.valid ![0,0,0,5,0,0,0] ![5,0,0,12,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid213,valid214⟩
def node216 : Tree := (.bad r68)
theorem valid216 : node216.valid ![0,0,0,5,0,0,3] ![5,0,0,12,5,3,3]=true := by decide +kernel
def node217 : Tree := .branch 6 3 node215 node216
theorem valid217 : node217.valid ![0,0,0,5,0,0,0] ![5,0,0,12,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid215,valid216⟩
def node218 : Tree := .branch 3 5 node198 node217
theorem valid218 : node218.valid ![0,0,0,4,0,0,0] ![5,0,0,12,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid198,valid217⟩
def node219 : Tree := (.bad r61)
theorem valid219 : node219.valid ![0,0,0,4,0,4,0] ![5,0,0,12,5,4,3]=true := by decide +kernel
def node220 : Tree := .branch 5 4 node218 node219
theorem valid220 : node220.valid ![0,0,0,4,0,0,0] ![5,0,0,12,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid218,valid219⟩
def node221 : Tree := .branch 3 4 node197 node220
theorem valid221 : node221.valid ![0,0,0,3,0,0,0] ![5,0,0,12,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid197,valid220⟩
def node222 : Tree := (.bad r59)
theorem valid222 : node222.valid ![0,0,0,3,6,0,0] ![5,0,0,12,6,4,3]=true := by decide +kernel
def node223 : Tree := .branch 4 6 node221 node222
theorem valid223 : node223.valid ![0,0,0,3,0,0,0] ![5,0,0,12,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid221,valid222⟩
def node224 : Tree := .branch 3 3 node194 node223
theorem valid224 : node224.valid ![0,0,0,2,0,0,0] ![5,0,0,12,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid194,valid223⟩
def node225 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r26))))
theorem valid225 : node225.valid ![0,1,0,2,0,0,0] ![5,1,0,2,0,4,3]=true := by decide +kernel
def node226 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.bad r45))) (.bad r31)) (.bad r43)))
theorem valid226 : node226.valid ![0,1,0,2,1,0,0] ![0,1,0,2,6,4,3]=true := by decide +kernel
def node227 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.bad r45))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r48))) (.bad r34)) (.bad r47)))) (.bad r45)))) (.bad r31)) (.bad r43)))
theorem valid227 : node227.valid ![1,1,0,2,1,0,0] ![5,1,0,2,6,4,3]=true := by decide +kernel
def node228 : Tree := .branch 0 1 node226 node227
theorem valid228 : node228.valid ![0,1,0,2,1,0,0] ![5,1,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid226,valid227⟩
def node229 : Tree := .branch 4 1 node225 node228
theorem valid229 : node229.valid ![0,1,0,2,0,0,0] ![5,1,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid225,valid228⟩
def node230 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.bad r56))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid230 : node230.valid ![0,1,0,3,0,0,0] ![0,1,0,3,5,4,3]=true := by decide +kernel
def node231 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r58)) (.bad r57))) (.bad r56))) (.bad r55))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r58)) (.bad r57))) (.bad r56))) (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r57))) (.bad r56)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid231 : node231.valid ![1,1,0,3,0,0,0] ![5,1,0,3,5,4,3]=true := by decide +kernel
def node232 : Tree := .branch 0 1 node230 node231
theorem valid232 : node232.valid ![0,1,0,3,0,0,0] ![5,1,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid230,valid231⟩
def node233 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 6 2 (.branch 5 3 (.branch 4 3 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r66)) (.bad r67))) (.bad r65))) (.bad r55)) (.bad r64))) (.bad r52)))
theorem valid233 : node233.valid ![0,1,0,4,0,0,0] ![0,1,0,4,5,3,3]=true := by decide +kernel
def node234 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 6 3 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 3 (.branch 4 3 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r66)) (.bad r67))) (.bad r65))) (.bad r55)) (.bad r64))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r66)) (.bad r67))) (.bad r65))) (.branch 4 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r66))) (.bad r2527))) (.bad r55)) (.bad r64)))) (.bad r52)))
theorem valid234 : node234.valid ![1,1,0,4,0,0,0] ![5,1,0,4,5,3,3]=true := by decide +kernel
def node235 : Tree := .branch 0 1 node233 node234
theorem valid235 : node235.valid ![0,1,0,4,0,0,0] ![5,1,0,4,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid233,valid234⟩
def node236 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 .skip (.bad r71)) (.bad r73))) (.bad r72))) (.bad r70))) (.branch 5 3 (.branch 4 4 (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 3 .skip (.bad r79)) (.bad r78))) (.bad r77))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.bad r84))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.branch 4 1 .skip (.bad r93))) (.branch 3 9 (.branch 4 1 .skip (.bad r87)) (.bad r363))) (.branch 4 1 (.branch 6 1 .skip (.bad r85)) (.bad r362))) (.bad r86))) (.bad r361)) (.bad r81))) (.bad r80)) (.bad r76)))
theorem valid236 : node236.valid ![0,1,0,5,0,0,0] ![0,1,0,10,4,3,2]=true := by decide +kernel
def node237 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r73))) (.bad r64)) (.bad r72))) (.bad r70))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r73))) (.bad r64)) (.bad r72))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r73))) (.branch 4 3 (.branch 6 1 .skip (.bad r71)) (.bad r2528))) (.bad r64)) (.bad r72)))) (.bad r70))))
theorem valid237 : node237.valid ![1,1,0,5,0,0,0] ![5,1,0,5,4,3,2]=true := by decide +kernel
def node238 : Tree := (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r72))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r78))) (.bad r77))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 5 1 .skip (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r84))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 9 .skip (.bad r90))) (.branch 3 9 (.branch 4 1 .skip (.bad r87)) (.bad r363))) (.branch 4 1 (.branch 6 1 (.branch 3 10 .skip (.bad r92)) (.bad r85)) (.bad r362))) (.bad r86))) (.bad r361)) (.bad r81)))
theorem valid238 : node238.valid ![1,1,0,6,0,0,0] ![1,1,0,10,3,2,2]=true := by decide +kernel
def node239 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r79)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r78))) (.bad r77))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r73))) (.branch 6 1 (.branch 4 3 .skip (.bad r79)) (.bad r78))) (.bad r77)) (.bad r2529))))
theorem valid239 : node239.valid ![2,1,0,6,0,0,0] ![5,1,0,6,3,2,2]=true := by decide +kernel
def node240 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 8 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r82))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r83))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r2055))) (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.bad r93)) (.bad r87)) (.bad r362))) (.bad r86)) (.bad r2054))) (.branch 3 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r82)) (.bad r84)))) (.branch 5 1 (.branch 4 2 .skip (.bad r83)) (.bad r2531))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r363))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r2055))) (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.bad r93)) (.bad r87)) (.bad r362))) (.bad r86)) (.bad r2054)))) (.bad r361)) (.bad r81))
theorem valid240 : node240.valid ![2,1,0,7,0,0,0] ![5,1,0,10,3,2,2]=true := by decide +kernel
def node241 : Tree := .branch 3 7 node239 node240
theorem valid241 : node241.valid ![2,1,0,6,0,0,0] ![5,1,0,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid239,valid240⟩
def node242 : Tree := .branch 0 2 node238 node241
theorem valid242 : node242.valid ![1,1,0,6,0,0,0] ![5,1,0,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid238,valid241⟩
def node243 : Tree := (.bad r80)
theorem valid243 : node243.valid ![1,1,0,6,4,0,0] ![5,1,0,10,4,2,2]=true := by decide +kernel
def node244 : Tree := .branch 4 4 node242 node243
theorem valid244 : node244.valid ![1,1,0,6,0,0,0] ![5,1,0,10,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid242,valid243⟩
def node245 : Tree := (.bad r76)
theorem valid245 : node245.valid ![1,1,0,6,0,3,0] ![5,1,0,10,4,3,2]=true := by decide +kernel
def node246 : Tree := .branch 5 3 node244 node245
theorem valid246 : node246.valid ![1,1,0,6,0,0,0] ![5,1,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid244,valid245⟩
def node247 : Tree := .branch 3 6 node237 node246
theorem valid247 : node247.valid ![1,1,0,5,0,0,0] ![5,1,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid237,valid246⟩
def node248 : Tree := .branch 0 1 node236 node247
theorem valid248 : node248.valid ![0,1,0,5,0,0,0] ![5,1,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid236,valid247⟩
def node249 : Tree := (.bad r74)
theorem valid249 : node249.valid ![0,1,0,5,5,0,0] ![5,1,0,10,5,3,2]=true := by decide +kernel
def node250 : Tree := .branch 4 5 node248 node249
theorem valid250 : node250.valid ![0,1,0,5,0,0,0] ![5,1,0,10,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid248,valid249⟩
def node251 : Tree := (.bad r68)
theorem valid251 : node251.valid ![0,1,0,5,0,0,3] ![5,1,0,10,5,3,3]=true := by decide +kernel
def node252 : Tree := .branch 6 3 node250 node251
theorem valid252 : node252.valid ![0,1,0,5,0,0,0] ![5,1,0,10,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid250,valid251⟩
def node253 : Tree := .branch 3 5 node235 node252
theorem valid253 : node253.valid ![0,1,0,4,0,0,0] ![5,1,0,10,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid235,valid252⟩
def node254 : Tree := (.bad r61)
theorem valid254 : node254.valid ![0,1,0,4,0,4,0] ![5,1,0,10,5,4,3]=true := by decide +kernel
def node255 : Tree := .branch 5 4 node253 node254
theorem valid255 : node255.valid ![0,1,0,4,0,0,0] ![5,1,0,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid253,valid254⟩
def node256 : Tree := .branch 3 4 node232 node255
theorem valid256 : node256.valid ![0,1,0,3,0,0,0] ![5,1,0,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid232,valid255⟩
def node257 : Tree := (.bad r59)
theorem valid257 : node257.valid ![0,1,0,3,6,0,0] ![5,1,0,10,6,4,3]=true := by decide +kernel
def node258 : Tree := .branch 4 6 node256 node257
theorem valid258 : node258.valid ![0,1,0,3,0,0,0] ![5,1,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid256,valid257⟩
def node259 : Tree := .branch 3 3 node229 node258
theorem valid259 : node259.valid ![0,1,0,2,0,0,0] ![5,1,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid229,valid258⟩
def node260 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))))
theorem valid260 : node260.valid ![0,2,0,2,0,0,0] ![5,2,0,2,0,4,3]=true := by decide +kernel
def node261 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r46)) (.bad r48))) (.bad r47))) (.bad r45))) (.bad r31)) (.bad r43)))
theorem valid261 : node261.valid ![0,2,0,2,1,0,0] ![0,2,0,2,6,4,3]=true := by decide +kernel
def node262 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r28)) (.bad r42)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r48))) (.bad r34)) (.bad r47))) (.bad r45))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r48))) (.bad r34)) (.bad r47))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r48))) (.branch 4 5 (.branch 6 1 .skip (.bad r46)) (.bad r2572))) (.bad r34)) (.bad r47)))) (.bad r45)))) (.bad r31)) (.bad r43)))
theorem valid262 : node262.valid ![1,2,0,2,1,0,0] ![5,2,0,2,6,4,3]=true := by decide +kernel
def node263 : Tree := .branch 0 1 node261 node262
theorem valid263 : node263.valid ![0,2,0,2,1,0,0] ![5,2,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid261,valid262⟩
def node264 : Tree := .branch 4 1 node260 node263
theorem valid264 : node264.valid ![0,2,0,2,0,0,0] ![5,2,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid260,valid263⟩
def node265 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r58)) (.bad r57))) (.bad r56))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid265 : node265.valid ![0,2,0,3,0,0,0] ![0,2,0,3,5,4,3]=true := by decide +kernel
def node266 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r57))) (.bad r56))) (.bad r55))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r58)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r57))) (.bad r56))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.branch 6 1 (.branch 4 5 .skip (.bad r58)) (.bad r57))) (.bad r56)) (.bad r2573)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid266 : node266.valid ![1,2,0,3,0,0,0] ![5,2,0,3,5,4,3]=true := by decide +kernel
def node267 : Tree := .branch 0 1 node265 node266
theorem valid267 : node267.valid ![0,2,0,3,0,0,0] ![5,2,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid265,valid266⟩
def node268 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r54)) (.bad r65))) (.bad r67))) (.bad r64))) (.bad r52)))
theorem valid268 : node268.valid ![0,2,0,4,0,0,0] ![0,2,0,4,4,3,3]=true := by decide +kernel
def node269 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r55)) (.bad r67))) (.bad r64))) (.bad r52))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r60)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r65))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r66))) (.bad r55)) (.bad r64))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r2576))) (.bad r64))) (.bad r2575))) (.bad r52))))
theorem valid269 : node269.valid ![1,2,0,4,0,0,0] ![5,2,0,4,4,3,3]=true := by decide +kernel

end
end Profile60

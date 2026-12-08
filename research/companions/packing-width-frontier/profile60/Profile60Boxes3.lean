import Profile60Boxes2
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
import Profile60Rows20
import Profile60Rows21
import Profile60Rows3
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
def node270 : Tree := .branch 0 1 node268 node269
theorem valid270 : node270.valid ![0,2,0,4,0,0,0] ![5,2,0,4,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid268,valid269⟩
def node271 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r73)) (.bad r463))) (.bad r64)) (.bad r72))) (.bad r70))) (.branch 5 3 (.branch 4 4 (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r79))) (.bad r465))) (.bad r77)) (.bad r464))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r82))) (.branch 5 1 (.branch 4 2 .skip (.bad r83)) (.bad r466))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r468))) (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.bad r93)) (.bad r87)) (.bad r362))) (.bad r86)) (.bad r467))) (.bad r361)) (.bad r81))) (.bad r80)) (.bad r76)))
theorem valid271 : node271.valid ![0,2,0,5,0,0,0] ![0,2,0,10,4,3,2]=true := by decide +kernel
def node272 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r73)) (.bad r463))) (.bad r64)) (.bad r72))) (.bad r70))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r64)) (.bad r71)) (.bad r73))) (.bad r72))) (.bad r70))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r69)))) (.bad r2577))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r463)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r73))) (.bad r70)) (.bad r2578)))) (.bad r2099)))
theorem valid272 : node272.valid ![1,2,0,5,0,0,0] ![5,2,0,5,4,3,2]=true := by decide +kernel
def node273 : Tree := (.branch 3 7 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r79))) (.bad r465))) (.bad r77)) (.bad r464))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r82)) (.bad r84)))) (.branch 5 1 (.branch 4 2 .skip (.bad r83)) (.bad r466))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r468))) (.branch 3 9 (.branch 6 1 .skip (.bad r87)) (.bad r1515))) (.bad r86)) (.bad r467))) (.bad r361)) (.bad r81)))
theorem valid273 : node273.valid ![1,2,0,6,0,0,0] ![1,2,0,10,3,2,2]=true := by decide +kernel
def node274 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r465)) (.bad r2100))) (.bad r77)) (.bad r464))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r465))) (.branch 4 2 (.branch 6 1 .skip (.bad r78)) (.bad r2100))) (.bad r77)) (.bad r464))))
theorem valid274 : node274.valid ![2,2,0,6,0,0,0] ![5,2,0,6,3,2,2]=true := by decide +kernel
def node275 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 8 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r84))) (.bad r2102))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r363))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r468))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r87)) (.bad r362)) (.bad r1515))) (.bad r467))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2102))) (.branch 6 1 (.branch 4 2 .skip (.bad r84)) (.bad r466))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 10 .skip (.bad r3003))) (.bad r363))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r468))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r87)) (.bad r362)) (.bad r1515))) (.bad r467)))) (.bad r361)) (.bad r81)) (.bad r2101))
theorem valid275 : node275.valid ![2,2,0,7,0,0,0] ![5,2,0,10,3,2,2]=true := by decide +kernel
def node276 : Tree := .branch 3 7 node274 node275
theorem valid276 : node276.valid ![2,2,0,6,0,0,0] ![5,2,0,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid274,valid275⟩
def node277 : Tree := .branch 0 2 node273 node276
theorem valid277 : node277.valid ![1,2,0,6,0,0,0] ![5,2,0,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid273,valid276⟩
def node278 : Tree := (.bad r80)
theorem valid278 : node278.valid ![1,2,0,6,4,0,0] ![5,2,0,10,4,2,2]=true := by decide +kernel
def node279 : Tree := .branch 4 4 node277 node278
theorem valid279 : node279.valid ![1,2,0,6,0,0,0] ![5,2,0,10,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid277,valid278⟩
def node280 : Tree := (.bad r76)
theorem valid280 : node280.valid ![1,2,0,6,0,3,0] ![5,2,0,10,4,3,2]=true := by decide +kernel
def node281 : Tree := .branch 5 3 node279 node280
theorem valid281 : node281.valid ![1,2,0,6,0,0,0] ![5,2,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid279,valid280⟩
def node282 : Tree := .branch 3 6 node272 node281
theorem valid282 : node282.valid ![1,2,0,5,0,0,0] ![5,2,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid272,valid281⟩
def node283 : Tree := .branch 0 1 node271 node282
theorem valid283 : node283.valid ![0,2,0,5,0,0,0] ![5,2,0,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid271,valid282⟩
def node284 : Tree := (.bad r68)
theorem valid284 : node284.valid ![0,2,0,5,0,0,3] ![5,2,0,10,4,3,3]=true := by decide +kernel
def node285 : Tree := .branch 6 3 node283 node284
theorem valid285 : node285.valid ![0,2,0,5,0,0,0] ![5,2,0,10,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid283,valid284⟩
def node286 : Tree := .branch 3 5 node270 node285
theorem valid286 : node286.valid ![0,2,0,4,0,0,0] ![5,2,0,10,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid270,valid285⟩
def node287 : Tree := (.bad r462)
theorem valid287 : node287.valid ![0,2,0,4,5,0,0] ![5,2,0,10,5,3,3]=true := by decide +kernel
def node288 : Tree := .branch 4 5 node286 node287
theorem valid288 : node288.valid ![0,2,0,4,0,0,0] ![5,2,0,10,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid286,valid287⟩
def node289 : Tree := (.bad r61)
theorem valid289 : node289.valid ![0,2,0,4,0,4,0] ![5,2,0,10,5,4,3]=true := by decide +kernel
def node290 : Tree := .branch 5 4 node288 node289
theorem valid290 : node290.valid ![0,2,0,4,0,0,0] ![5,2,0,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid288,valid289⟩
def node291 : Tree := .branch 3 4 node267 node290
theorem valid291 : node291.valid ![0,2,0,3,0,0,0] ![5,2,0,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid267,valid290⟩
def node292 : Tree := (.bad r59)
theorem valid292 : node292.valid ![0,2,0,3,6,0,0] ![5,2,0,10,6,4,3]=true := by decide +kernel
def node293 : Tree := .branch 4 6 node291 node292
theorem valid293 : node293.valid ![0,2,0,3,0,0,0] ![5,2,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid291,valid292⟩
def node294 : Tree := .branch 3 3 node264 node293
theorem valid294 : node294.valid ![0,2,0,2,0,0,0] ![5,2,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid264,valid293⟩
def node295 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r39))))
theorem valid295 : node295.valid ![0,3,0,2,0,0,0] ![5,3,0,2,0,4,3]=true := by decide +kernel
def node296 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r41))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r568))) (.bad r34)) (.bad r47))) (.bad r45))) (.bad r31)) (.bad r43)))
theorem valid296 : node296.valid ![0,3,0,2,1,0,0] ![0,3,0,2,6,4,3]=true := by decide +kernel
def node297 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r41))) (.bad r42))))
theorem valid297 : node297.valid ![1,3,0,2,1,0,0] ![5,3,0,2,1,4,3]=true := by decide +kernel
def node298 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r568))) (.bad r34)) (.bad r47))) (.bad r45))) (.branch 4 6 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r34)) (.bad r46)) (.bad r48))) (.bad r47))) (.bad r45))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r44)))) (.bad r2620))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r568)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r48))) (.bad r45)) (.bad r2621)))) (.bad r2148))) (.bad r31)) (.bad r43))
theorem valid298 : node298.valid ![1,3,0,2,2,0,0] ![5,3,0,2,6,4,3]=true := by decide +kernel
def node299 : Tree := .branch 4 2 node297 node298
theorem valid299 : node299.valid ![1,3,0,2,1,0,0] ![5,3,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid297,valid298⟩
def node300 : Tree := .branch 0 1 node296 node299
theorem valid300 : node300.valid ![0,3,0,2,1,0,0] ![5,3,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid296,valid299⟩
def node301 : Tree := .branch 4 1 node295 node300
theorem valid301 : node301.valid ![0,3,0,2,0,0,0] ![5,3,0,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid295,valid300⟩
def node302 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r41))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r58))) (.bad r570))) (.bad r56)) (.bad r569))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid302 : node302.valid ![0,3,0,3,0,0,0] ![0,3,0,3,5,4,3]=true := by decide +kernel
def node303 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r39)) (.bad r51))) (.bad r50)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r58))) (.bad r570))) (.bad r56)) (.bad r569))) (.bad r55))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r570)) (.bad r2149))) (.bad r56)) (.bad r569))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r570))) (.branch 4 4 (.branch 6 1 .skip (.bad r57)) (.bad r2149))) (.bad r56)) (.bad r569)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid303 : node303.valid ![1,3,0,3,0,0,0] ![5,3,0,3,5,4,3]=true := by decide +kernel
def node304 : Tree := .branch 0 1 node302 node303
theorem valid304 : node304.valid ![0,3,0,3,0,0,0] ![5,3,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid302,valid303⟩
def node305 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r65))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r572))) (.bad r64))) (.bad r52)) (.bad r571)))
theorem valid305 : node305.valid ![0,3,0,4,0,0,0] ![0,3,0,4,4,3,3]=true := by decide +kernel
def node306 : Tree := (.branch 6 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r573))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r70)) (.bad r463))) (.bad r574))) (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r465)) (.bad r576))) (.bad r77)) (.bad r464))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 4 2 .skip (.bad r90))) (.branch 4 1 (.branch 3 9 .skip (.bad r363)) (.bad r578))) (.branch 6 1 (.branch 3 9 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r84)) (.bad r362))) (.bad r468)) (.bad r466))) (.bad r361)) (.bad r81)) (.bad r577))) (.bad r76))) (.bad r575)) (.bad r68))
theorem valid306 : node306.valid ![0,3,0,5,0,0,0] ![0,3,0,9,4,3,3]=true := by decide +kernel
def node307 : Tree := .branch 3 5 node305 node306
theorem valid307 : node307.valid ![0,3,0,4,0,0,0] ![0,3,0,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid305,valid306⟩
def node308 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r572))) (.bad r64))) (.bad r52)) (.bad r571))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r60)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r2151))) (.bad r64)) (.bad r2150))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2151))) (.branch 6 1 (.branch 4 4 .skip (.bad r67)) (.bad r572))) (.bad r64)) (.bad r2150)))) (.bad r52)) (.bad r571))))
theorem valid308 : node308.valid ![1,3,0,4,0,0,0] ![5,3,0,4,4,3,3]=true := by decide +kernel
def node309 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r573))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r72))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r73))) (.bad r70)) (.bad r574))) (.branch 4 3 (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r77)) (.bad r78)) (.bad r465))) (.bad r464))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 8 .skip (.bad r467))) (.branch 3 8 (.branch 4 1 .skip (.bad r578)) (.bad r1552))) (.branch 4 1 (.branch 6 1 (.branch 3 9 .skip (.bad r468)) (.bad r466)) (.bad r1551))) (.bad r81)) (.bad r577))) (.bad r76)) (.bad r1550)))
theorem valid309 : node309.valid ![1,3,0,5,0,0,0] ![1,3,0,9,3,3,2]=true := by decide +kernel
def node310 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r573))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r463)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r2153))) (.bad r574))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r463)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r2153))) (.bad r574))))
theorem valid310 : node310.valid ![2,3,0,5,0,0,0] ![5,3,0,5,3,2,2]=true := by decide +kernel
def node311 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r464))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r465))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r467)) (.bad r1515)))) (.branch 3 8 (.branch 4 1 .skip (.bad r578)) (.bad r1552))) (.branch 4 1 (.branch 6 1 (.branch 3 9 .skip (.bad r468)) (.bad r466)) (.bad r1551))) (.bad r577))) (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r464)) (.bad r576)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78)) (.bad r3086))) (.bad r465))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r467)) (.bad r3087))) (.bad r1515))) (.branch 3 8 (.branch 4 1 .skip (.bad r578)) (.bad r1552))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.branch 0 4 (.branch 3 9 .skip (.bad r468)) (.bad r3088))) (.bad r466)) (.bad r1551))) (.bad r577)))) (.bad r1550)) (.bad r2154))
theorem valid311 : node311.valid ![2,3,0,6,0,0,0] ![5,3,0,9,3,2,2]=true := by decide +kernel
def node312 : Tree := .branch 3 6 node310 node311
theorem valid312 : node312.valid ![2,3,0,5,0,0,0] ![5,3,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid310,valid311⟩
def node313 : Tree := (.bad r2152)
theorem valid313 : node313.valid ![2,3,0,5,0,3,0] ![5,3,0,9,3,3,2]=true := by decide +kernel
def node314 : Tree := .branch 5 3 node312 node313
theorem valid314 : node314.valid ![2,3,0,5,0,0,0] ![5,3,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid312,valid313⟩
def node315 : Tree := .branch 0 2 node309 node314
theorem valid315 : node315.valid ![1,3,0,5,0,0,0] ![5,3,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid309,valid314⟩
def node316 : Tree := (.bad r575)
theorem valid316 : node316.valid ![1,3,0,5,4,0,0] ![5,3,0,9,4,3,2]=true := by decide +kernel
def node317 : Tree := .branch 4 4 node315 node316
theorem valid317 : node317.valid ![1,3,0,5,0,0,0] ![5,3,0,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid315,valid316⟩
def node318 : Tree := (.bad r68)
theorem valid318 : node318.valid ![1,3,0,5,0,0,3] ![5,3,0,9,4,3,3]=true := by decide +kernel
def node319 : Tree := .branch 6 3 node317 node318
theorem valid319 : node319.valid ![1,3,0,5,0,0,0] ![5,3,0,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid317,valid318⟩
def node320 : Tree := .branch 3 5 node308 node319
theorem valid320 : node320.valid ![1,3,0,4,0,0,0] ![5,3,0,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid308,valid319⟩
def node321 : Tree := .branch 0 1 node307 node320
theorem valid321 : node321.valid ![0,3,0,4,0,0,0] ![5,3,0,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid307,valid320⟩
def node322 : Tree := (.bad r462)
theorem valid322 : node322.valid ![0,3,0,4,5,0,0] ![5,3,0,9,5,3,3]=true := by decide +kernel
def node323 : Tree := .branch 4 5 node321 node322
theorem valid323 : node323.valid ![0,3,0,4,0,0,0] ![5,3,0,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid321,valid322⟩
def node324 : Tree := (.bad r61)
theorem valid324 : node324.valid ![0,3,0,4,0,4,0] ![5,3,0,9,5,4,3]=true := by decide +kernel
def node325 : Tree := .branch 5 4 node323 node324
theorem valid325 : node325.valid ![0,3,0,4,0,0,0] ![5,3,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid323,valid324⟩
def node326 : Tree := .branch 3 4 node304 node325
theorem valid326 : node326.valid ![0,3,0,3,0,0,0] ![5,3,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid304,valid325⟩
def node327 : Tree := (.bad r59)
theorem valid327 : node327.valid ![0,3,0,3,6,0,0] ![5,3,0,9,6,4,3]=true := by decide +kernel
def node328 : Tree := .branch 4 6 node326 node327
theorem valid328 : node328.valid ![0,3,0,3,0,0,0] ![5,3,0,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid326,valid327⟩
def node329 : Tree := .branch 3 3 node301 node328
theorem valid329 : node329.valid ![0,3,0,2,0,0,0] ![5,3,0,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid301,valid328⟩
def node330 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r683))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r45)) (.bad r568))) (.bad r684))) (.bad r43))) (.bad r682)))
theorem valid330 : node330.valid ![0,4,0,2,0,0,0] ![0,4,0,2,5,4,3]=true := by decide +kernel
def node331 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r39))))
theorem valid331 : node331.valid ![1,4,0,2,0,0,0] ![5,4,0,2,0,4,3]=true := by decide +kernel
def node332 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r41))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r683))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r48))) (.bad r45)) (.bad r684))) (.bad r43))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r41))) (.bad r42)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r683))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r568)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r2217))) (.bad r684))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r568)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r2217))) (.bad r684)))) (.bad r43)) (.bad r2216)))) (.bad r682))
theorem valid332 : node332.valid ![1,4,0,2,1,0,0] ![5,4,0,2,5,4,3]=true := by decide +kernel
def node333 : Tree := .branch 4 1 node331 node332
theorem valid333 : node333.valid ![1,4,0,2,0,0,0] ![5,4,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid331,valid332⟩
def node334 : Tree := .branch 0 1 node330 node333
theorem valid334 : node334.valid ![0,4,0,2,0,0,0] ![5,4,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid330,valid333⟩
def node335 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r39)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r41))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r683))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r568)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r805))) (.bad r684))) (.bad r43)) (.bad r804))) (.bad r682)))
theorem valid335 : node335.valid ![0,5,0,2,0,0,0] ![0,5,0,2,5,4,3]=true := by decide +kernel
def node336 : Tree := (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r914))) (.branch 5 4 (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r803))) (.bad r914))) (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1377)) (.bad r803))) (.bad r914))) (.bad r1145)))) (.bad r1037)))
theorem valid336 : node336.valid ![0,6,0,2,0,0,0] ![0,10,0,2,0,4,3]=true := by decide +kernel
def node337 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r916))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r805))) (.bad r684))) (.bad r804)))
theorem valid337 : node337.valid ![0,6,0,2,1,0,0] ![0,6,0,2,5,3,2]=true := by decide +kernel
def node338 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1038))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1272))) (.bad r1038))) (.bad r1146)))) (.branch 6 2 (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r683))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1041))) (.branch 4 4 (.branch 6 1 .skip (.bad r805)) (.bad r916))) (.bad r1040))) (.branch 4 5 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1274))) (.branch 5 2 (.branch 1 10 .skip (.bad r1379)) (.bad r1040))) (.bad r916))) (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1273))) (.branch 1 9 (.branch 5 1 .skip (.bad r805)) (.bad r1275))) (.bad r683)) (.bad r1041))) (.bad r1147))) (.bad r804)) (.bad r1039)))
theorem valid338 : node338.valid ![0,7,0,2,1,0,0] ![0,10,0,2,5,3,2]=true := by decide +kernel
def node339 : Tree := .branch 1 7 node337 node338
theorem valid339 : node339.valid ![0,6,0,2,1,0,0] ![0,10,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid337,valid338⟩
def node340 : Tree := (.bad r682)
theorem valid340 : node340.valid ![0,6,0,2,1,4,0] ![0,10,0,2,5,4,2]=true := by decide +kernel
def node341 : Tree := .branch 5 4 node339 node340
theorem valid341 : node341.valid ![0,6,0,2,1,0,0] ![0,10,0,2,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid339,valid340⟩
def node342 : Tree := (.bad r915)
theorem valid342 : node342.valid ![0,6,0,2,1,0,3] ![0,10,0,2,5,4,3]=true := by decide +kernel
def node343 : Tree := .branch 6 3 node341 node342
theorem valid343 : node343.valid ![0,6,0,2,1,0,0] ![0,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid341,valid342⟩
def node344 : Tree := .branch 4 1 node336 node343
theorem valid344 : node344.valid ![0,6,0,2,0,0,0] ![0,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid336,valid343⟩
def node345 : Tree := .branch 1 6 node335 node344
theorem valid345 : node345.valid ![0,5,0,2,0,0,0] ![0,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid335,valid344⟩
def node346 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 2 (.branch 5 3 .skip (.bad r26)) (.bad r2288))) (.bad r39))) (.bad r803))))
theorem valid346 : node346.valid ![1,5,0,2,0,0,0] ![5,5,0,2,0,4,3]=true := by decide +kernel
def node347 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r41))) (.bad r42)))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r568))) (.bad r1643))) (.bad r684)) (.bad r1642))) (.bad r43)) (.bad r804))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r568))) (.bad r1643))) (.bad r684)) (.bad r1642))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1643))) (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r568)) (.bad r3308))) (.bad r805))) (.bad r684)) (.bad r1642)))) (.bad r804))) (.bad r2289))) (.bad r682))
theorem valid347 : node347.valid ![1,5,0,2,1,0,0] ![5,5,0,2,5,4,3]=true := by decide +kernel
def node348 : Tree := .branch 4 1 node346 node347
theorem valid348 : node348.valid ![1,5,0,2,0,0,0] ![5,5,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid346,valid347⟩
def node349 : Tree := (.branch 0 2 (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r914))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 8 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r803))) (.branch 5 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1377))) (.branch 6 3 (.branch 1 10 .skip (.bad r1378)) (.bad r803)))) (.bad r914))) (.bad r1730))) (.bad r1037))) (.branch 1 10 (.branch 5 1 (.branch 6 3 .skip (.branch 1 8 .skip (.branch 0 3 (.branch 1 9 .skip (.bad r1925)) (.bad r2861)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 4 .skip (.bad r1037))) (.bad r1730))) (.bad r914))) (.branch 1 9 (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 5 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1037)) (.bad r3428))) (.bad r1730))) (.bad r914))) .skip)) (.bad r803))) .skip))
theorem valid349 : node349.valid ![1,6,0,2,0,0,0] ![5,10,0,2,0,4,3]=true := by decide +kernel
def node350 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.branch 4 4 (.branch 6 1 .skip (.bad r805)) (.bad r916))) (.bad r684)) (.bad r1642))) (.bad r804)))
theorem valid350 : node350.valid ![1,6,0,2,1,0,0] ![1,6,0,2,5,3,2]=true := by decide +kernel
def node351 : Tree := (.branch 4 5 (.branch 1 8 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1038))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1040)) (.bad r916)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r683)) (.bad r805))) (.bad r1041))) (.bad r804)) (.bad r1039))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1146)) (.bad r1038)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1040)) (.bad r916)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r1380))) (.bad r1926))) (.bad r1274))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1041)) (.bad r1275))) (.bad r1871))) (.bad r1039))) (.bad r1870))) (.bad r1800))
theorem valid351 : node351.valid ![1,7,0,2,1,0,0] ![1,10,0,2,5,3,2]=true := by decide +kernel
def node352 : Tree := .branch 1 7 node350 node351
theorem valid352 : node352.valid ![1,6,0,2,1,0,0] ![1,10,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid350,valid351⟩
def node353 : Tree := (.branch 0 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r1870))) (.bad r1038)))) (.bad r1731))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1038)) (.bad r3429))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r42)) (.bad r2804)) (.bad r3430)))) (.bad r1731))) .skip))
theorem valid353 : node353.valid ![2,6,0,2,1,0,0] ![5,9,0,2,1,3,2]=true := by decide +kernel
def node354 : Tree := (.branch 1 7 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1643))) (.branch 4 4 (.branch 6 1 .skip (.bad r805)) (.bad r916))) (.bad r684)) (.bad r1642))) (.branch 6 2 (.branch 4 5 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1274))) (.branch 5 2 (.branch 1 9 .skip (.bad r1926)) (.bad r1040))) (.bad r916))) (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r1871))) (.branch 1 8 (.branch 5 1 .skip (.bad r805)) (.bad r2402))) (.bad r683)) (.bad r1041))) (.bad r1800)) (.bad r1039)))
theorem valid354 : node354.valid ![2,6,0,2,2,0,0] ![2,9,0,2,5,2,2]=true := by decide +kernel
def node355 : Tree := (.branch 1 9 (.branch 4 5 (.branch 0 4 (.branch 1 7 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r683)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r805))) (.branch 5 1 (.branch 6 1 .skip (.bad r1643)) (.bad r916))) (.bad r684)) (.bad r1642))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1040)) (.bad r916)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1041)) (.bad r2805))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2402))) (.branch 4 3 (.branch 6 1 .skip (.bad r1871)) (.bad r2862))) (.bad r2401))) (.bad r1039))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1642)) (.bad r916)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1643)) (.bad r3432))) (.branch 5 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r1041))) (.branch 4 3 (.branch 6 1 .skip (.bad r2805)) (.bad r3534))) (.bad r3532))) (.branch 1 7 (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r916))) (.bad r4043))) (.bad r4042)) .skip)) (.bad r3431)) .skip)) (.bad r2746)) .skip)
theorem valid355 : node355.valid ![3,6,0,2,2,0,0] ![5,9,0,2,5,2,2]=true := by decide +kernel
def node356 : Tree := .branch 0 3 node354 node355
theorem valid356 : node356.valid ![2,6,0,2,2,0,0] ![5,9,0,2,5,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid354,valid355⟩
def node357 : Tree := (.bad r804)
theorem valid357 : node357.valid ![2,6,0,2,2,3,0] ![5,9,0,2,5,3,2]=true := by decide +kernel
def node358 : Tree := .branch 5 3 node356 node357
theorem valid358 : node358.valid ![2,6,0,2,2,0,0] ![5,9,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid356,valid357⟩
def node359 : Tree := .branch 4 2 node353 node358
theorem valid359 : node359.valid ![2,6,0,2,1,0,0] ![5,9,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid353,valid358⟩

end
end Profile60

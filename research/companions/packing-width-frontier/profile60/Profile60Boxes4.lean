import Profile60Boxes3
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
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
def node360 : Tree := .skip
theorem valid360 : node360.valid ![2,10,0,2,1,0,0] ![5,10,0,2,5,3,2]=true := by decide +kernel
def node361 : Tree := .branch 1 10 node359 node360
theorem valid361 : node361.valid ![2,6,0,2,1,0,0] ![5,10,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid359,valid360⟩
def node362 : Tree := .branch 0 2 node352 node361
theorem valid362 : node362.valid ![1,6,0,2,1,0,0] ![5,10,0,2,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid352,valid361⟩
def node363 : Tree := (.bad r682)
theorem valid363 : node363.valid ![1,6,0,2,1,4,0] ![5,10,0,2,5,4,2]=true := by decide +kernel
def node364 : Tree := .branch 5 4 node362 node363
theorem valid364 : node364.valid ![1,6,0,2,1,0,0] ![5,10,0,2,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid362,valid363⟩
def node365 : Tree := (.bad r915)
theorem valid365 : node365.valid ![1,6,0,2,1,0,3] ![5,10,0,2,5,4,3]=true := by decide +kernel
def node366 : Tree := .branch 6 3 node364 node365
theorem valid366 : node366.valid ![1,6,0,2,1,0,0] ![5,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid364,valid365⟩
def node367 : Tree := .branch 4 1 node349 node366
theorem valid367 : node367.valid ![1,6,0,2,0,0,0] ![5,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid349,valid366⟩
def node368 : Tree := .branch 1 6 node348 node367
theorem valid368 : node368.valid ![1,5,0,2,0,0,0] ![5,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid348,valid367⟩
def node369 : Tree := .branch 0 1 node345 node368
theorem valid369 : node369.valid ![0,5,0,2,0,0,0] ![5,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid345,valid368⟩
def node370 : Tree := .branch 1 5 node334 node369
theorem valid370 : node370.valid ![0,4,0,2,0,0,0] ![5,10,0,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid334,valid369⟩
def node371 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r570)) (.bad r688))) (.bad r56)) (.bad r569))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid371 : node371.valid ![0,4,0,3,0,0,0] ![0,4,0,3,5,4,3]=true := by decide +kernel
def node372 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r56)) (.bad r57)) (.bad r570))) (.bad r569))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid372 : node372.valid ![1,4,0,3,0,0,0] ![1,4,0,3,4,4,3]=true := by decide +kernel
def node373 : Tree := (.branch 5 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r686)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2219))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r569))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r570))) (.bad r55)) (.bad r2220))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r687))) (.bad r2219))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r569)) (.bad r688)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57)) (.bad r3192))) (.bad r570))) (.bad r55)) (.bad r2220)))) (.bad r52))) (.bad r2218))
theorem valid373 : node373.valid ![2,4,0,3,0,0,0] ![5,4,0,3,4,4,3]=true := by decide +kernel
def node374 : Tree := .branch 0 2 node372 node373
theorem valid374 : node374.valid ![1,4,0,3,0,0,0] ![5,4,0,3,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid372,valid373⟩
def node375 : Tree := (.bad r1594)
theorem valid375 : node375.valid ![1,4,0,3,5,0,0] ![5,4,0,3,5,4,3]=true := by decide +kernel
def node376 : Tree := .branch 4 5 node374 node375
theorem valid376 : node376.valid ![1,4,0,3,0,0,0] ![5,4,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid374,valid375⟩
def node377 : Tree := .branch 0 1 node371 node376
theorem valid377 : node377.valid ![0,4,0,3,0,0,0] ![5,4,0,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid371,valid376⟩
def node378 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r691))) (.bad r64)) (.bad r690))) (.bad r571))) (.branch 5 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r573))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r463)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r693))) (.bad r574))) (.branch 6 2 (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r465))) (.branch 4 2 (.branch 6 1 .skip (.bad r78)) (.bad r576))) (.bad r464))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r363))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 6 1 (.branch 3 8 .skip (.branch 3 9 (.branch 5 1 .skip (.bad r362)) (.bad r697))) (.bad r578))) (.bad r577)) (.bad r695))) (.bad r694))) (.bad r575)) (.bad r692)))
theorem valid378 : node378.valid ![0,4,0,4,0,0,0] ![0,4,0,9,4,3,2]=true := by decide +kernel
def node379 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r691)) (.bad r1595))) (.bad r64)) (.bad r690))) (.bad r571))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r60)) (.bad r2221)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r66))) (.branch 4 3 (.branch 6 1 .skip (.bad r572)) (.bad r1595))) (.bad r64)) (.bad r690))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3195))) (.bad r691))) (.branch 4 3 (.branch 6 1 .skip (.bad r572)) (.bad r1595))) (.bad r64)) (.bad r690)))) (.bad r571))))
theorem valid379 : node379.valid ![1,4,0,4,0,0,0] ![5,4,0,4,4,3,2]=true := by decide +kernel
def node380 : Tree := (.branch 3 6 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r463))) (.bad r1597))) (.bad r574)) (.bad r1596))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r464)) (.bad r576)))) (.branch 5 1 (.branch 4 2 .skip (.bad r465)) (.bad r1598))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r363))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r697)) (.bad r578)) (.bad r1551))) (.bad r577)) (.bad r695))) (.bad r1550)) (.bad r694)))
theorem valid380 : node380.valid ![1,4,0,5,0,0,0] ![1,4,0,9,3,2,2]=true := by decide +kernel
def node381 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r463))) (.bad r1597))) (.bad r574)) (.bad r1596))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1597))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r463)) (.bad r3196))) (.bad r693))) (.bad r574)) (.bad r1596))))
theorem valid381 : node381.valid ![2,4,0,5,0,0,0] ![5,4,0,5,3,2,2]=true := by decide +kernel
def node382 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r464)) (.bad r576)))) (.branch 5 1 (.branch 4 2 .skip (.bad r465)) (.bad r1598))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r1552))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r697)) (.bad r578)) (.bad r1551))) (.bad r577)) (.bad r695))) (.branch 3 7 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r464)) (.bad r3198))) (.bad r576))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r465)) (.bad r3199))) (.bad r1598))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 9 .skip (.bad r3202))) (.bad r1552))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r578)) (.bad r1551)) (.bad r2669))) (.bad r577)) (.bad r695)))) (.bad r1550)) (.bad r694))
theorem valid382 : node382.valid ![2,4,0,6,0,0,0] ![5,4,0,9,3,2,2]=true := by decide +kernel
def node383 : Tree := .branch 3 6 node381 node382
theorem valid383 : node383.valid ![2,4,0,5,0,0,0] ![5,4,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid381,valid382⟩
def node384 : Tree := .branch 0 2 node380 node383
theorem valid384 : node384.valid ![1,4,0,5,0,0,0] ![5,4,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid380,valid383⟩
def node385 : Tree := (.bad r575)
theorem valid385 : node385.valid ![1,4,0,5,4,0,0] ![5,4,0,9,4,2,2]=true := by decide +kernel
def node386 : Tree := .branch 4 4 node384 node385
theorem valid386 : node386.valid ![1,4,0,5,0,0,0] ![5,4,0,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid384,valid385⟩
def node387 : Tree := (.bad r692)
theorem valid387 : node387.valid ![1,4,0,5,0,3,0] ![5,4,0,9,4,3,2]=true := by decide +kernel
def node388 : Tree := .branch 5 3 node386 node387
theorem valid388 : node388.valid ![1,4,0,5,0,0,0] ![5,4,0,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid386,valid387⟩
def node389 : Tree := .branch 3 5 node379 node388
theorem valid389 : node389.valid ![1,4,0,4,0,0,0] ![5,4,0,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid379,valid388⟩
def node390 : Tree := .branch 0 1 node378 node389
theorem valid390 : node390.valid ![0,4,0,4,0,0,0] ![5,4,0,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid378,valid389⟩
def node391 : Tree := (.bad r462)
theorem valid391 : node391.valid ![0,4,0,4,5,0,0] ![5,4,0,9,5,3,2]=true := by decide +kernel
def node392 : Tree := .branch 4 5 node390 node391
theorem valid392 : node392.valid ![0,4,0,4,0,0,0] ![5,4,0,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid390,valid391⟩
def node393 : Tree := (.bad r61)
theorem valid393 : node393.valid ![0,4,0,4,0,4,0] ![5,4,0,9,5,4,2]=true := by decide +kernel
def node394 : Tree := .branch 5 4 node392 node393
theorem valid394 : node394.valid ![0,4,0,4,0,0,0] ![5,4,0,9,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid392,valid393⟩
def node395 : Tree := (.bad r689)
theorem valid395 : node395.valid ![0,4,0,4,0,0,3] ![5,4,0,9,5,4,3]=true := by decide +kernel
def node396 : Tree := .branch 6 3 node394 node395
theorem valid396 : node396.valid ![0,4,0,4,0,0,0] ![5,4,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid394,valid395⟩
def node397 : Tree := .branch 3 4 node377 node396
theorem valid397 : node397.valid ![0,4,0,3,0,0,0] ![5,4,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid377,valid396⟩
def node398 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r807))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r570))) (.branch 4 4 (.branch 6 1 .skip (.bad r57)) (.bad r688))) (.bad r569))) (.bad r55)) (.bad r808))) (.bad r52)))
theorem valid398 : node398.valid ![0,5,0,3,0,0,0] ![0,5,0,3,5,3,3]=true := by decide +kernel
def node399 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r686)))) (.branch 6 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r687))) (.bad r807))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r688))) (.bad r918))) (.bad r808)) (.bad r917))) (.bad r52)))
theorem valid399 : node399.valid ![0,6,0,3,0,0,0] ![0,6,0,3,4,3,3]=true := by decide +kernel
def node400 : Tree := (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r686))) (.bad r1042))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1276))) (.branch 1 9 (.branch 6 1 .skip (.bad r686)) (.bad r1277)))) (.bad r1042))) (.bad r1148)))
theorem valid400 : node400.valid ![0,7,0,3,0,0,0] ![0,10,0,3,0,3,3]=true := by decide +kernel
def node401 : Tree := (.branch 5 3 (.branch 6 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r570))) (.branch 6 1 (.branch 4 4 .skip (.bad r688)) (.bad r1044))) (.bad r808)) (.bad r917))) (.branch 4 4 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1044))) (.branch 5 1 (.branch 6 1 .skip (.bad r918)) (.bad r1149))) (.bad r808)) (.bad r917))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r1149)))) (.branch 5 1 (.branch 4 3 .skip (.bad r918)) (.bad r1279))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1382))) (.branch 4 2 (.branch 6 1 .skip (.bad r1279)) (.bad r1383))) (.bad r1381))) (.bad r1278))) (.bad r1150))) (.bad r52)) (.bad r1043))
theorem valid401 : node401.valid ![0,7,0,3,1,0,0] ![0,10,0,3,4,3,3]=true := by decide +kernel
def node402 : Tree := .branch 4 1 node400 node401
theorem valid402 : node402.valid ![0,7,0,3,0,0,0] ![0,10,0,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid400,valid401⟩
def node403 : Tree := .branch 1 7 node399 node402
theorem valid403 : node403.valid ![0,6,0,3,0,0,0] ![0,10,0,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid399,valid402⟩
def node404 : Tree := (.bad r919)
theorem valid404 : node404.valid ![0,6,0,3,5,0,0] ![0,10,0,3,5,3,3]=true := by decide +kernel
def node405 : Tree := .branch 4 5 node403 node404
theorem valid405 : node405.valid ![0,6,0,3,0,0,0] ![0,10,0,3,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid403,valid404⟩
def node406 : Tree := .branch 1 6 node398 node405
theorem valid406 : node406.valid ![0,5,0,3,0,0,0] ![0,10,0,3,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid398,valid405⟩
def node407 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r807))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r569)) (.bad r688)))) (.branch 5 1 (.branch 4 4 .skip (.bad r570)) (.bad r1645))) (.bad r808))) (.bad r52)) (.bad r1644)))
theorem valid407 : node407.valid ![1,5,0,3,0,0,0] ![1,5,0,3,4,3,3]=true := by decide +kernel
def node408 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r686)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r687))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r569)) (.bad r688)))) (.branch 5 1 (.branch 4 4 .skip (.bad r570)) (.bad r1645))) (.bad r808))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r569)) (.bad r3311))) (.bad r688))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r570)) (.bad r3312))) (.bad r1645))) (.bad r808)))) (.bad r52)) (.bad r1644)))
theorem valid408 : node408.valid ![2,5,0,3,0,0,0] ![5,5,0,3,4,3,3]=true := by decide +kernel
def node409 : Tree := .branch 0 2 node407 node408
theorem valid409 : node409.valid ![1,5,0,3,0,0,0] ![5,5,0,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid407,valid408⟩
def node410 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r686)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r688))) (.bad r918))) (.bad r808)) (.bad r917))) (.bad r1644)))
theorem valid410 : node410.valid ![1,6,0,3,0,0,0] ![1,6,0,3,4,3,2]=true := by decide +kernel
def node411 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r686))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1277))) (.bad r1872)))) (.bad r1042))) (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r918))) (.branch 4 3 (.branch 6 1 .skip (.bad r1044)) (.bad r1801))) (.bad r808)) (.bad r917))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1381))) (.branch 5 2 (.branch 1 10 .skip (.bad r1383)) (.bad r917))) (.bad r1149))) (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1279))) (.branch 1 9 (.branch 5 1 .skip (.bad r1044)) (.bad r1928))) (.bad r807)) (.bad r918))) (.bad r1150)) (.bad r1873))) (.bad r1043)))
theorem valid411 : node411.valid ![1,7,0,3,0,0,0] ![1,10,0,3,4,3,2]=true := by decide +kernel
def node412 : Tree := .branch 1 7 node410 node411
theorem valid412 : node412.valid ![1,6,0,3,0,0,0] ![1,10,0,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid410,valid411⟩
def node413 : Tree := (.branch 0 3 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r686)))) (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r1872))) (.branch 1 8 (.branch 6 1 .skip (.bad r686)) (.bad r2403)))) (.bad r1042)))) (.branch 1 9 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r686)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r2403))) (.bad r2806))) (.bad r1042))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3434))) (.bad r3433)) .skip))) .skip))
theorem valid413 : node413.valid ![2,6,0,3,0,0,0] ![5,9,0,3,0,3,2]=true := by decide +kernel
def node414 : Tree := (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r570))) (.branch 6 1 (.branch 4 4 .skip (.bad r688)) (.bad r1645))) (.bad r808)) (.bad r917))) (.branch 4 4 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r687)) (.bad r807)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1044))) (.branch 5 1 (.branch 6 1 .skip (.bad r918)) (.bad r1801))) (.bad r808)) (.bad r917))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r1149)))) (.branch 5 1 (.branch 4 3 .skip (.bad r918)) (.bad r2404))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1928))) (.branch 4 2 (.branch 6 1 .skip (.bad r1279)) (.bad r2452))) (.bad r1927))) (.bad r1873))) (.bad r2360)))
theorem valid414 : node414.valid ![2,6,0,3,1,0,0] ![2,9,0,3,4,2,2]=true := by decide +kernel
def node415 : Tree := (.branch 1 9 (.branch 4 2 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1873))) (.branch 6 2 (.branch 1 8 .skip (.bad r2404)) (.bad r687))) (.bad r807))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r807)) (.bad r4045))) (.bad r3435))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2360)) (.bad r3436))) (.branch 4 3 (.branch 1 8 .skip (.bad r2864)) (.bad r918))) (.branch 4 3 (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1645)) (.bad r2747))) (.bad r808)) (.bad r917))) .skip)
theorem valid415 : node415.valid ![3,6,0,3,1,0,0] ![5,9,0,3,4,2,2]=true := by decide +kernel
def node416 : Tree := .branch 0 3 node414 node415
theorem valid416 : node416.valid ![2,6,0,3,1,0,0] ![5,9,0,3,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid414,valid415⟩
def node417 : Tree := (.bad r1644)
theorem valid417 : node417.valid ![2,6,0,3,1,3,0] ![5,9,0,3,4,3,2]=true := by decide +kernel
def node418 : Tree := .branch 5 3 node416 node417
theorem valid418 : node418.valid ![2,6,0,3,1,0,0] ![5,9,0,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid416,valid417⟩
def node419 : Tree := .branch 4 1 node413 node418
theorem valid419 : node419.valid ![2,6,0,3,0,0,0] ![5,9,0,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid413,valid418⟩
def node420 : Tree := .skip
theorem valid420 : node420.valid ![2,10,0,3,0,0,0] ![5,10,0,3,4,3,2]=true := by decide +kernel
def node421 : Tree := .branch 1 10 node419 node420
theorem valid421 : node421.valid ![2,6,0,3,0,0,0] ![5,10,0,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid419,valid420⟩
def node422 : Tree := .branch 0 2 node412 node421
theorem valid422 : node422.valid ![1,6,0,3,0,0,0] ![5,10,0,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid412,valid421⟩
def node423 : Tree := (.bad r1732)
theorem valid423 : node423.valid ![1,6,0,3,0,0,3] ![5,10,0,3,4,3,3]=true := by decide +kernel
def node424 : Tree := .branch 6 3 node422 node423
theorem valid424 : node424.valid ![1,6,0,3,0,0,0] ![5,10,0,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid422,valid423⟩
def node425 : Tree := .branch 1 6 node409 node424
theorem valid425 : node425.valid ![1,5,0,3,0,0,0] ![5,10,0,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid409,valid424⟩
def node426 : Tree := (.bad r1594)
theorem valid426 : node426.valid ![1,5,0,3,5,0,0] ![5,10,0,3,5,3,3]=true := by decide +kernel
def node427 : Tree := .branch 4 5 node425 node426
theorem valid427 : node427.valid ![1,5,0,3,0,0,0] ![5,10,0,3,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid425,valid426⟩
def node428 : Tree := .branch 0 1 node406 node427
theorem valid428 : node428.valid ![0,5,0,3,0,0,0] ![5,10,0,3,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid406,valid427⟩
def node429 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r64)) (.bad r572)) (.bad r691))) (.bad r690))) (.bad r571))) (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r811))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r693))) (.bad r574))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r576))) (.bad r813))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r816))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r697)) (.bad r578)) (.bad r815))) (.bad r695))) (.bad r814)) (.bad r694)) (.bad r812))) (.bad r692)))
theorem valid429 : node429.valid ![0,5,0,4,0,0,0] ![0,5,0,9,3,3,2]=true := by decide +kernel
def node430 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r921))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r572))) (.branch 5 1 (.branch 6 1 .skip (.bad r691)) (.bad r922))) (.bad r64)) (.bad r690)))) (.branch 6 2 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r573))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r925))) (.branch 4 2 (.branch 6 1 .skip (.bad r693)) (.bad r811))) (.bad r924))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r695)) (.bad r927)))) (.branch 4 1 (.branch 3 8 .skip (.bad r816)) (.bad r813))) (.branch 6 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r576)) (.bad r815))) (.bad r696)) (.bad r926))) (.bad r814)) (.bad r812))) (.bad r923)))
theorem valid430 : node430.valid ![0,6,0,4,0,0,0] ![0,6,0,8,3,2,2]=true := by decide +kernel
def node431 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r809)) (.bad r1045)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r690)) (.bad r922)))) (.branch 5 1 (.branch 4 3 .skip (.bad r691)) (.bad r921))) (.bad r1046))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1280))) (.branch 6 2 (.branch 1 10 .skip (.bad r1384)) (.bad r809))) (.bad r1045))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r1281))) (.bad r1152))) (.branch 4 2 (.branch 6 1 .skip (.bad r921)) (.bad r1153))) (.bad r1046)) (.bad r1151))))
theorem valid431 : node431.valid ![0,7,0,4,0,0,0] ![0,10,0,4,3,2,2]=true := by decide +kernel
def node432 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r924)) (.bad r811)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r573)) (.bad r693))) (.bad r925))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1050))) (.branch 3 7 (.branch 6 1 .skip (.bad r926)) (.bad r1051))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r927)) (.bad r813)) (.bad r1048))) (.bad r812)) (.bad r1049))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 7 (.branch 3 6 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1283))) (.branch 4 2 (.branch 1 10 .skip (.bad r1387)) (.bad r1049))) (.bad r1157))) (.branch 4 1 (.branch 3 6 .skip (.branch 1 9 (.branch 3 7 .skip (.bad r1050)) (.bad r1284))) (.bad r1156))) (.branch 6 1 (.branch 3 7 (.branch 4 2 (.branch 3 6 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r1282))) (.branch 1 9 (.branch 4 1 .skip (.bad r1048)) (.bad r1285))) (.bad r811)) (.bad r1051)) (.bad r1154))) (.bad r1158)) (.bad r1155))) (.bad r1047)) (.bad r923))
theorem valid432 : node432.valid ![0,7,0,5,0,0,0] ![0,10,0,8,3,2,2]=true := by decide +kernel
def node433 : Tree := .branch 3 5 node431 node432
theorem valid433 : node433.valid ![0,7,0,4,0,0,0] ![0,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid431,valid432⟩
def node434 : Tree := .branch 1 7 node430 node433
theorem valid434 : node434.valid ![0,6,0,4,0,0,0] ![0,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid430,valid433⟩
def node435 : Tree := (.bad r928)
theorem valid435 : node435.valid ![0,6,0,9,0,0,0] ![0,10,0,9,3,2,2]=true := by decide +kernel
def node436 : Tree := .branch 3 9 node434 node435
theorem valid436 : node436.valid ![0,6,0,4,0,0,0] ![0,10,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid434,valid435⟩
def node437 : Tree := (.bad r920)
theorem valid437 : node437.valid ![0,6,0,4,0,3,0] ![0,10,0,9,3,3,2]=true := by decide +kernel
def node438 : Tree := .branch 5 3 node436 node437
theorem valid438 : node438.valid ![0,6,0,4,0,0,0] ![0,10,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid436,valid437⟩
def node439 : Tree := .branch 1 6 node429 node438
theorem valid439 : node439.valid ![0,5,0,4,0,0,0] ![0,10,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid429,valid438⟩
def node440 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1646))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r690))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r572))) (.bad r691))) (.bad r571)) (.bad r1647))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1646))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r690)) (.bad r1595)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r572))) (.bad r691))) (.bad r571)) (.bad r1647))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3314))) (.bad r1646))) (.bad r809))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r690)) (.bad r1595)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r572)) (.bad r3315))) (.bad r691))) (.bad r571)) (.bad r1647)))))
theorem valid440 : node440.valid ![1,5,0,4,0,0,0] ![5,5,0,4,3,3,2]=true := by decide +kernel
def node441 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r73))) (.branch 4 2 (.branch 6 1 .skip (.bad r693)) (.bad r811))) (.bad r574)) (.bad r1596))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r576))) (.bad r813))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r816))) (.branch 3 8 (.branch 6 1 .skip (.bad r466)) (.bad r696))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r578)) (.bad r815)) (.bad r1648))) (.bad r695))) (.bad r814)) (.bad r694)) (.bad r812)))
theorem valid441 : node441.valid ![1,5,0,5,0,0,0] ![1,5,0,9,3,2,2]=true := by decide +kernel
def node442 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1597))) (.branch 4 2 (.branch 6 1 .skip (.bad r693)) (.bad r811))) (.bad r574)) (.bad r1596))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r695)) (.bad r1648)))) (.branch 4 1 (.branch 3 8 .skip (.bad r816)) (.bad r813))) (.branch 6 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r576)) (.bad r815))) (.bad r696)) (.bad r1598))) (.bad r814)) (.bad r694)) (.bad r812)))
theorem valid442 : node442.valid ![2,5,0,5,0,0,0] ![2,5,0,8,3,2,2]=true := by decide +kernel
def node443 : Tree := (.branch 4 3 (.branch 3 6 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r573)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r693))) (.branch 5 1 (.branch 6 1 .skip (.bad r1597)) (.bad r811))) (.bad r574)) (.bad r1596))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1596)) (.bad r811)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1597)) (.bad r3319))) (.branch 5 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r811))) (.bad r3995))) (.bad r3994))) (.bad r3318))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r695)) (.bad r3320))) (.bad r1648))) (.branch 3 7 (.branch 4 1 .skip (.bad r813)) (.bad r2706))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r696)) (.bad r3321))) (.bad r1598)) (.bad r2705))) (.bad r694)) (.bad r812))) (.bad r2704))
theorem valid443 : node443.valid ![3,5,0,5,0,0,0] ![5,5,0,8,3,2,2]=true := by decide +kernel
def node444 : Tree := .branch 0 3 node442 node443
theorem valid444 : node444.valid ![2,5,0,5,0,0,0] ![5,5,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid442,valid443⟩
def node445 : Tree := (.bad r2290)
theorem valid445 : node445.valid ![2,5,0,9,0,0,0] ![5,5,0,9,3,2,2]=true := by decide +kernel
def node446 : Tree := .branch 3 9 node444 node445
theorem valid446 : node446.valid ![2,5,0,5,0,0,0] ![5,5,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid444,valid445⟩
def node447 : Tree := .branch 0 2 node441 node446
theorem valid447 : node447.valid ![1,5,0,5,0,0,0] ![5,5,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid441,valid446⟩
def node448 : Tree := (.bad r692)
theorem valid448 : node448.valid ![1,5,0,5,0,3,0] ![5,5,0,9,3,3,2]=true := by decide +kernel
def node449 : Tree := .branch 5 3 node447 node448
theorem valid449 : node449.valid ![1,5,0,5,0,0,0] ![5,5,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid447,valid448⟩

end
end Profile60

import Profile61Boxes70
import Profile61Rows18
import Profile61Rows19
import Profile61Rows25
import Profile61Rows26
import Profile61Rows3
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node6390 : Tree := .branch 2 10 node6380 node6389
theorem valid6390 : node6390.valid ![0,3,9,0,0,0,0,0] ![0,3,14,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6380,valid6389⟩
def node6391 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r1218))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1013)) (.bad r826)) (.bad r2820))) (.bad r1012)) (.bad r1217))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1221)) (.bad r1223)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1220)) (.bad r2823))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1021)) (.bad r1014)) (.bad r2822))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r635)) (.bad r1020))) (.bad r1222)) (.bad r831)) (.bad r1219))) (.bad r1019)) (.bad r830)) (.bad r2821)))
theorem valid6391 : node6391.valid ![1,3,9,0,0,0,0,0] ![1,3,9,3,3,2,2,1]=true := by decide +kernel
def node6392 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1217)) (.bad r2820)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r3876))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1011)) (.bad r826))) (.bad r1218)) (.bad r3874))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1221)) (.bad r1223)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1220)) (.bad r2823))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1014)) (.bad r2822)) (.bad r3879))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1222)) (.bad r831)) (.bad r1219)) (.bad r3878))) (.bad r2821)))
theorem valid6392 : node6392.valid ![2,3,9,0,0,0,0,0] ![2,3,9,3,2,2,1,1]=true := by decide +kernel
def node6393 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r6811)) (.bad r1217))) (.bad r2820))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r827)) (.bad r5389))) (.bad r3876))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5388))) (.branch 5 1 (.branch 0 5 .skip (.bad r6812)) (.bad r826))) (.bad r1011)) (.bad r1218)) (.bad r3874))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 3 .skip (.bad r6814))) (.branch 3 2 (.branch 0 5 .skip (.bad r6813)) (.bad r2823))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r3879))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r1219)) (.bad r4675))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r1223)) (.bad r5566))) (.bad r1220)) (.bad r2822)) (.bad r3878))) (.bad r2821)) (.bad r4674)))
theorem valid6393 : node6393.valid ![3,3,9,0,0,0,0,0] ![5,3,9,3,2,2,1,1]=true := by decide +kernel
def node6394 : Tree := .branch 0 3 node6392 node6393
theorem valid6394 : node6394.valid ![2,3,9,0,0,0,0,0] ![5,3,9,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6392,valid6393⟩
def node6395 : Tree := (.bad r3877)
theorem valid6395 : node6395.valid ![2,3,9,0,3,0,0,0] ![5,3,9,3,3,2,1,1]=true := by decide +kernel
def node6396 : Tree := .branch 4 3 node6394 node6395
theorem valid6396 : node6396.valid ![2,3,9,0,0,0,0,0] ![5,3,9,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6394,valid6395⟩
def node6397 : Tree := (.bad r3875)
theorem valid6397 : node6397.valid ![2,3,9,0,0,0,2,0] ![5,3,9,3,3,2,2,1]=true := by decide +kernel
def node6398 : Tree := .branch 6 2 node6396 node6397
theorem valid6398 : node6398.valid ![2,3,9,0,0,0,0,0] ![5,3,9,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6396,valid6397⟩
def node6399 : Tree := .branch 0 2 node6391 node6398
theorem valid6399 : node6399.valid ![1,3,9,0,0,0,0,0] ![5,3,9,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6391,valid6398⟩
def node6400 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r1024)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1225)) (.bad r2826))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r834)) (.bad r2825))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1027))) (.branch 3 2 (.branch 7 1 .skip (.bad r834)) (.bad r1229))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r645)) (.bad r1230))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r1026)) (.bad r1227)) (.bad r2827))) (.bad r1025)) (.bad r1228)))
theorem valid6400 : node6400.valid ![1,3,10,0,0,0,0,0] ![1,3,10,3,2,2,1,1]=true := by decide +kernel
def node6401 : Tree := (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 12 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r1234))) (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r1235))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r1030)) (.bad r2829))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1034)) (.bad r1031)) (.bad r1232)) (.bad r1233))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 13 .skip (.bad r1240))) (.branch 2 13 (.branch 5 1 .skip (.bad r1035)) (.bad r1241))) (.branch 2 13 (.branch 4 1 (.branch 5 1 .skip (.bad r1038)) (.bad r1238)) (.bad r2831))) (.bad r1239)) (.bad r1237)) (.bad r2830))) (.bad r1236)) (.bad r1231)) (.bad r2828))
theorem valid6401 : node6401.valid ![1,3,11,0,0,0,0,0] ![1,3,14,3,2,2,1,1]=true := by decide +kernel
def node6402 : Tree := .branch 2 11 node6400 node6401
theorem valid6402 : node6402.valid ![1,3,10,0,0,0,0,0] ![1,3,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6400,valid6401⟩
def node6403 : Tree := (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1228)) (.bad r2827)))) (.branch 3 1 (.branch 4 1 .skip (.bad r2826)) (.bad r3882))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1229)) (.bad r834)) (.bad r3881))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r1024)) (.bad r1227))) (.bad r1230)) (.bad r1225)) (.bad r2825))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 12 .skip (.branch 3 1 .skip (.branch 2 13 (.branch 3 2 .skip (.bad r1239)) (.bad r2831)))) (.branch 2 12 (.branch 3 1 .skip (.bad r1234)) (.bad r1237))) (.branch 2 12 (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r1235)) (.bad r2830))) (.branch 2 12 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r1030)) (.bad r2829)) (.bad r3885))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 13 .skip (.bad r1241)) (.bad r1031)) (.bad r1232)) (.bad r1233)) (.bad r3884))) (.bad r2828)))
theorem valid6403 : node6403.valid ![2,3,10,0,0,0,0,0] ![2,3,13,2,2,1,1,1]=true := by decide +kernel
def node6404 : Tree := (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 2 (.branch 3 1 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5567))) (.branch 4 2 (.branch 0 5 .skip (.bad r6815)) (.bad r1228))) (.bad r2827))) (.branch 3 1 (.branch 4 1 .skip (.bad r2826)) (.bad r3882))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r3881)) (.bad r4677))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r1230)) (.bad r5568))) (.bad r1225)) (.bad r2825)) (.bad r4676))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 2 12 .skip (.bad r2830)) (.bad r5569))) (.branch 2 12 (.branch 6 1 .skip (.bad r1030)) (.bad r3885))) (.branch 2 12 (.branch 5 1 (.branch 6 1 .skip (.bad r1232)) (.bad r1233)) (.bad r4680))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.branch 0 4 (.branch 2 13 .skip (.bad r2831)) (.bad r5570))) (.bad r1235)) (.bad r2829)) (.bad r3884))) (.bad r2828)) (.bad r4679)) (.bad r4678)))
theorem valid6404 : node6404.valid ![3,3,10,0,0,0,0,0] ![5,3,13,2,2,1,1,1]=true := by decide +kernel
def node6405 : Tree := .branch 0 3 node6403 node6404
theorem valid6405 : node6405.valid ![2,3,10,0,0,0,0,0] ![5,3,13,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6403,valid6404⟩
def node6406 : Tree := (.bad r3886)
theorem valid6406 : node6406.valid ![2,3,14,0,0,0,0,0] ![5,3,14,2,2,1,1,1]=true := by decide +kernel
def node6407 : Tree := .branch 2 14 node6405 node6406
theorem valid6407 : node6407.valid ![2,3,10,0,0,0,0,0] ![5,3,14,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6405,valid6406⟩
def node6408 : Tree := (.bad r3883)
theorem valid6408 : node6408.valid ![2,3,10,3,0,0,0,0] ![5,3,14,3,2,1,1,1]=true := by decide +kernel
def node6409 : Tree := .branch 3 3 node6407 node6408
theorem valid6409 : node6409.valid ![2,3,10,0,0,0,0,0] ![5,3,14,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6407,valid6408⟩
def node6410 : Tree := (.bad r3880)
theorem valid6410 : node6410.valid ![2,3,10,0,0,2,0,0] ![5,3,14,3,2,2,1,1]=true := by decide +kernel
def node6411 : Tree := .branch 5 2 node6409 node6410
theorem valid6411 : node6411.valid ![2,3,10,0,0,0,0,0] ![5,3,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6409,valid6410⟩
def node6412 : Tree := .branch 0 2 node6402 node6411
theorem valid6412 : node6412.valid ![1,3,10,0,0,0,0,0] ![5,3,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6402,valid6411⟩
def node6413 : Tree := (.bad r1226)
theorem valid6413 : node6413.valid ![1,3,10,0,3,0,0,0] ![5,3,14,3,3,2,1,1]=true := by decide +kernel
def node6414 : Tree := .branch 4 3 node6412 node6413
theorem valid6414 : node6414.valid ![1,3,10,0,0,0,0,0] ![5,3,14,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6412,valid6413⟩
def node6415 : Tree := (.bad r1224)
theorem valid6415 : node6415.valid ![1,3,10,0,0,0,2,0] ![5,3,14,3,3,2,2,1]=true := by decide +kernel
def node6416 : Tree := .branch 6 2 node6414 node6415
theorem valid6416 : node6416.valid ![1,3,10,0,0,0,0,0] ![5,3,14,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6414,valid6415⟩
def node6417 : Tree := .branch 2 10 node6399 node6416
theorem valid6417 : node6417.valid ![1,3,9,0,0,0,0,0] ![5,3,14,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6399,valid6416⟩
def node6418 : Tree := (.bad r2824)
theorem valid6418 : node6418.valid ![1,3,9,4,0,0,0,0] ![5,3,14,4,3,2,2,1]=true := by decide +kernel
def node6419 : Tree := .branch 3 4 node6417 node6418
theorem valid6419 : node6419.valid ![1,3,9,0,0,0,0,0] ![5,3,14,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6417,valid6418⟩
def node6420 : Tree := .branch 0 1 node6390 node6419
theorem valid6420 : node6420.valid ![0,3,9,0,0,0,0,0] ![5,3,14,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6390,valid6419⟩
def node6421 : Tree := (.bad r825)
theorem valid6421 : node6421.valid ![0,3,9,0,0,3,0,0] ![5,3,14,4,3,3,2,1]=true := by decide +kernel
def node6422 : Tree := .branch 5 3 node6420 node6421
theorem valid6422 : node6422.valid ![0,3,9,0,0,0,0,0] ![5,3,14,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6420,valid6421⟩
def node6423 : Tree := (.bad r1018)
theorem valid6423 : node6423.valid ![0,3,9,0,0,0,0,2] ![5,3,14,4,3,3,2,2]=true := by decide +kernel
def node6424 : Tree := .branch 7 2 node6422 node6423
theorem valid6424 : node6424.valid ![0,3,9,0,0,0,0,0] ![5,3,14,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6422,valid6423⟩
def node6425 : Tree := .branch 2 9 node6379 node6424
theorem valid6425 : node6425.valid ![0,3,8,0,0,0,0,0] ![5,3,14,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6379,valid6424⟩
def node6426 : Tree := (.bad r1216)
theorem valid6426 : node6426.valid ![0,3,8,5,0,0,0,0] ![5,3,14,5,3,3,2,2]=true := by decide +kernel
def node6427 : Tree := .branch 3 5 node6425 node6426
theorem valid6427 : node6427.valid ![0,3,8,0,0,0,0,0] ![5,3,14,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6425,valid6426⟩
def node6428 : Tree := (.bad r1210)
theorem valid6428 : node6428.valid ![0,3,8,0,4,0,0,0] ![5,3,14,5,4,3,2,2]=true := by decide +kernel
def node6429 : Tree := .branch 4 4 node6427 node6428
theorem valid6429 : node6429.valid ![0,3,8,0,0,0,0,0] ![5,3,14,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6427,valid6428⟩
def node6430 : Tree := (.bad r815)
theorem valid6430 : node6430.valid ![0,3,8,0,0,0,3,0] ![5,3,14,5,4,3,3,2]=true := by decide +kernel
def node6431 : Tree := .branch 6 3 node6429 node6430
theorem valid6431 : node6431.valid ![0,3,8,0,0,0,0,0] ![5,3,14,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6429,valid6430⟩
def node6432 : Tree := .branch 2 8 node6358 node6431
theorem valid6432 : node6432.valid ![0,3,7,0,0,0,0,0] ![5,3,14,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6358,valid6431⟩
def node6433 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r570))) (.branch 7 1 (.branch 5 3 .skip (.bad r571)) (.bad r1398))) (.bad r1003)) (.bad r1201))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r1203))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r804)) (.bad r1192)) (.bad r1407))) (.bad r803)) (.bad r1004))) (.bad r1191)) (.bad r1399)))
theorem valid6433 : node6433.valid ![0,4,7,0,0,0,0,0] ![0,4,7,0,4,3,2,2]=true := by decide +kernel
def node6434 : Tree := (.branch 5 3 (.branch 4 4 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r806))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r807)) (.bad r1409))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r997)) (.bad r1196)) (.bad r1007))) (.bad r1195)) (.bad r1408))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r810)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1010)) (.bad r1411))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r999)) (.bad r1197)) (.bad r1410))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r813))) (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r1207))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r1000)) (.bad r1413))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1001)) (.bad r812)) (.bad r1206)) (.bad r1414))) (.bad r811)) (.bad r1412))) (.bad r1205)) (.bad r1009))) (.bad r808)) (.bad r1006))
theorem valid6434 : node6434.valid ![0,4,7,1,0,0,0,0] ![0,4,7,5,4,3,2,1]=true := by decide +kernel
def node6435 : Tree := (.bad r1204)
theorem valid6435 : node6435.valid ![0,4,7,1,0,0,0,2] ![0,4,7,5,4,3,2,2]=true := by decide +kernel
def node6436 : Tree := .branch 7 2 node6434 node6435
theorem valid6436 : node6436.valid ![0,4,7,1,0,0,0,0] ![0,4,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6434,valid6435⟩
def node6437 : Tree := .branch 3 1 node6433 node6436
theorem valid6437 : node6437.valid ![0,4,7,0,0,0,0,0] ![0,4,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6433,valid6436⟩
def node6438 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1202))) (.branch 7 1 (.branch 5 3 .skip (.bad r571)) (.bad r1398))) (.bad r1003)) (.bad r1201))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1192))) (.branch 5 1 (.branch 6 1 .skip (.bad r1005)) (.bad r1407))) (.bad r803)) (.bad r1004))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r575)) (.bad r804))) (.bad r1193)) (.bad r1203))) (.bad r1191)) (.bad r1399)))
theorem valid6438 : node6438.valid ![1,4,7,0,0,0,0,0] ![1,4,7,0,3,3,2,2]=true := by decide +kernel
def node6439 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r806))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r807)) (.bad r1409))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1196)) (.bad r1007)) (.bad r2893))) (.bad r1195)) (.bad r1408))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1412)) (.bad r1414)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1411)) (.bad r2896))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1207)) (.bad r1197)) (.bad r2895))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r810)) (.bad r1206))) (.bad r1413)) (.bad r1010)) (.bad r1410))) (.bad r1205)) (.bad r1009)) (.bad r2894))) (.bad r1006)) (.bad r1204))
theorem valid6439 : node6439.valid ![1,4,7,1,0,0,0,0] ![1,4,7,4,3,3,2,2]=true := by decide +kernel
def node6440 : Tree := .branch 3 1 node6438 node6439
theorem valid6440 : node6440.valid ![1,4,7,0,0,0,0,0] ![1,4,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6438,valid6439⟩
def node6441 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r3981))) (.bad r1003)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r1407)))) (.branch 4 2 (.branch 5 1 .skip (.bad r3984)) (.bad r3986))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1005)) (.bad r1203)) (.bad r3985))) (.bad r1399)) (.bad r3983)))
theorem valid6441 : node6441.valid ![2,4,7,0,0,0,0,0] ![2,4,7,0,3,2,2,2]=true := by decide +kernel
def node6442 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r3981))) (.bad r1003)) (.bad r1201))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r3981)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1202)) (.bad r5754))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r3981)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1202)) (.bad r5754)))) (.bad r5753))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5555))) (.branch 5 2 (.branch 0 5 .skip (.bad r6935)) (.bad r1004))) (.bad r1407))) (.branch 4 2 (.branch 5 1 .skip (.bad r3984)) (.bad r3986))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1005)) (.bad r5557))) (.bad r1203)) (.bad r3985))) (.bad r1399)) (.bad r3983)))
theorem valid6442 : node6442.valid ![3,4,7,0,0,0,0,0] ![5,4,7,0,3,2,2,2]=true := by decide +kernel
def node6443 : Tree := .branch 0 3 node6441 node6442
theorem valid6443 : node6443.valid ![2,4,7,0,0,0,0,0] ![5,4,7,0,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6441,valid6442⟩
def node6444 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1408)) (.bad r2893)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1008)) (.bad r3989))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1194)) (.bad r1007))) (.bad r1409)) (.bad r3987))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1412)) (.bad r1414)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1411)) (.bad r2896))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r1197)) (.bad r2895)) (.bad r3992))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1413)) (.bad r1010)) (.bad r1410)) (.bad r3991))) (.bad r2894)))
theorem valid6444 : node6444.valid ![2,4,7,1,0,0,0,0] ![2,4,7,4,2,2,1,1]=true := by decide +kernel
def node6445 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r6937)) (.bad r1408))) (.bad r2893))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1008)) (.bad r5561))) (.bad r3989))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5560))) (.branch 5 1 (.branch 0 5 .skip (.bad r6938)) (.bad r1007))) (.bad r1194)) (.bad r1409)) (.bad r3987))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 4 .skip (.bad r6942))) (.branch 3 3 (.branch 0 5 .skip (.bad r6940)) (.bad r2896))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r3992))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r1410)) (.bad r4748))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r1414)) (.bad r5755))) (.bad r1411)) (.bad r2895)) (.bad r3991))) (.bad r2894)) (.bad r4747)))
theorem valid6445 : node6445.valid ![3,4,7,1,0,0,0,0] ![5,4,7,4,2,2,1,1]=true := by decide +kernel
def node6446 : Tree := .branch 0 3 node6444 node6445
theorem valid6446 : node6446.valid ![2,4,7,1,0,0,0,0] ![5,4,7,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6444,valid6445⟩
def node6447 : Tree := (.bad r3990)
theorem valid6447 : node6447.valid ![2,4,7,1,3,0,0,0] ![5,4,7,4,3,2,1,1]=true := by decide +kernel
def node6448 : Tree := .branch 4 3 node6446 node6447
theorem valid6448 : node6448.valid ![2,4,7,1,0,0,0,0] ![5,4,7,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6446,valid6447⟩
def node6449 : Tree := (.bad r1204)
theorem valid6449 : node6449.valid ![2,4,7,1,0,0,0,2] ![5,4,7,4,3,2,1,2]=true := by decide +kernel
def node6450 : Tree := .branch 7 2 node6448 node6449
theorem valid6450 : node6450.valid ![2,4,7,1,0,0,0,0] ![5,4,7,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6448,valid6449⟩
def node6451 : Tree := (.bad r3988)
theorem valid6451 : node6451.valid ![2,4,7,1,0,0,2,0] ![5,4,7,4,3,2,2,2]=true := by decide +kernel
def node6452 : Tree := .branch 6 2 node6450 node6451
theorem valid6452 : node6452.valid ![2,4,7,1,0,0,0,0] ![5,4,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6450,valid6451⟩
def node6453 : Tree := .branch 3 1 node6443 node6452
theorem valid6453 : node6453.valid ![2,4,7,0,0,0,0,0] ![5,4,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6443,valid6452⟩
def node6454 : Tree := (.bad r3982)
theorem valid6454 : node6454.valid ![2,4,7,0,0,3,0,0] ![5,4,7,4,3,3,2,2]=true := by decide +kernel
def node6455 : Tree := .branch 5 3 node6453 node6454
theorem valid6455 : node6455.valid ![2,4,7,0,0,0,0,0] ![5,4,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6453,valid6454⟩
def node6456 : Tree := .branch 0 2 node6440 node6455
theorem valid6456 : node6456.valid ![1,4,7,0,0,0,0,0] ![5,4,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6440,valid6455⟩
def node6457 : Tree := (.bad r2897)
theorem valid6457 : node6457.valid ![1,4,7,5,0,0,0,0] ![5,4,7,5,3,3,2,2]=true := by decide +kernel
def node6458 : Tree := .branch 3 5 node6456 node6457
theorem valid6458 : node6458.valid ![1,4,7,0,0,0,0,0] ![5,4,7,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6456,valid6457⟩
def node6459 : Tree := (.bad r2892)
theorem valid6459 : node6459.valid ![1,4,7,0,4,0,0,0] ![5,4,7,5,4,3,2,2]=true := by decide +kernel
def node6460 : Tree := .branch 4 4 node6458 node6459
theorem valid6460 : node6460.valid ![1,4,7,0,0,0,0,0] ![5,4,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6458,valid6459⟩
def node6461 : Tree := .branch 0 1 node6437 node6460
theorem valid6461 : node6461.valid ![0,4,7,0,0,0,0,0] ![5,4,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6437,valid6460⟩
def node6462 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r816))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r1011))) (.bad r605)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r818)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1013)) (.bad r1417))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1005)) (.bad r1203)) (.bad r1416))) (.bad r817)) (.bad r1012)))
theorem valid6462 : node6462.valid ![0,4,8,0,0,0,0,0] ![0,4,8,0,3,2,2,2]=true := by decide +kernel
def node6463 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r1211)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1008)) (.bad r1419))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r615)) (.bad r1007))) (.bad r821)) (.bad r1014))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1214))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r1423))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r822)) (.bad r1424))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1215)) (.bad r823)) (.bad r1213)) (.bad r1421))) (.bad r1212)) (.bad r1422))) (.bad r1420)) (.bad r1204)) (.bad r1418))
theorem valid6463 : node6463.valid ![0,4,8,1,0,0,0,0] ![0,4,8,4,3,2,2,2]=true := by decide +kernel
def node6464 : Tree := .branch 3 1 node6462 node6463
theorem valid6464 : node6464.valid ![0,4,8,0,0,0,0,0] ![0,4,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6462,valid6463⟩
def node6465 : Tree := (.branch 3 1 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r826))) (.branch 5 1 (.branch 6 1 .skip (.bad r1218)) (.bad r1426))) (.bad r1012)) (.bad r1217))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r630)) (.bad r1013))) (.bad r827)) (.bad r1425))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1221)) (.bad r1223)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1220)) (.bad r1431))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1014)) (.bad r1429)) (.bad r1432))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1222)) (.bad r831)) (.bad r1219)) (.bad r1430))) (.bad r830)) (.bad r1428)))
theorem valid6465 : node6465.valid ![0,4,9,0,0,0,0,0] ![0,4,9,3,2,2,2,1]=true := by decide +kernel
def node6466 : Tree := (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1228)) (.bad r1439)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1436)) (.bad r1438))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1229)) (.bad r834)) (.bad r1437))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r1024)) (.bad r1227))) (.bad r1230)) (.bad r1225)) (.bad r1434))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 12 .skip (.branch 3 1 .skip (.branch 2 13 (.branch 3 2 .skip (.bad r1239)) (.bad r1446)))) (.branch 2 12 (.branch 3 1 .skip (.bad r1234)) (.bad r1237))) (.branch 2 12 (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r1235)) (.bad r1444))) (.branch 2 12 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r1030)) (.bad r1442)) (.bad r1445))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 13 .skip (.bad r1241)) (.bad r1031)) (.bad r1232)) (.bad r1233)) (.bad r1443))) (.bad r1441))) (.bad r1440)) (.bad r1224)) (.bad r1435))
theorem valid6466 : node6466.valid ![0,4,10,0,0,0,0,0] ![0,4,13,3,2,2,2,1]=true := by decide +kernel
def node6467 : Tree := .branch 2 10 node6465 node6466
theorem valid6467 : node6467.valid ![0,4,9,0,0,0,0,0] ![0,4,13,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6465,valid6466⟩
def node6468 : Tree := (.bad r1433)
theorem valid6468 : node6468.valid ![0,4,9,4,0,0,0,0] ![0,4,13,4,2,2,2,1]=true := by decide +kernel
def node6469 : Tree := .branch 3 4 node6467 node6468
theorem valid6469 : node6469.valid ![0,4,9,0,0,0,0,0] ![0,4,13,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6467,valid6468⟩
def node6470 : Tree := (.bad r1427)
theorem valid6470 : node6470.valid ![0,4,9,0,3,0,0,0] ![0,4,13,4,3,2,2,1]=true := by decide +kernel
def node6471 : Tree := .branch 4 3 node6469 node6470
theorem valid6471 : node6471.valid ![0,4,9,0,0,0,0,0] ![0,4,13,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6469,valid6470⟩
def node6472 : Tree := (.bad r1018)
theorem valid6472 : node6472.valid ![0,4,9,0,0,0,0,2] ![0,4,13,4,3,2,2,2]=true := by decide +kernel
def node6473 : Tree := .branch 7 2 node6471 node6472
theorem valid6473 : node6473.valid ![0,4,9,0,0,0,0,0] ![0,4,13,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6471,valid6472⟩
def node6474 : Tree := .branch 2 9 node6464 node6473
theorem valid6474 : node6474.valid ![0,4,8,0,0,0,0,0] ![0,4,13,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6464,valid6473⟩
def node6475 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r816))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r1011))) (.bad r605)) (.bad r1201))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1417))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r2899))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r1013)) (.bad r1416))) (.bad r817)) (.bad r1012)) (.bad r2898)))
theorem valid6475 : node6475.valid ![1,4,8,0,0,0,0,0] ![1,4,8,0,3,2,2,2]=true := by decide +kernel
def node6476 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r1211)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1419)) (.bad r2901))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r1014)) (.bad r2900))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1214))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r1423))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r822)) (.bad r1424))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r1213)) (.bad r1421)) (.bad r2902))) (.bad r1212)) (.bad r1422))) (.bad r1420)) (.bad r1204)) (.bad r1418))
theorem valid6476 : node6476.valid ![1,4,8,1,0,0,0,0] ![1,4,8,4,3,2,2,2]=true := by decide +kernel
def node6477 : Tree := .branch 3 1 node6475 node6476
theorem valid6477 : node6477.valid ![1,4,8,0,0,0,0,0] ![1,4,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6475,valid6476⟩
def node6478 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1011)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1202)) (.bad r3994))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1417))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r2899))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1013)) (.bad r1416)) (.bad r3995))) (.bad r1012)) (.bad r2898))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1422)) (.bad r2902)))) (.branch 3 2 (.branch 4 1 .skip (.bad r2901)) (.bad r3998))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1423)) (.bad r1014)) (.bad r3997))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1211)) (.bad r1421))) (.bad r1424)) (.bad r1419)) (.bad r2900))) (.bad r1420)) (.bad r1418)) (.bad r3996)))
theorem valid6478 : node6478.valid ![2,4,8,0,0,0,0,0] ![2,4,8,3,3,2,2,1]=true := by decide +kernel
def node6479 : Tree := (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1011)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1416))) (.branch 5 1 (.branch 6 1 .skip (.bad r2899)) (.bad r3995))) (.bad r1012)) (.bad r2898))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2898)) (.bad r3995)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1011)) (.bad r1416))) (.bad r2899))) (.branch 5 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r2899))) (.branch 6 1 (.branch 4 2 .skip (.bad r3995)) (.bad r6943))) (.bad r6944))) (.bad r5563))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5564))) (.branch 5 1 (.branch 0 5 .skip (.bad r6945)) (.bad r1013))) (.bad r1202)) (.bad r1417)) (.bad r3994)))
theorem valid6479 : node6479.valid ![3,4,8,0,0,0,0,0] ![5,4,8,0,2,2,2,1]=true := by decide +kernel

end
end Profile61

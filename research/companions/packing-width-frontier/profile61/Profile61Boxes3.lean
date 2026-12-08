import Profile61Boxes0
import Profile61Boxes1
import Profile61Boxes2
import Profile61Rows0
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows6
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node270 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r4010))) (.bad r45)) (.bad r4009))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r4010))) (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r1453))) (.bad r45)) (.bad r4009))))
theorem valid270 : node270.valid ![2,5,0,0,3,0,0,0] ![5,5,0,0,3,3,2,2]=true := by decide +kernel
def node271 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r4011))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r1245))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1456))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r1244)) (.bad r2912))) (.bad r57)) (.bad r1455))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r4011))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 7 .skip (.bad r5767))) (.bad r1245))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1456))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r1244)) (.bad r2912))) (.bad r57)) (.bad r1455)))) (.bad r1243)) (.bad r1454))
theorem valid271 : node271.valid ![2,5,0,0,4,0,0,0] ![5,5,0,0,7,3,2,2]=true := by decide +kernel
def node272 : Tree := .branch 4 4 node270 node271
theorem valid272 : node272.valid ![2,5,0,0,3,0,0,0] ![5,5,0,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid270,valid271⟩
def node273 : Tree := .branch 0 2 node269 node272
theorem valid273 : node273.valid ![1,5,0,0,3,0,0,0] ![5,5,0,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid269,valid272⟩
def node274 : Tree := (.bad r49)
theorem valid274 : node274.valid ![1,5,0,0,3,4,0,0] ![5,5,0,0,7,4,2,2]=true := by decide +kernel
def node275 : Tree := .branch 5 4 node273 node274
theorem valid275 : node275.valid ![1,5,0,0,3,0,0,0] ![5,5,0,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid273,valid274⟩
def node276 : Tree := (.bad r42)
theorem valid276 : node276.valid ![1,5,0,0,3,0,0,3] ![5,5,0,0,7,4,2,3]=true := by decide +kernel
def node277 : Tree := .branch 7 3 node275 node276
theorem valid277 : node277.valid ![1,5,0,0,3,0,0,0] ![5,5,0,0,7,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid275,valid276⟩
def node278 : Tree := (.bad r1452)
theorem valid278 : node278.valid ![1,5,0,0,3,0,3,0] ![5,5,0,0,7,4,3,3]=true := by decide +kernel
def node279 : Tree := .branch 6 3 node277 node278
theorem valid279 : node279.valid ![1,5,0,0,3,0,0,0] ![5,5,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid277,valid278⟩
def node280 : Tree := .branch 4 3 node268 node279
theorem valid280 : node280.valid ![1,5,0,0,2,0,0,0] ![5,5,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid268,valid279⟩
def node281 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r1451))) (.bad r1450))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1658)) (.bad r3056))) (.bad r45)) (.bad r1657))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r1455))) (.branch 5 1 (.branch 4 6 .skip (.bad r1245)) (.bad r3058))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r1244))) (.bad r1456)) (.bad r1659))) (.bad r1243)) (.bad r1454)) (.bad r3057))) (.bad r1452)))
theorem valid281 : node281.valid ![1,6,0,0,2,0,0,0] ![1,6,0,0,6,3,3,2]=true := by decide +kernel
def node282 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3183))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1450)) (.bad r1656)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r1451))) (.bad r37)) (.bad r3184))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1874)) (.bad r3183)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2455))) (.branch 6 2 (.branch 1 10 .skip (.bad r2457)) (.bad r1450))) (.bad r1656))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1451)) (.bad r3394))) (.bad r2060))) (.bad r3184))) (.bad r2059)))
theorem valid282 : node282.valid ![1,7,0,0,2,0,0,0] ![1,10,0,0,2,3,3,2]=true := by decide +kernel
def node283 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r1453)) (.bad r1658))) (.bad r1657))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1455)) (.bad r1878)))) (.branch 4 5 (.branch 5 1 .skip (.bad r3058)) (.bad r1877))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1456)) (.bad r1659)) (.bad r1876))) (.bad r1454)) (.bad r3057)))
theorem valid283 : node283.valid ![1,7,0,0,3,0,0,0] ![1,7,0,0,6,2,2,2]=true := by decide +kernel
def node284 : Tree := (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r2459)) (.bad r1657))) (.bad r2063))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r2458))) (.branch 6 1 (.branch 1 10 .skip (.bad r2460)) (.bad r1453))) (.bad r44)) (.bad r1658))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 6 .skip (.bad r2461))) (.bad r1877))) (.branch 4 5 (.branch 7 1 .skip (.bad r1659)) (.bad r3303))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 9 (.branch 4 6 .skip (.bad r1878)) (.bad r2283))) (.bad r2065)) (.bad r1876))) (.bad r2064)) (.bad r3302))) (.bad r2062))
theorem valid284 : node284.valid ![1,8,0,0,3,0,0,0] ![1,10,0,0,6,2,2,2]=true := by decide +kernel
def node285 : Tree := .branch 1 8 node283 node284
theorem valid285 : node285.valid ![1,7,0,0,3,0,0,0] ![1,10,0,0,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid283,valid284⟩
def node286 : Tree := (.bad r1452)
theorem valid286 : node286.valid ![1,7,0,0,3,0,3,0] ![1,10,0,0,6,2,3,2]=true := by decide +kernel
def node287 : Tree := .branch 6 3 node285 node286
theorem valid287 : node287.valid ![1,7,0,0,3,0,0,0] ![1,10,0,0,6,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid285,valid286⟩
def node288 : Tree := (.bad r1875)
theorem valid288 : node288.valid ![1,7,0,0,3,3,0,0] ![1,10,0,0,6,3,3,2]=true := by decide +kernel
def node289 : Tree := .branch 5 3 node287 node288
theorem valid289 : node289.valid ![1,7,0,0,3,0,0,0] ![1,10,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid287,valid288⟩
def node290 : Tree := .branch 4 3 node282 node289
theorem valid290 : node290.valid ![1,7,0,0,2,0,0,0] ![1,10,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid282,valid289⟩
def node291 : Tree := .branch 1 7 node281 node290
theorem valid291 : node291.valid ![1,6,0,0,2,0,0,0] ![1,10,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid281,valid290⟩
def node292 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r1451))) (.bad r1450))) (.bad r37))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 6 3 .skip (.bad r2059))) (.bad r3183))) (.bad r1874))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 9 .skip (.bad r3393)) (.bad r1450))) (.bad r1656))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 1 9 .skip (.branch 6 1 .skip (.bad r2060))) (.branch 6 1 (.branch 1 9 .skip (.bad r3394)) (.bad r39))) (.bad r36)) (.bad r1451))) (.bad r37)) (.bad r3184))))
theorem valid292 : node292.valid ![2,6,0,0,2,0,0,0] ![2,9,0,0,2,3,3,2]=true := by decide +kernel
def node293 : Tree := (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 1 7 .skip (.bad r3183))) (.branch 7 1 (.branch 0 5 (.branch 1 8 .skip (.bad r2059)) (.bad r7057)) (.bad r33)))) (.bad r4086)))
theorem valid293 : node293.valid ![3,6,0,0,2,0,0,0] ![5,8,0,0,2,0,3,2]=true := by decide +kernel
def node294 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r39))) (.branch 6 1 (.branch 7 1 .skip (.bad r1451)) (.bad r1656))) (.bad r38)) (.bad r1450))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1450)) (.bad r1656)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r1451))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1451))) (.branch 7 1 (.branch 5 3 .skip (.bad r1656)) (.bad r2060))) (.bad r5023))) (.bad r3184)))
theorem valid294 : node294.valid ![3,6,0,0,2,1,0,0] ![3,8,0,0,2,3,2,2]=true := by decide +kernel
def node295 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1450)) (.bad r1656)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r1451))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1656))) (.bad r6161))) (.bad r6160))) (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1450)) (.bad r1656)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1451)) (.bad r7058))) .skip)) (.bad r5975)) .skip)
theorem valid295 : node295.valid ![4,6,0,0,2,1,0,0] ![5,8,0,0,2,3,2,2]=true := by decide +kernel
def node296 : Tree := .branch 0 4 node294 node295
theorem valid296 : node296.valid ![3,6,0,0,2,1,0,0] ![5,8,0,0,2,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid294,valid295⟩
def node297 : Tree := (.bad r37)
theorem valid297 : node297.valid ![3,6,0,0,2,1,3,0] ![5,8,0,0,2,3,3,2]=true := by decide +kernel
def node298 : Tree := .branch 6 3 node296 node297
theorem valid298 : node298.valid ![3,6,0,0,2,1,0,0] ![5,8,0,0,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid296,valid297⟩
def node299 : Tree := .branch 5 1 node293 node298
theorem valid299 : node299.valid ![3,6,0,0,2,0,0,0] ![5,8,0,0,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid293,valid298⟩
def node300 : Tree := .skip
theorem valid300 : node300.valid ![3,9,0,0,2,0,0,0] ![5,9,0,0,2,3,3,2]=true := by decide +kernel
def node301 : Tree := .branch 1 9 node299 node300
theorem valid301 : node301.valid ![3,6,0,0,2,0,0,0] ![5,9,0,0,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid299,valid300⟩
def node302 : Tree := .branch 0 3 node292 node301
theorem valid302 : node302.valid ![2,6,0,0,2,0,0,0] ![5,9,0,0,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid292,valid301⟩
def node303 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r47))) (.branch 5 2 (.branch 7 1 .skip (.bad r1453)) (.bad r3056))) (.bad r45)) (.bad r1657))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1455)) (.bad r2912)))) (.branch 5 1 (.branch 4 6 .skip (.bad r1245)) (.bad r3058))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r1244))) (.bad r1456)) (.bad r1659))) (.bad r1243)) (.bad r1454)) (.bad r3057)))
theorem valid303 : node303.valid ![2,6,0,0,3,0,0,0] ![2,6,0,0,6,3,2,2]=true := by decide +kernel
def node304 : Tree := (.branch 5 3 (.branch 4 4 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1453))) (.branch 6 1 (.branch 7 1 .skip (.bad r1658)) (.bad r3056))) (.bad r45)) (.bad r1657))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1657)) (.bad r2063)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r1453))) (.bad r1658))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1658))) (.branch 7 1 (.branch 5 2 .skip (.bad r2063)) (.bad r3395))) (.bad r4287))) (.bad r2062))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1455)) (.bad r1878)))) (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 6 .skip (.bad r3396))) (.bad r4211))) (.bad r3302))) (.branch 4 5 (.branch 5 1 .skip (.bad r3058)) (.bad r1877))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 8 (.branch 4 6 .skip (.bad r1456)) (.bad r3303))) (.bad r1659)) (.bad r1876))) (.bad r1454)) (.bad r3057))) (.bad r1875))
theorem valid304 : node304.valid ![2,7,0,0,3,0,0,0] ![2,9,0,0,6,3,2,2]=true := by decide +kernel
def node305 : Tree := .branch 1 7 node303 node304
theorem valid305 : node305.valid ![2,6,0,0,3,0,0,0] ![2,9,0,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid303,valid304⟩
def node306 : Tree := (.branch 5 1 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r2062)) (.bad r43))) (.bad r44))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r43)) (.bad r7059))) (.bad r44))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1875)) (.bad r5976))) (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1658))) (.branch 5 2 (.branch 7 1 .skip (.bad r1453)) (.bad r3056))) (.bad r45)) (.bad r1657)))
theorem valid306 : node306.valid ![3,6,0,0,3,0,0,0] ![5,8,0,0,3,3,2,2]=true := by decide +kernel
def node307 : Tree := (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 6 (.branch 4 5 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3302))) (.branch 5 2 (.branch 1 8 .skip (.bad r4211)) (.bad r1455))) (.bad r2912))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 0 5 (.branch 4 6 .skip (.bad r2912)) (.bad r7060))) (.bad r5978))) .skip)) (.branch 5 1 (.branch 4 5 .skip (.branch 0 4 (.branch 1 7 (.branch 4 6 .skip (.bad r1245)) (.bad r1877)) (.bad r5979))) (.bad r3058))) (.branch 7 1 (.branch 4 6 (.branch 5 2 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1876)) (.bad r5977))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1244)) (.bad r4928)) (.bad r5980))) (.bad r54)) (.bad r1456)) (.bad r1659))) (.bad r1243)) (.bad r1454)) (.bad r3057))
theorem valid307 : node307.valid ![3,6,0,0,4,0,0,0] ![5,8,0,0,6,3,2,2]=true := by decide +kernel
def node308 : Tree := .branch 4 4 node306 node307
theorem valid308 : node308.valid ![3,6,0,0,3,0,0,0] ![5,8,0,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid306,valid307⟩
def node309 : Tree := .skip
theorem valid309 : node309.valid ![3,9,0,0,3,0,0,0] ![5,9,0,0,6,3,2,2]=true := by decide +kernel
def node310 : Tree := .branch 1 9 node308 node309
theorem valid310 : node310.valid ![3,6,0,0,3,0,0,0] ![5,9,0,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid308,valid309⟩
def node311 : Tree := .branch 0 3 node305 node310
theorem valid311 : node311.valid ![2,6,0,0,3,0,0,0] ![5,9,0,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid305,valid310⟩
def node312 : Tree := (.bad r1452)
theorem valid312 : node312.valid ![2,6,0,0,3,0,3,0] ![5,9,0,0,6,3,3,2]=true := by decide +kernel
def node313 : Tree := .branch 6 3 node311 node312
theorem valid313 : node313.valid ![2,6,0,0,3,0,0,0] ![5,9,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid311,valid312⟩
def node314 : Tree := .branch 4 3 node302 node313
theorem valid314 : node314.valid ![2,6,0,0,2,0,0,0] ![5,9,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid302,valid313⟩
def node315 : Tree := .skip
theorem valid315 : node315.valid ![2,10,0,0,2,0,0,0] ![5,10,0,0,6,3,3,2]=true := by decide +kernel
def node316 : Tree := .branch 1 10 node314 node315
theorem valid316 : node316.valid ![2,6,0,0,2,0,0,0] ![5,10,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid314,valid315⟩
def node317 : Tree := .branch 0 2 node291 node316
theorem valid317 : node317.valid ![1,6,0,0,2,0,0,0] ![5,10,0,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid291,valid316⟩
def node318 : Tree := (.bad r1660)
theorem valid318 : node318.valid ![1,6,0,0,7,0,0,0] ![5,10,0,0,7,3,3,2]=true := by decide +kernel
def node319 : Tree := .branch 4 7 node317 node318
theorem valid319 : node319.valid ![1,6,0,0,2,0,0,0] ![5,10,0,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid317,valid318⟩
def node320 : Tree := (.bad r3055)
theorem valid320 : node320.valid ![1,6,0,0,2,4,0,0] ![5,10,0,0,7,4,3,2]=true := by decide +kernel
def node321 : Tree := .branch 5 4 node319 node320
theorem valid321 : node321.valid ![1,6,0,0,2,0,0,0] ![5,10,0,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid319,valid320⟩
def node322 : Tree := (.bad r1655)
theorem valid322 : node322.valid ![1,6,0,0,2,0,0,3] ![5,10,0,0,7,4,3,3]=true := by decide +kernel
def node323 : Tree := .branch 7 3 node321 node322
theorem valid323 : node323.valid ![1,6,0,0,2,0,0,0] ![5,10,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid321,valid322⟩
def node324 : Tree := .branch 1 6 node280 node323
theorem valid324 : node324.valid ![1,5,0,0,2,0,0,0] ![5,10,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid280,valid323⟩
def node325 : Tree := .branch 0 1 node267 node324
theorem valid325 : node325.valid ![0,5,0,0,2,0,0,0] ![5,10,0,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid267,valid324⟩
def node326 : Tree := (.bad r41)
theorem valid326 : node326.valid ![0,5,0,0,2,5,0,0] ![5,10,0,0,7,5,3,3]=true := by decide +kernel
def node327 : Tree := .branch 5 5 node325 node326
theorem valid327 : node327.valid ![0,5,0,0,2,0,0,0] ![5,10,0,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid325,valid326⟩
def node328 : Tree := (.bad r34)
theorem valid328 : node328.valid ![0,5,0,0,2,0,4,0] ![5,10,0,0,7,5,4,3]=true := by decide +kernel
def node329 : Tree := .branch 6 4 node327 node328
theorem valid329 : node329.valid ![0,5,0,0,2,0,0,0] ![5,10,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid327,valid328⟩
def node330 : Tree := .branch 4 2 node248 node329
theorem valid330 : node330.valid ![0,5,0,0,1,0,0,0] ![5,10,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid248,valid329⟩
def node331 : Tree := .branch 1 5 node209 node330
theorem valid331 : node331.valid ![0,4,0,0,1,0,0,0] ![5,10,0,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid209,valid330⟩
def node332 : Tree := (.bad r32)
theorem valid332 : node332.valid ![0,4,0,0,1,6,0,0] ![5,10,0,0,7,6,4,3]=true := by decide +kernel
def node333 : Tree := .branch 5 6 node331 node332
theorem valid333 : node333.valid ![0,4,0,0,1,0,0,0] ![5,10,0,0,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid331,valid332⟩
def node334 : Tree := (.bad r21)
theorem valid334 : node334.valid ![0,4,0,0,1,0,0,4] ![5,10,0,0,7,6,4,4]=true := by decide +kernel
def node335 : Tree := .branch 7 4 node333 node334
theorem valid335 : node335.valid ![0,4,0,0,1,0,0,0] ![5,10,0,0,7,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid333,valid334⟩
def node336 : Tree := .branch 4 1 node188 node335
theorem valid336 : node336.valid ![0,4,0,0,0,0,0,0] ![5,10,0,0,7,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid188,valid335⟩
def node337 : Tree := .branch 1 4 node129 node336
theorem valid337 : node337.valid ![0,3,0,0,0,0,0,0] ![5,10,0,0,7,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid129,valid336⟩
def node338 : Tree := (.bad r1045)
theorem valid338 : node338.valid ![0,3,0,0,8,0,0,0] ![5,10,0,0,8,6,4,4]=true := by decide +kernel
def node339 : Tree := .branch 4 8 node337 node338
theorem valid339 : node339.valid ![0,3,0,0,0,0,0,0] ![5,10,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid337,valid338⟩
def node340 : Tree := .branch 1 3 node92 node339
theorem valid340 : node340.valid ![0,2,0,0,0,0,0,0] ![5,10,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid92,valid339⟩
def node341 : Tree := .branch 1 2 node55 node340
theorem valid341 : node341.valid ![0,1,0,0,0,0,0,0] ![5,10,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid55,valid340⟩
def node342 : Tree := .branch 1 1 node26 node341
theorem valid342 : node342.valid ![0,0,0,0,0,0,0,0] ![5,10,0,0,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid26,valid341⟩
def node343 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 5 3 .skip (.bad r71))) (.bad r69))) (.bad r70))) (.bad r68))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 7 1 .skip (.branch 6 2 (.branch 7 3 (.branch 5 4 .skip (.branch 5 5 (.branch 6 1 .skip (.bad r16)) (.bad r18))) (.bad r10)) (.bad r69))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 .skip (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71)))) (.bad r10)) (.bad r70)))) (.bad r68))))
theorem valid343 : node343.valid ![0,0,0,1,0,0,0,0] ![5,0,0,1,0,5,4,3]=true := by decide +kernel
def node344 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 3 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r77)) (.bad r30))) (.bad r76))) (.bad r24))) (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r78))) (.bad r24))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78)))) (.bad r24)))))
theorem valid344 : node344.valid ![0,0,0,1,1,0,0,0] ![5,0,0,1,1,4,3,3]=true := by decide +kernel
def node345 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 1 (.branch 4 7 .skip (.bad r64)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90))) (.bad r49)) (.bad r86)))
theorem valid345 : node345.valid ![0,0,0,1,2,0,0,0] ![0,0,0,1,7,4,3,2]=true := by decide +kernel
def node346 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83)))) (.bad r37))))
theorem valid346 : node346.valid ![1,0,0,1,2,0,0,0] ![5,0,0,1,2,4,3,2]=true := by decide +kernel
def node347 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r96))) (.branch 6 1 (.branch 4 7 .skip (.bad r64)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90)))
theorem valid347 : node347.valid ![1,0,0,1,3,0,0,0] ![1,0,0,1,7,3,2,2]=true := by decide +kernel
def node348 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r96))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94)))) (.bad r92)) (.bad r90)))
theorem valid348 : node348.valid ![2,0,0,1,3,0,0,0] ![5,0,0,1,7,3,2,2]=true := by decide +kernel
def node349 : Tree := .branch 0 2 node347 node348
theorem valid349 : node349.valid ![1,0,0,1,3,0,0,0] ![5,0,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid347,valid348⟩
def node350 : Tree := (.bad r49)
theorem valid350 : node350.valid ![1,0,0,1,3,4,0,0] ![5,0,0,1,7,4,2,2]=true := by decide +kernel
def node351 : Tree := .branch 5 4 node349 node350
theorem valid351 : node351.valid ![1,0,0,1,3,0,0,0] ![5,0,0,1,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid349,valid350⟩
def node352 : Tree := (.bad r86)
theorem valid352 : node352.valid ![1,0,0,1,3,0,3,0] ![5,0,0,1,7,4,3,2]=true := by decide +kernel
def node353 : Tree := .branch 6 3 node351 node352
theorem valid353 : node353.valid ![1,0,0,1,3,0,0,0] ![5,0,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid351,valid352⟩
def node354 : Tree := .branch 4 3 node346 node353
theorem valid354 : node354.valid ![1,0,0,1,2,0,0,0] ![5,0,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid346,valid353⟩
def node355 : Tree := .branch 0 1 node345 node354
theorem valid355 : node355.valid ![0,0,0,1,2,0,0,0] ![5,0,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid345,valid354⟩
def node356 : Tree := (.bad r81)
theorem valid356 : node356.valid ![0,0,0,1,2,0,0,3] ![5,0,0,1,7,4,3,3]=true := by decide +kernel
def node357 : Tree := .branch 7 3 node355 node356
theorem valid357 : node357.valid ![0,0,0,1,2,0,0,0] ![5,0,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid355,valid356⟩
def node358 : Tree := .branch 4 2 node344 node357
theorem valid358 : node358.valid ![0,0,0,1,1,0,0,0] ![5,0,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid344,valid357⟩
def node359 : Tree := (.bad r80)
theorem valid359 : node359.valid ![0,0,0,1,1,5,0,0] ![5,0,0,1,7,5,3,3]=true := by decide +kernel

end
end Profile61

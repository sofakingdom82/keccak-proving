import Profile60Boxes13
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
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
def node1260 : Tree := .branch 3 2 node1232 node1259
theorem valid1260 : node1260.valid ![0,3,2,1,0,0,0] ![5,3,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1232,valid1259⟩
def node1261 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r598))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r480)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r724))) (.bad r599))) (.bad r104)) (.bad r723))) (.bad r597)))
theorem valid1261 : node1261.valid ![0,4,2,1,0,0,0] ![0,4,2,1,5,4,3]=true := by decide +kernel
def node1262 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 2 (.branch 5 3 .skip (.bad r26)) (.bad r2234))) (.bad r102))) (.bad r722))))
theorem valid1262 : node1262.valid ![1,4,2,1,0,0,0] ![5,4,2,1,0,4,3]=true := by decide +kernel
def node1263 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r141)))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r480))) (.bad r1608))) (.bad r599)) (.bad r1607))) (.bad r104)) (.bad r723))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r480))) (.bad r1608))) (.bad r599)) (.bad r1607))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1608))) (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r480)) (.bad r3228))) (.bad r724))) (.bad r599)) (.bad r1607)))) (.bad r723))) (.bad r2235))) (.bad r597))
theorem valid1263 : node1263.valid ![1,4,2,1,1,0,0] ![5,4,2,1,5,4,3]=true := by decide +kernel
def node1264 : Tree := .branch 4 1 node1262 node1263
theorem valid1264 : node1264.valid ![1,4,2,1,0,0,0] ![5,4,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1262,valid1263⟩
def node1265 : Tree := .branch 0 1 node1261 node1264
theorem valid1265 : node1265.valid ![0,4,2,1,0,0,0] ![5,4,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1261,valid1264⟩
def node1266 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r838))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r840))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r724))) (.bad r599))) (.bad r723))) (.bad r597)) (.bad r839)))
theorem valid1266 : node1266.valid ![0,5,2,1,0,0,0] ![0,5,2,1,5,4,3]=true := by decide +kernel
def node1267 : Tree := (.branch 6 1 .skip (.branch 1 7 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r722))) (.bad r838))) (.branch 5 3 (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r722)) (.bad r838)))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r722)) (.bad r838)))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1412))) (.bad r1313))) (.bad r1312)))) (.bad r1055))))
theorem valid1267 : node1267.valid ![0,6,2,1,0,0,0] ![0,10,2,1,0,3,3]=true := by decide +kernel
def node1268 : Tree := (.branch 6 3 (.branch 1 7 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r947))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r598))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r935))) (.branch 4 4 (.branch 6 1 .skip (.bad r724)) (.bad r840))) (.bad r934))) (.bad r723)) (.bad r948))) (.branch 4 5 (.branch 1 8 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1056))) (.bad r947))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r840)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r598)) (.bad r724))) (.bad r935))) (.bad r723)) (.bad r948))) (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1414)) (.bad r1056))) (.bad r947))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r1315))) (.bad r1181))) (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r840)) (.bad r1314))) (.bad r1179))) (.bad r948)) (.bad r1180))) (.bad r1178))) (.bad r1068))) (.bad r839))
theorem valid1268 : node1268.valid ![0,6,2,1,1,0,0] ![0,10,2,1,5,3,3]=true := by decide +kernel
def node1269 : Tree := .branch 4 1 node1267 node1268
theorem valid1269 : node1269.valid ![0,6,2,1,0,0,0] ![0,10,2,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1267,valid1268⟩
def node1270 : Tree := (.bad r946)
theorem valid1270 : node1270.valid ![0,6,2,1,0,4,0] ![0,10,2,1,5,4,3]=true := by decide +kernel
def node1271 : Tree := .branch 5 4 node1269 node1270
theorem valid1271 : node1271.valid ![0,6,2,1,0,0,0] ![0,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1269,valid1270⟩
def node1272 : Tree := .branch 1 6 node1266 node1271
theorem valid1272 : node1272.valid ![0,5,2,1,0,0,0] ![0,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1266,valid1271⟩
def node1273 : Tree := (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r3352))) (.bad r1662))) (.bad r838))) (.bad r722)))
theorem valid1273 : node1273.valid ![1,5,2,1,0,0,0] ![5,5,2,1,0,4,3]=true := by decide +kernel
def node1274 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r144))) (.branch 4 4 (.branch 6 1 .skip (.bad r724)) (.bad r840))) (.bad r599)) (.bad r1607))) (.bad r723)))
theorem valid1274 : node1274.valid ![1,5,2,1,1,0,0] ![1,5,2,1,5,3,2]=true := by decide +kernel
def node1275 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r141)) (.bad r3353))) (.bad r1663)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1608))) (.branch 4 4 (.branch 6 1 .skip (.bad r724)) (.bad r840))) (.bad r599)) (.bad r1607))) (.branch 4 5 (.branch 0 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r724))) (.branch 5 1 (.branch 6 1 .skip (.bad r1608)) (.bad r840))) (.bad r599)) (.bad r1607))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1607)) (.bad r840)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1608)) (.bad r3356))) (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r840))) (.bad r4011))) (.bad r4010))) (.bad r3355))) (.bad r2712))) (.bad r723)))
theorem valid1275 : node1275.valid ![2,5,2,1,1,0,0] ![5,5,2,1,5,3,2]=true := by decide +kernel
def node1276 : Tree := .branch 0 2 node1274 node1275
theorem valid1276 : node1276.valid ![1,5,2,1,1,0,0] ![5,5,2,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1274,valid1275⟩
def node1277 : Tree := (.bad r597)
theorem valid1277 : node1277.valid ![1,5,2,1,1,4,0] ![5,5,2,1,5,4,2]=true := by decide +kernel
def node1278 : Tree := .branch 5 4 node1276 node1277
theorem valid1278 : node1278.valid ![1,5,2,1,1,0,0] ![5,5,2,1,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1276,valid1277⟩
def node1279 : Tree := (.bad r839)
theorem valid1279 : node1279.valid ![1,5,2,1,1,0,3] ![5,5,2,1,5,4,3]=true := by decide +kernel
def node1280 : Tree := .branch 6 3 node1278 node1279
theorem valid1280 : node1280.valid ![1,5,2,1,1,0,0] ![5,5,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1278,valid1279⟩
def node1281 : Tree := .branch 4 1 node1273 node1280
theorem valid1281 : node1281.valid ![1,5,2,1,0,0,0] ![5,5,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1273,valid1280⟩
def node1282 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r722))) (.bad r838))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r947))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r840)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r598)) (.bad r724))) (.bad r935))) (.bad r723)) (.bad r948))) (.bad r839)))
theorem valid1282 : node1282.valid ![1,6,2,1,0,0,0] ![1,6,2,1,4,3,3]=true := by decide +kernel
def node1283 : Tree := (.branch 4 1 (.branch 1 8 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r722)) (.bad r838))) (.bad r1055)))) (.branch 6 3 (.branch 5 1 .skip (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r838)) (.bad r1055)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r1413))) (.bad r1943))) (.bad r1313)))) (.bad r1891))) (.branch 5 3 (.branch 6 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1056)) (.bad r947)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r840)))) (.branch 5 1 (.branch 4 4 .skip (.bad r935)) (.bad r1819))) (.bad r948))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1414))) (.branch 6 2 (.branch 1 10 .skip (.bad r1415)) (.bad r1056))) (.bad r947))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 1 9 .skip (.bad r1315))) (.bad r1181))) (.branch 4 3 (.branch 6 1 .skip (.bad r1179)) (.bad r1892))) (.bad r948)) (.bad r1180)))) (.bad r839)) (.bad r1818)))
theorem valid1283 : node1283.valid ![1,7,2,1,0,0,0] ![1,10,2,1,4,3,3]=true := by decide +kernel
def node1284 : Tree := .branch 1 7 node1282 node1283
theorem valid1284 : node1284.valid ![1,6,2,1,0,0,0] ![1,10,2,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1282,valid1283⟩
def node1285 : Tree := (.branch 0 3 (.branch 6 1 .skip (.branch 5 3 (.branch 1 7 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r722)) (.bad r838)))) (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r722)) (.bad r838)))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1943))) (.bad r2420))) (.bad r1891)))) (.bad r1662))) (.branch 1 9 (.branch 5 1 (.branch 6 3 .skip (.branch 1 7 .skip (.bad r2825))) (.branch 6 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 8 .skip (.bad r2420)) (.bad r838))) (.bad r1662))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r838)) (.bad r4058))) (.bad r1662))) .skip)) (.bad r722))) .skip))
theorem valid1285 : node1285.valid ![2,6,2,1,0,0,0] ![5,9,2,1,0,3,3]=true := by decide +kernel
def node1286 : Tree := (.branch 1 7 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1663))) (.bad r947))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r840)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r598)) (.bad r724))) (.bad r935))) (.bad r723)) (.bad r948))) (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 9 .skip (.bad r1944)) (.bad r1056))) (.bad r947))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 4 4 .skip (.bad r1315))) (.bad r2373))) (.branch 6 1 (.branch 4 3 .skip (.branch 1 8 (.branch 4 4 .skip (.bad r840)) (.bad r1892))) (.bad r1819))) (.bad r948)) (.bad r2372))) (.bad r1818)))
theorem valid1286 : node1286.valid ![2,6,2,1,1,0,0] ![2,9,2,1,4,3,2]=true := by decide +kernel
def node1287 : Tree := (.branch 1 9 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 6 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1663))) (.bad r947))) (.branch 6 2 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r840)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 4 .skip (.bad r2421))) (.bad r2826))) (.bad r2372))) (.branch 1 8 (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3476))) (.bad r3474)) .skip)) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r935)) (.bad r2373)) (.bad r3475))) (.bad r2764))) (.bad r948))) (.bad r2763)) .skip)
theorem valid1287 : node1287.valid ![3,6,2,1,1,0,0] ![5,9,2,1,4,3,2]=true := by decide +kernel
def node1288 : Tree := .branch 0 3 node1286 node1287
theorem valid1288 : node1288.valid ![2,6,2,1,1,0,0] ![5,9,2,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1286,valid1287⟩
def node1289 : Tree := (.bad r839)
theorem valid1289 : node1289.valid ![2,6,2,1,1,0,3] ![5,9,2,1,4,3,3]=true := by decide +kernel
def node1290 : Tree := .branch 6 3 node1288 node1289
theorem valid1290 : node1290.valid ![2,6,2,1,1,0,0] ![5,9,2,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1288,valid1289⟩
def node1291 : Tree := .branch 4 1 node1285 node1290
theorem valid1291 : node1291.valid ![2,6,2,1,0,0,0] ![5,9,2,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1285,valid1290⟩
def node1292 : Tree := .skip
theorem valid1292 : node1292.valid ![2,10,2,1,0,0,0] ![5,10,2,1,4,3,3]=true := by decide +kernel
def node1293 : Tree := .branch 1 10 node1291 node1292
theorem valid1293 : node1293.valid ![2,6,2,1,0,0,0] ![5,10,2,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1291,valid1292⟩
def node1294 : Tree := .branch 0 2 node1284 node1293
theorem valid1294 : node1294.valid ![1,6,2,1,0,0,0] ![5,10,2,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1284,valid1293⟩
def node1295 : Tree := (.bad r1747)
theorem valid1295 : node1295.valid ![1,6,2,1,5,0,0] ![5,10,2,1,5,3,3]=true := by decide +kernel
def node1296 : Tree := .branch 4 5 node1294 node1295
theorem valid1296 : node1296.valid ![1,6,2,1,0,0,0] ![5,10,2,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1294,valid1295⟩
def node1297 : Tree := (.bad r946)
theorem valid1297 : node1297.valid ![1,6,2,1,0,4,0] ![5,10,2,1,5,4,3]=true := by decide +kernel
def node1298 : Tree := .branch 5 4 node1296 node1297
theorem valid1298 : node1298.valid ![1,6,2,1,0,0,0] ![5,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1296,valid1297⟩
def node1299 : Tree := .branch 1 6 node1281 node1298
theorem valid1299 : node1299.valid ![1,5,2,1,0,0,0] ![5,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1281,valid1298⟩
def node1300 : Tree := .branch 0 1 node1272 node1299
theorem valid1300 : node1300.valid ![0,5,2,1,0,0,0] ![5,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1272,valid1299⟩
def node1301 : Tree := .branch 1 5 node1265 node1300
theorem valid1301 : node1301.valid ![0,4,2,1,0,0,0] ![5,10,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1265,valid1300⟩
def node1302 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r726))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r482))) (.branch 4 4 (.branch 6 1 .skip (.bad r148)) (.bad r603))) (.bad r481))) (.bad r147)) (.bad r727))) (.bad r146)))
theorem valid1302 : node1302.valid ![0,4,2,2,0,0,0] ![0,4,2,2,5,3,3]=true := by decide +kernel
def node1303 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r726))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r481)) (.bad r603)))) (.branch 5 1 (.branch 4 4 .skip (.bad r482)) (.bad r1610))) (.bad r727))) (.bad r146)) (.bad r1609)))
theorem valid1303 : node1303.valid ![1,4,2,2,0,0,0] ![1,4,2,2,4,3,3]=true := by decide +kernel
def node1304 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r601)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r602))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r481)) (.bad r603)))) (.branch 5 1 (.branch 4 4 .skip (.bad r482)) (.bad r1610))) (.bad r727))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r481)) (.bad r3231))) (.bad r603))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r482)) (.bad r3232))) (.bad r1610))) (.bad r727)))) (.bad r146)) (.bad r1609)))
theorem valid1304 : node1304.valid ![2,4,2,2,0,0,0] ![5,4,2,2,4,3,3]=true := by decide +kernel
def node1305 : Tree := .branch 0 2 node1303 node1304
theorem valid1305 : node1305.valid ![1,4,2,2,0,0,0] ![5,4,2,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1303,valid1304⟩
def node1306 : Tree := (.bad r1557)
theorem valid1306 : node1306.valid ![1,4,2,2,5,0,0] ![5,4,2,2,5,3,3]=true := by decide +kernel
def node1307 : Tree := .branch 4 5 node1305 node1306
theorem valid1307 : node1307.valid ![1,4,2,2,0,0,0] ![5,4,2,2,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1305,valid1306⟩
def node1308 : Tree := .branch 0 1 node1302 node1307
theorem valid1308 : node1308.valid ![0,4,2,2,0,0,0] ![5,4,2,2,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1302,valid1307⟩
def node1309 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r152)) (.bad r484)) (.bad r606))) (.bad r605))) (.bad r483))) (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r730))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r608))) (.bad r486))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r488))) (.bad r732))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r594)) (.bad r490)) (.bad r715))) (.bad r610))) (.bad r714)) (.bad r609)) (.bad r731))) (.bad r607)))
theorem valid1309 : node1309.valid ![0,4,2,3,0,0,0] ![0,4,2,8,3,3,2]=true := by decide +kernel
def node1310 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1611))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r605))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r484))) (.bad r606))) (.bad r483)) (.bad r1612))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1611))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r605)) (.bad r1558)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r484))) (.bad r606))) (.bad r483)) (.bad r1612))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3234))) (.bad r1611))) (.bad r728))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r605)) (.bad r1558)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r484)) (.bad r3235))) (.bad r606))) (.bad r483)) (.bad r1612)))))
theorem valid1310 : node1310.valid ![1,4,2,3,0,0,0] ![5,4,2,3,3,3,2]=true := by decide +kernel
def node1311 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r156))) (.branch 4 2 (.branch 6 1 .skip (.bad r608)) (.bad r730))) (.bad r486)) (.bad r1559))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r488))) (.bad r732))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r594)) (.bad r490)) (.bad r715))) (.bad r610))) (.bad r714)) (.bad r609)) (.bad r731)))
theorem valid1311 : node1311.valid ![1,4,2,4,0,0,0] ![1,4,2,8,3,2,2]=true := by decide +kernel
def node1312 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1560))) (.branch 4 2 (.branch 6 1 .skip (.bad r608)) (.bad r730))) (.bad r486)) (.bad r1559))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r610)) (.bad r2236)))) (.branch 4 1 (.branch 3 7 .skip (.bad r716)) (.bad r732))) (.branch 6 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r488)) (.bad r715))) (.bad r611)) (.bad r1561))) (.bad r714)) (.bad r609)) (.bad r731)))
theorem valid1312 : node1312.valid ![2,4,2,4,0,0,0] ![2,4,2,7,3,2,2]=true := by decide +kernel
def node1313 : Tree := (.branch 4 3 (.branch 3 5 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r608))) (.branch 5 1 (.branch 6 1 .skip (.bad r1560)) (.bad r730))) (.bad r486)) (.bad r1559))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1559)) (.bad r730)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1560)) (.bad r3239))) (.branch 5 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r730))) (.bad r3946))) (.bad r3945))) (.bad r3238))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r610)) (.bad r3240))) (.bad r2236))) (.branch 3 6 (.branch 4 1 .skip (.bad r732)) (.bad r2677))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r611)) (.bad r3241))) (.bad r1561)) (.bad r2676))) (.bad r609)) (.bad r731))) (.bad r2675))
theorem valid1313 : node1313.valid ![3,4,2,4,0,0,0] ![5,4,2,7,3,2,2]=true := by decide +kernel
def node1314 : Tree := .branch 0 3 node1312 node1313
theorem valid1314 : node1314.valid ![2,4,2,4,0,0,0] ![5,4,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1312,valid1313⟩
def node1315 : Tree := (.bad r2237)
theorem valid1315 : node1315.valid ![2,4,2,8,0,0,0] ![5,4,2,8,3,2,2]=true := by decide +kernel
def node1316 : Tree := .branch 3 8 node1314 node1315
theorem valid1316 : node1316.valid ![2,4,2,4,0,0,0] ![5,4,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1314,valid1315⟩
def node1317 : Tree := .branch 0 2 node1311 node1316
theorem valid1317 : node1317.valid ![1,4,2,4,0,0,0] ![5,4,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1311,valid1316⟩
def node1318 : Tree := (.bad r607)
theorem valid1318 : node1318.valid ![1,4,2,4,0,3,0] ![5,4,2,8,3,3,2]=true := by decide +kernel
def node1319 : Tree := .branch 5 3 node1317 node1318
theorem valid1319 : node1319.valid ![1,4,2,4,0,0,0] ![5,4,2,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1317,valid1318⟩
def node1320 : Tree := .branch 3 4 node1310 node1319
theorem valid1320 : node1320.valid ![1,4,2,3,0,0,0] ![5,4,2,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1310,valid1319⟩
def node1321 : Tree := .branch 0 1 node1309 node1320
theorem valid1321 : node1321.valid ![0,4,2,3,0,0,0] ![5,4,2,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1309,valid1320⟩
def node1322 : Tree := (.bad r729)
theorem valid1322 : node1322.valid ![0,4,2,3,4,0,0] ![5,4,2,8,4,3,2]=true := by decide +kernel
def node1323 : Tree := .branch 4 4 node1321 node1322
theorem valid1323 : node1323.valid ![0,4,2,3,0,0,0] ![5,4,2,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1321,valid1322⟩
def node1324 : Tree := (.bad r370)
theorem valid1324 : node1324.valid ![0,4,2,3,5,0,0] ![5,4,2,8,5,3,2]=true := by decide +kernel
def node1325 : Tree := .branch 4 5 node1323 node1324
theorem valid1325 : node1325.valid ![0,4,2,3,0,0,0] ![5,4,2,8,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1323,valid1324⟩
def node1326 : Tree := (.bad r604)
theorem valid1326 : node1326.valid ![0,4,2,3,0,0,3] ![5,4,2,8,5,3,3]=true := by decide +kernel
def node1327 : Tree := .branch 6 3 node1325 node1326
theorem valid1327 : node1327.valid ![0,4,2,3,0,0,0] ![5,4,2,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1325,valid1326⟩
def node1328 : Tree := .branch 3 3 node1308 node1327
theorem valid1328 : node1328.valid ![0,4,2,2,0,0,0] ![5,4,2,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1308,valid1327⟩
def node1329 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r601)))) (.branch 6 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r602))) (.bad r726))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r603))) (.bad r842))) (.bad r727)) (.bad r841))) (.bad r146)))
theorem valid1329 : node1329.valid ![0,5,2,2,0,0,0] ![0,5,2,2,4,3,3]=true := by decide +kernel
def node1330 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r601))) (.bad r949))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r482))) (.branch 6 1 (.branch 4 4 .skip (.bad r603)) (.bad r937))) (.bad r727)) (.bad r841))) (.bad r146)) (.bad r936)))
theorem valid1330 : node1330.valid ![0,6,2,2,0,0,0] ![0,6,2,2,4,3,3]=true := by decide +kernel
def node1331 : Tree := (.branch 6 3 (.branch 4 4 (.branch 1 8 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r601)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r937))) (.branch 5 1 (.branch 6 1 .skip (.bad r842)) (.bad r1069))) (.bad r727)) (.bad r841))) (.bad r936))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r1182)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r1069)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r1417))) (.bad r1318))) (.bad r1316))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r842)) (.bad r1317))) (.bad r1185))) (.bad r1184))) (.bad r1183))) (.bad r1070)) (.bad r1057))
theorem valid1331 : node1331.valid ![0,7,2,2,0,0,0] ![0,10,2,2,4,3,3]=true := by decide +kernel
def node1332 : Tree := .branch 1 7 node1330 node1331
theorem valid1332 : node1332.valid ![0,6,2,2,0,0,0] ![0,10,2,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1330,valid1331⟩
def node1333 : Tree := .branch 1 6 node1329 node1332
theorem valid1333 : node1333.valid ![0,5,2,2,0,0,0] ![0,10,2,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1329,valid1332⟩
def node1334 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r601)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r603))) (.bad r842))) (.bad r727)) (.bad r841))) (.bad r1609))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r145)) (.bad r3357))) (.bad r601)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r482))) (.branch 6 1 (.branch 4 4 .skip (.bad r603)) (.bad r1610))) (.bad r727)) (.bad r841))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3360))) (.bad r842))) (.branch 4 3 (.branch 6 1 .skip (.bad r1610)) (.bad r2713))) (.bad r727)) (.bad r841)))) (.bad r1609))))
theorem valid1334 : node1334.valid ![1,5,2,2,0,0,0] ![5,5,2,2,4,3,2]=true := by decide +kernel
def node1335 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r601)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r842))) (.branch 4 3 (.branch 6 1 .skip (.bad r937)) (.bad r1748))) (.bad r727)) (.bad r841))) (.bad r936)))
theorem valid1335 : node1335.valid ![1,6,2,2,0,0,0] ![1,6,2,2,4,3,2]=true := by decide +kernel
def node1336 : Tree := (.branch 4 4 (.branch 1 8 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r949))) (.bad r1820))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r1069)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r726)) (.bad r937))) (.bad r842))) (.bad r936)) (.bad r1821))) (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1416)) (.bad r949))) (.bad r1182))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r1417))) (.bad r1894))) (.branch 6 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1069)) (.bad r1318))) (.bad r1185))) (.bad r1184)) (.bad r1893))) (.bad r1183))) (.bad r1070))
theorem valid1336 : node1336.valid ![1,7,2,2,0,0,0] ![1,10,2,2,4,3,2]=true := by decide +kernel
def node1337 : Tree := .branch 1 7 node1335 node1336
theorem valid1337 : node1337.valid ![1,6,2,2,0,0,0] ![1,10,2,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1335,valid1336⟩
def node1338 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r601)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r602)) (.bad r726)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r937))) (.branch 5 1 (.branch 6 1 .skip (.bad r842)) (.bad r1748))) (.bad r727)) (.bad r841))) (.bad r936))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r1820)))) (.branch 6 2 (.branch 6 1 (.branch 1 8 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r1069)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r1945))) (.bad r2422))) (.bad r1893))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r842)) (.bad r1894))) (.bad r2375))) (.bad r1821))) (.bad r2374)))
theorem valid1338 : node1338.valid ![2,6,2,2,0,0,0] ![2,9,2,2,3,3,2]=true := by decide +kernel
def node1339 : Tree := (.branch 1 9 (.branch 4 1 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2374)) (.bad r3477))) (.bad r2765))) (.bad r949))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r1893))) (.branch 5 2 (.branch 1 8 .skip (.bad r2422)) (.bad r841))) (.bad r1748))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 2 .skip (.branch 1 7 (.branch 4 3 .skip (.bad r1748)) (.bad r3570))) (.bad r3479))) .skip)) (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2375)) (.bad r3478))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r937)) (.bad r2828)) (.bad r3480))) (.bad r726)) (.bad r842))) (.bad r936)) (.bad r2766))) .skip)
theorem valid1339 : node1339.valid ![3,6,2,2,0,0,0] ![5,9,2,2,3,3,2]=true := by decide +kernel
def node1340 : Tree := .branch 0 3 node1338 node1339
theorem valid1340 : node1340.valid ![2,6,2,2,0,0,0] ![5,9,2,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1338,valid1339⟩
def node1341 : Tree := (.bad r2331)
theorem valid1341 : node1341.valid ![2,6,2,2,4,0,0] ![5,9,2,2,4,3,2]=true := by decide +kernel
def node1342 : Tree := .branch 4 4 node1340 node1341
theorem valid1342 : node1342.valid ![2,6,2,2,0,0,0] ![5,9,2,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1340,valid1341⟩
def node1343 : Tree := .skip
theorem valid1343 : node1343.valid ![2,10,2,2,0,0,0] ![5,10,2,2,4,3,2]=true := by decide +kernel
def node1344 : Tree := .branch 1 10 node1342 node1343
theorem valid1344 : node1344.valid ![2,6,2,2,0,0,0] ![5,10,2,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1342,valid1343⟩
def node1345 : Tree := .branch 0 2 node1337 node1344
theorem valid1345 : node1345.valid ![1,6,2,2,0,0,0] ![5,10,2,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1337,valid1344⟩
def node1346 : Tree := .branch 1 6 node1334 node1345
theorem valid1346 : node1346.valid ![1,5,2,2,0,0,0] ![5,10,2,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1334,valid1345⟩
def node1347 : Tree := (.bad r1664)
theorem valid1347 : node1347.valid ![1,5,2,2,0,0,3] ![5,10,2,2,4,3,3]=true := by decide +kernel
def node1348 : Tree := .branch 6 3 node1346 node1347
theorem valid1348 : node1348.valid ![1,5,2,2,0,0,0] ![5,10,2,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1346,valid1347⟩
def node1349 : Tree := .branch 0 1 node1333 node1348
theorem valid1349 : node1349.valid ![0,5,2,2,0,0,0] ![5,10,2,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1333,valid1348⟩

end
end Profile60

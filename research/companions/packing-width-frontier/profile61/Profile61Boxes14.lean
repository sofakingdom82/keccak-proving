import Profile61Boxes11
import Profile61Boxes12
import Profile61Boxes13
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1260 : Tree := (.bad r2653)
theorem valid1260 : node1260.valid ![1,4,0,11,0,0,0,0] ![5,4,0,11,2,2,1,1]=true := by decide +kernel
def node1261 : Tree := .branch 3 11 node1259 node1260
theorem valid1261 : node1261.valid ![1,4,0,6,0,0,0,0] ![5,4,0,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1259,valid1260⟩
def node1262 : Tree := (.bad r2839)
theorem valid1262 : node1262.valid ![1,4,0,6,0,0,2,0] ![5,4,0,11,2,2,2,1]=true := by decide +kernel
def node1263 : Tree := .branch 6 2 node1261 node1262
theorem valid1263 : node1263.valid ![1,4,0,6,0,0,0,0] ![5,4,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1261,valid1262⟩
def node1264 : Tree := .branch 0 1 node1252 node1263
theorem valid1264 : node1264.valid ![0,4,0,6,0,0,0,0] ![5,4,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1252,valid1263⟩
def node1265 : Tree := (.bad r1273)
theorem valid1265 : node1265.valid ![0,4,0,6,3,0,0,0] ![5,4,0,11,3,2,2,1]=true := by decide +kernel
def node1266 : Tree := .branch 4 3 node1264 node1265
theorem valid1266 : node1266.valid ![0,4,0,6,0,0,0,0] ![5,4,0,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1264,valid1265⟩
def node1267 : Tree := (.bad r696)
theorem valid1267 : node1267.valid ![0,4,0,6,4,0,0,0] ![5,4,0,11,4,2,2,1]=true := by decide +kernel
def node1268 : Tree := .branch 4 4 node1266 node1267
theorem valid1268 : node1268.valid ![0,4,0,6,0,0,0,0] ![5,4,0,11,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1266,valid1267⟩
def node1269 : Tree := (.bad r871)
theorem valid1269 : node1269.valid ![0,4,0,6,0,3,0,0] ![5,4,0,11,4,3,2,1]=true := by decide +kernel
def node1270 : Tree := .branch 5 3 node1268 node1269
theorem valid1270 : node1270.valid ![0,4,0,6,0,0,0,0] ![5,4,0,11,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1268,valid1269⟩
def node1271 : Tree := (.bad r1061)
theorem valid1271 : node1271.valid ![0,4,0,6,0,0,0,2] ![5,4,0,11,4,3,2,2]=true := by decide +kernel
def node1272 : Tree := .branch 7 2 node1270 node1271
theorem valid1272 : node1272.valid ![0,4,0,6,0,0,0,0] ![5,4,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1270,valid1271⟩
def node1273 : Tree := .branch 3 6 node1251 node1272
theorem valid1273 : node1273.valid ![0,4,0,5,0,0,0,0] ![5,4,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1251,valid1272⟩
def node1274 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1058))) (.branch 5 2 (.branch 7 1 .skip (.bad r164)) (.bad r1269))) (.bad r163)) (.bad r1057))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r171)) (.bad r1060))) (.bad r1271))) (.bad r166)) (.bad r1270)) (.bad r1484)))
theorem valid1274 : node1274.valid ![0,5,0,5,0,0,0,0] ![0,5,0,5,3,3,2,2]=true := by decide +kernel
def node1275 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1687))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r164))) (.branch 6 1 (.branch 7 1 .skip (.bad r1058)) (.bad r1269))) (.bad r163)) (.bad r1057))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1690))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1060)) (.bad r1271)) (.bad r1689))) (.bad r166)) (.bad r1270)) (.bad r1484)))
theorem valid1275 : node1275.valid ![0,6,0,5,0,0,0,0] ![0,6,0,5,3,2,2,2]=true := by decide +kernel
def node1276 : Tree := (.branch 7 2 (.branch 4 3 (.branch 1 8 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1689))) (.branch 5 1 (.branch 6 1 .skip (.bad r1485)) (.bad r1907))) (.bad r1270)) (.bad r1484))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1058)) (.bad r1271))) (.bad r1690)) (.bad r1687))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1907)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2490))) (.bad r2314))) (.bad r2312))) (.branch 4 1 (.branch 5 1 .skip (.bad r2095)) (.bad r2097))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1485)) (.bad r2313))) (.bad r1687)) (.bad r2096))) (.bad r2094))) (.bad r1908)) (.bad r1906))
theorem valid1276 : node1276.valid ![0,7,0,5,0,0,0,0] ![0,10,0,5,3,2,2,2]=true := by decide +kernel
def node1277 : Tree := .branch 1 7 node1275 node1276
theorem valid1277 : node1277.valid ![0,6,0,5,0,0,0,0] ![0,10,0,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1275,valid1276⟩
def node1278 : Tree := (.bad r1688)
theorem valid1278 : node1278.valid ![0,6,0,5,0,3,0,0] ![0,10,0,5,3,3,2,2]=true := by decide +kernel
def node1279 : Tree := .branch 5 3 node1277 node1278
theorem valid1279 : node1279.valid ![0,6,0,5,0,0,0,0] ![0,10,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1277,valid1278⟩
def node1280 : Tree := .branch 1 6 node1274 node1279
theorem valid1280 : node1280.valid ![0,5,0,5,0,0,0,0] ![0,10,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1274,valid1279⟩
def node1281 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r1058))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1060)) (.bad r1271)) (.bad r2837))) (.bad r1270)) (.bad r1484)))
theorem valid1281 : node1281.valid ![1,5,0,5,0,0,0,0] ![1,5,0,5,3,2,2,1]=true := by decide +kernel
def node1282 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r1058))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2838))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1060)) (.bad r1271)) (.bad r2837))) (.bad r1270)) (.bad r1484))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164)) (.bad r5796))) (.bad r1058))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5799))) (.bad r2838))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1271)) (.bad r2837)) (.bad r4768))) (.bad r1270)) (.bad r1484))))
theorem valid1282 : node1282.valid ![2,5,0,5,0,0,0,0] ![5,5,0,5,3,2,2,1]=true := by decide +kernel
def node1283 : Tree := .branch 0 2 node1281 node1282
theorem valid1283 : node1283.valid ![1,5,0,5,0,0,0,0] ![5,5,0,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1281,valid1282⟩
def node1284 : Tree := (.branch 1 7 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1058)) (.bad r1687))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1690))) (.branch 4 2 (.branch 7 1 .skip (.bad r1059)) (.bad r1485))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1271)) (.bad r1689)) (.bad r3072))) (.bad r1270)) (.bad r1484))) (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1907)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1690)) (.bad r3198))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1269)) (.bad r1689))) (.bad r1485)) (.bad r1687))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2490))) (.bad r2097))) (.branch 4 1 (.branch 7 1 .skip (.bad r1687)) (.bad r3318))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1907)) (.bad r2314))) (.bad r2095)) (.bad r2096))) (.bad r3317))) (.bad r1908)) (.bad r3197)))
theorem valid1284 : node1284.valid ![1,6,0,5,0,0,0,0] ![1,10,0,5,3,2,2,1]=true := by decide +kernel
def node1285 : Tree := (.branch 1 7 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1689))) (.branch 5 1 (.branch 6 1 .skip (.bad r1485)) (.bad r3072))) (.bad r1270)) (.bad r1484))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1058)) (.bad r1271))) (.bad r1690)) (.bad r1687))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1907)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r3412))) (.bad r4222))) (.bad r3317))) (.branch 4 1 (.branch 5 1 .skip (.bad r3198)) (.bad r4153))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1485)) (.bad r3318))) (.bad r1687)) (.bad r4152))) (.bad r3197)))
theorem valid1285 : node1285.valid ![2,6,0,5,0,0,0,0] ![2,9,0,5,2,2,2,1]=true := by decide +kernel
def node1286 : Tree := (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3317))) (.branch 5 2 (.branch 1 8 .skip (.bad r4222)) (.bad r1484))) (.bad r3072))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 1 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r3072)) (.bad r6196))) (.bad r6015))) .skip)) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1690)) (.bad r4153)) (.bad r6016))) (.bad r4846))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4152)) (.bad r6014))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1689)) (.bad r4943)) (.bad r6017))) (.bad r1269)) (.bad r1485)) (.bad r1687))) .skip) (.bad r4845))
theorem valid1286 : node1286.valid ![3,6,0,5,0,0,0,0] ![5,9,0,5,2,2,2,1]=true := by decide +kernel
def node1287 : Tree := .branch 0 3 node1285 node1286
theorem valid1287 : node1287.valid ![2,6,0,5,0,0,0,0] ![5,9,0,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1285,valid1286⟩
def node1288 : Tree := .skip
theorem valid1288 : node1288.valid ![2,10,0,5,0,0,0,0] ![5,10,0,5,2,2,2,1]=true := by decide +kernel
def node1289 : Tree := .branch 1 10 node1287 node1288
theorem valid1289 : node1289.valid ![2,6,0,5,0,0,0,0] ![5,10,0,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1287,valid1288⟩
def node1290 : Tree := (.bad r4090)
theorem valid1290 : node1290.valid ![2,6,0,5,3,0,0,0] ![5,10,0,5,3,2,2,1]=true := by decide +kernel
def node1291 : Tree := .branch 4 3 node1289 node1290
theorem valid1291 : node1291.valid ![2,6,0,5,0,0,0,0] ![5,10,0,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1289,valid1290⟩
def node1292 : Tree := .branch 0 2 node1284 node1291
theorem valid1292 : node1292.valid ![1,6,0,5,0,0,0,0] ![5,10,0,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1284,valid1291⟩
def node1293 : Tree := .branch 1 6 node1283 node1292
theorem valid1293 : node1293.valid ![1,5,0,5,0,0,0,0] ![5,10,0,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1283,valid1292⟩
def node1294 : Tree := (.bad r2836)
theorem valid1294 : node1294.valid ![1,5,0,5,0,3,0,0] ![5,10,0,5,3,3,2,1]=true := by decide +kernel
def node1295 : Tree := .branch 5 3 node1293 node1294
theorem valid1295 : node1295.valid ![1,5,0,5,0,0,0,0] ![5,10,0,5,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1293,valid1294⟩
def node1296 : Tree := (.bad r2925)
theorem valid1296 : node1296.valid ![1,5,0,5,0,0,0,2] ![5,10,0,5,3,3,2,2]=true := by decide +kernel
def node1297 : Tree := .branch 7 2 node1295 node1296
theorem valid1297 : node1297.valid ![1,5,0,5,0,0,0,0] ![5,10,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1295,valid1296⟩
def node1298 : Tree := .branch 0 1 node1280 node1297
theorem valid1298 : node1298.valid ![0,5,0,5,0,0,0,0] ![5,10,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1280,valid1297⟩
def node1299 : Tree := (.branch 3 7 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1487))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r872))) (.branch 5 1 (.branch 6 1 .skip (.bad r1063)) (.bad r1489))) (.bad r179)) (.bad r1062))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r1272)) (.bad r1488))) (.branch 5 2 (.branch 6 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1065))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r1491))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064)) (.bad r1274))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 3 9 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r877))) (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 3 11 (.row 13) (.row 14))) (.bad r1277)) (.bad r1066))) (.bad r1276)) (.bad r1492)) (.bad r1275))) (.bad r874)) (.bad r1490)))
theorem valid1299 : node1299.valid ![0,5,0,6,0,0,0,0] ![0,5,0,11,2,2,2,1]=true := by decide +kernel
def node1300 : Tree := (.branch 1 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1062)) (.bad r1489)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1692)) (.bad r1488))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1063)) (.bad r1272)) (.bad r1487))) (.branch 5 2 (.branch 1 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1488))) (.branch 4 1 (.branch 7 1 .skip (.bad r1272)) (.bad r1910))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1692)) (.bad r1487)) (.bad r1911))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2315))) (.branch 1 9 (.branch 7 1 .skip (.bad r1272)) (.bad r2316))) (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.bad r2491)) (.bad r1692)) (.bad r1487))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1488)) (.bad r1910)) (.bad r1911))) (.bad r2098))) (.bad r1909)))
theorem valid1300 : node1300.valid ![0,6,0,6,0,0,0,0] ![0,10,0,6,2,2,1,1]=true := by decide +kernel
def node1301 : Tree := (.branch 4 2 (.branch 5 2 (.branch 1 7 (.branch 3 8 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r185))) (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1065)) (.bad r1491)) (.bad r1274))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.branch 3 11 (.row 18) (.row 19))) (.bad r1492)) (.bad r1275)) (.bad r1694)) (.bad r1695))) (.branch 3 9 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 3 8 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r1274))) (.branch 4 1 (.branch 5 1 .skip (.bad r1694)) (.bad r1695))) (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 1 9 .skip (.bad r2317))) (.bad r2099)) (.bad r2100))) (.bad r1912)) (.bad r1913)) (.bad r1914))) (.bad r1490)) (.bad r1693))
theorem valid1301 : node1301.valid ![0,6,0,7,0,0,0,0] ![0,10,0,11,2,2,1,1]=true := by decide +kernel
def node1302 : Tree := .branch 3 7 node1300 node1301
theorem valid1302 : node1302.valid ![0,6,0,6,0,0,0,0] ![0,10,0,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1300,valid1301⟩
def node1303 : Tree := (.bad r1691)
theorem valid1303 : node1303.valid ![0,6,0,6,0,0,2,0] ![0,10,0,11,2,2,2,1]=true := by decide +kernel
def node1304 : Tree := .branch 6 2 node1302 node1303
theorem valid1304 : node1304.valid ![0,6,0,6,0,0,0,0] ![0,10,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1302,valid1303⟩
def node1305 : Tree := .branch 1 6 node1299 node1304
theorem valid1305 : node1305.valid ![0,5,0,6,0,0,0,0] ![0,10,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1299,valid1304⟩
def node1306 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1062)) (.bad r1489)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2840)) (.bad r1488))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1063)) (.bad r1272)) (.bad r1487))) (.branch 4 2 (.branch 5 2 (.branch 3 8 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r185))) (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1065)) (.bad r1491)) (.bad r1274))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 4 1 (.branch 3 10 .skip (.row 23)) (.bad r1066))) (.bad r1492)) (.bad r1275)) (.bad r2927))) (.bad r1490)) (.bad r2926)))
theorem valid1306 : node1306.valid ![1,5,0,6,0,0,0,0] ![1,5,0,10,2,2,1,1]=true := by decide +kernel
def node1307 : Tree := (.branch 3 10 (.branch 0 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1062)) (.bad r1489)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2840)) (.bad r1488))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1063)) (.bad r1272)) (.bad r1487))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r1492))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r1275))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064)) (.bad r2927))) (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1065)) (.bad r1491)) (.bad r1274)) (.bad r4023))) (.bad r1490)) (.bad r2926))) (.branch 5 2 (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r2926)) (.bad r4023)))) (.branch 3 7 (.branch 4 1 .skip (.bad r1488)) (.bad r4771))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r1275)) (.bad r5802))) (.bad r1272)) (.bad r4770))) (.branch 6 1 (.branch 7 1 (.branch 3 8 (.branch 4 1 .skip (.branch 0 4 (.branch 3 7 (.branch 4 2 .skip (.bad r1489)) (.bad r1274)) (.bad r5800))) (.bad r2927)) (.bad r2840)) (.bad r1487))) (.bad r4772)) (.bad r4769))) (.bad r3903))
theorem valid1307 : node1307.valid ![2,5,0,6,0,0,0,0] ![5,5,0,10,2,2,1,1]=true := by decide +kernel
def node1308 : Tree := .branch 0 2 node1306 node1307
theorem valid1308 : node1308.valid ![1,5,0,6,0,0,0,0] ![5,5,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1306,valid1307⟩
def node1309 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1693)) (.bad r1695)))) (.branch 3 7 (.branch 4 1 .skip (.bad r1488)) (.bad r3075))) (.branch 4 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1275)) (.bad r1272)) (.bad r3074))) (.branch 6 1 (.branch 7 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1489)) (.bad r1274))) (.bad r1694)) (.bad r1692)) (.bad r1487))) (.branch 4 2 (.branch 1 8 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r1912))) (.branch 3 7 (.branch 7 1 .skip (.bad r1272)) (.bad r1913))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r1692)) (.bad r1487)) (.bad r3200))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1695)) (.bad r1488)) (.bad r1910)) (.bad r1911))) (.branch 7 1 (.branch 3 8 (.branch 3 7 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2316))) (.branch 1 9 (.branch 6 1 .skip (.bad r1487)) (.bad r3413))) (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.bad r2492)) (.bad r1910)) (.bad r1911))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r1913)) (.bad r2099)) (.bad r2100))) (.bad r3320)) (.bad r3319))) (.bad r3199)))
theorem valid1309 : node1309.valid ![1,6,0,6,0,0,0,0] ![1,10,0,8,2,1,1,1]=true := by decide +kernel
def node1310 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1693)) (.bad r1695)))) (.branch 3 7 (.branch 4 1 .skip (.bad r1488)) (.bad r3075))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r1272)) (.bad r3074)) (.bad r4092))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1694)) (.bad r1692)) (.bad r1487)) (.bad r4091))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 1 8 .skip (.bad r3320))) (.branch 1 8 (.branch 3 7 .skip (.bad r1912)) (.bad r3319))) (.branch 1 8 (.branch 3 7 (.branch 7 1 .skip (.bad r1272)) (.bad r1913)) (.bad r4223))) (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 1 9 .skip (.bad r3413)) (.bad r1692)) (.bad r1487)) (.bad r3200))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1488)) (.bad r1910)) (.bad r1911)) (.bad r4154))) (.bad r3199)))
theorem valid1310 : node1310.valid ![2,6,0,6,0,0,0,0] ![2,9,0,8,2,1,1,1]=true := by decide +kernel
def node1311 : Tree := (.branch 4 2 (.branch 1 9 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 1 7 .skip (.bad r4945))) (.branch 0 4 (.branch 1 7 (.branch 3 7 .skip (.bad r3075)) (.bad r4944)) (.bad r6018))) (.branch 3 7 (.branch 7 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4223)) (.bad r6197))) (.bad r1272)) (.bad r4092))) (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 1 8 .skip (.bad r5043)) (.bad r1692)) (.bad r1487)) (.bad r4848))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 (.branch 3 7 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4154)) (.bad r6019))) (.bad r1695)) (.bad r1488)) (.bad r3074)) (.bad r4091))) .skip) (.bad r4847))
theorem valid1311 : node1311.valid ![3,6,0,6,0,0,0,0] ![5,9,0,8,2,1,1,1]=true := by decide +kernel
def node1312 : Tree := .branch 0 3 node1310 node1311
theorem valid1312 : node1312.valid ![2,6,0,6,0,0,0,0] ![5,9,0,8,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1310,valid1311⟩
def node1313 : Tree := .skip
theorem valid1313 : node1313.valid ![2,10,0,6,0,0,0,0] ![5,10,0,8,2,1,1,1]=true := by decide +kernel
def node1314 : Tree := .branch 1 10 node1312 node1313
theorem valid1314 : node1314.valid ![2,6,0,6,0,0,0,0] ![5,10,0,8,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1312,valid1313⟩
def node1315 : Tree := .branch 0 2 node1309 node1314
theorem valid1315 : node1315.valid ![1,6,0,6,0,0,0,0] ![5,10,0,8,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1309,valid1314⟩
def node1316 : Tree := (.bad r3076)
theorem valid1316 : node1316.valid ![1,6,0,9,0,0,0,0] ![5,10,0,9,2,1,1,1]=true := by decide +kernel
def node1317 : Tree := .branch 3 9 node1315 node1316
theorem valid1317 : node1317.valid ![1,6,0,6,0,0,0,0] ![5,10,0,9,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1315,valid1316⟩
def node1318 : Tree := (.bad r3076)
theorem valid1318 : node1318.valid ![1,6,0,10,0,0,0,0] ![5,10,0,10,2,1,1,1]=true := by decide +kernel
def node1319 : Tree := .branch 3 10 node1317 node1318
theorem valid1319 : node1319.valid ![1,6,0,6,0,0,0,0] ![5,10,0,10,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1317,valid1318⟩
def node1320 : Tree := (.bad r3073)
theorem valid1320 : node1320.valid ![1,6,0,6,0,2,0,0] ![5,10,0,10,2,2,1,1]=true := by decide +kernel
def node1321 : Tree := .branch 5 2 node1319 node1320
theorem valid1321 : node1321.valid ![1,6,0,6,0,0,0,0] ![5,10,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1319,valid1320⟩
def node1322 : Tree := .branch 1 6 node1308 node1321
theorem valid1322 : node1322.valid ![1,5,0,6,0,0,0,0] ![5,10,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1308,valid1321⟩
def node1323 : Tree := (.bad r2653)
theorem valid1323 : node1323.valid ![1,5,0,11,0,0,0,0] ![5,10,0,11,2,2,1,1]=true := by decide +kernel
def node1324 : Tree := .branch 3 11 node1322 node1323
theorem valid1324 : node1324.valid ![1,5,0,6,0,0,0,0] ![5,10,0,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1322,valid1323⟩
def node1325 : Tree := (.bad r2839)
theorem valid1325 : node1325.valid ![1,5,0,6,0,0,2,0] ![5,10,0,11,2,2,2,1]=true := by decide +kernel
def node1326 : Tree := .branch 6 2 node1324 node1325
theorem valid1326 : node1326.valid ![1,5,0,6,0,0,0,0] ![5,10,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1324,valid1325⟩
def node1327 : Tree := .branch 0 1 node1305 node1326
theorem valid1327 : node1327.valid ![0,5,0,6,0,0,0,0] ![5,10,0,11,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1305,valid1326⟩
def node1328 : Tree := (.bad r871)
theorem valid1328 : node1328.valid ![0,5,0,6,0,3,0,0] ![5,10,0,11,2,3,2,1]=true := by decide +kernel
def node1329 : Tree := .branch 5 3 node1327 node1328
theorem valid1329 : node1329.valid ![0,5,0,6,0,0,0,0] ![5,10,0,11,2,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1327,valid1328⟩
def node1330 : Tree := (.bad r1273)
theorem valid1330 : node1330.valid ![0,5,0,6,3,0,0,0] ![5,10,0,11,3,3,2,1]=true := by decide +kernel
def node1331 : Tree := .branch 4 3 node1329 node1330
theorem valid1331 : node1331.valid ![0,5,0,6,0,0,0,0] ![5,10,0,11,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1329,valid1330⟩
def node1332 : Tree := (.bad r1061)
theorem valid1332 : node1332.valid ![0,5,0,6,0,0,0,2] ![5,10,0,11,3,3,2,2]=true := by decide +kernel
def node1333 : Tree := .branch 7 2 node1331 node1332
theorem valid1333 : node1333.valid ![0,5,0,6,0,0,0,0] ![5,10,0,11,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1331,valid1332⟩
def node1334 : Tree := .branch 3 6 node1298 node1333
theorem valid1334 : node1334.valid ![0,5,0,5,0,0,0,0] ![5,10,0,11,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1298,valid1333⟩
def node1335 : Tree := (.bad r1486)
theorem valid1335 : node1335.valid ![0,5,0,5,4,0,0,0] ![5,10,0,11,4,3,2,2]=true := by decide +kernel
def node1336 : Tree := .branch 4 4 node1334 node1335
theorem valid1336 : node1336.valid ![0,5,0,5,0,0,0,0] ![5,10,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1334,valid1335⟩
def node1337 : Tree := .branch 1 5 node1273 node1336
theorem valid1337 : node1337.valid ![0,4,0,5,0,0,0,0] ![5,10,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1273,valid1336⟩
def node1338 : Tree := (.bad r162)
theorem valid1338 : node1338.valid ![0,4,0,5,0,0,3,0] ![5,10,0,11,4,3,3,2]=true := by decide +kernel
def node1339 : Tree := .branch 6 3 node1337 node1338
theorem valid1339 : node1339.valid ![0,4,0,5,0,0,0,0] ![5,10,0,11,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1337,valid1338⟩
def node1340 : Tree := .branch 3 5 node1240 node1339
theorem valid1340 : node1340.valid ![0,4,0,4,0,0,0,0] ![5,10,0,11,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1240,valid1339⟩
def node1341 : Tree := .branch 1 4 node1181 node1340
theorem valid1341 : node1341.valid ![0,3,0,4,0,0,0,0] ![5,10,0,11,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1181,valid1340⟩
def node1342 : Tree := (.bad r1056)
theorem valid1342 : node1342.valid ![0,3,0,4,5,0,0,0] ![5,10,0,11,5,3,3,2]=true := by decide +kernel
def node1343 : Tree := .branch 4 5 node1341 node1342
theorem valid1343 : node1343.valid ![0,3,0,4,0,0,0,0] ![5,10,0,11,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1341,valid1342⟩
def node1344 : Tree := (.bad r1052)
theorem valid1344 : node1344.valid ![0,3,0,4,0,4,0,0] ![5,10,0,11,5,4,3,2]=true := by decide +kernel
def node1345 : Tree := .branch 5 4 node1343 node1344
theorem valid1345 : node1345.valid ![0,3,0,4,0,0,0,0] ![5,10,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1343,valid1344⟩
def node1346 : Tree := (.bad r144)
theorem valid1346 : node1346.valid ![0,3,0,4,0,0,0,3] ![5,10,0,11,5,4,3,3]=true := by decide +kernel
def node1347 : Tree := .branch 7 3 node1345 node1346
theorem valid1347 : node1347.valid ![0,3,0,4,0,0,0,0] ![5,10,0,11,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1345,valid1346⟩
def node1348 : Tree := .branch 3 4 node1140 node1347
theorem valid1348 : node1348.valid ![0,3,0,3,0,0,0,0] ![5,10,0,11,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1140,valid1347⟩
def node1349 : Tree := .branch 1 3 node1047 node1348
theorem valid1349 : node1349.valid ![0,2,0,3,0,0,0,0] ![5,10,0,11,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1047,valid1348⟩

end
end Profile61

import Profile60Boxes11
import Profile60Boxes12
import Profile60Boxes13
import Profile60Boxes14
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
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
def node1350 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r844))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r484))) (.branch 5 1 (.branch 6 1 .skip (.bad r606)) (.bad r829))) (.bad r152)) (.bad r605)))) (.branch 6 2 (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r485))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r831))) (.branch 4 2 (.branch 6 1 .skip (.bad r608)) (.bad r730))) (.bad r830))) (.branch 5 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r373))) (.branch 6 1 (.branch 4 2 .skip (.bad r488)) (.bad r832))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r490)) (.bad r715)) (.bad r846))) (.bad r610))) (.bad r714)) (.bad r731))) (.bad r845)))
theorem valid1350 : node1350.valid ![0,5,2,3,0,0,0] ![0,5,2,8,3,2,2]=true := by decide +kernel
def node1351 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r605)) (.bad r829)))) (.branch 5 1 (.branch 4 3 .skip (.bad r606)) (.bad r844))) (.bad r939))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r730)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r485)) (.bad r608))) (.bad r831))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r953))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r954))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r846)) (.bad r732)) (.bad r951))) (.bad r731)) (.bad r952))) (.bad r950)) (.bad r845)))
theorem valid1351 : node1351.valid ![0,6,2,3,0,0,0] ![0,6,2,7,3,2,2]=true := by decide +kernel
def node1352 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1072))) (.branch 4 2 (.branch 6 1 .skip (.bad r844)) (.bad r1073))) (.bad r939)) (.bad r1071))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1320))) (.branch 5 2 (.branch 1 10 .skip (.bad r1418)) (.bad r1071))) (.bad r1073))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1319))) (.branch 1 9 (.branch 5 1 .skip (.bad r844)) (.bad r1321))) (.bad r938)) (.bad r1072))) (.bad r1187)) (.bad r1186)))
theorem valid1352 : node1352.valid ![0,7,2,3,0,0,0] ![0,10,2,3,3,2,2]=true := by decide +kernel
def node1353 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 5 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r831))) (.branch 6 1 (.branch 4 2 .skip (.bad r730)) (.bad r1074))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r953))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r954))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r951)) (.bad r1077))) (.bad r952))) (.branch 4 2 (.branch 3 7 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 3 6 .skip (.bad r1323))) (.branch 3 5 (.branch 1 10 .skip (.bad r1420)) (.bad r1190))) (.branch 3 5 (.branch 6 1 .skip (.bad r1074)) (.bad r1191))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 1 9 (.branch 3 6 .skip (.bad r1077)) (.bad r1322))) (.bad r1076)) (.bad r1188))) (.bad r1192)) (.bad r1189))) (.bad r950)) (.bad r845)) (.bad r1075))
theorem valid1353 : node1353.valid ![0,7,2,4,0,0,0] ![0,10,2,7,3,2,2]=true := by decide +kernel
def node1354 : Tree := .branch 3 4 node1352 node1353
theorem valid1354 : node1354.valid ![0,7,2,3,0,0,0] ![0,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1352,valid1353⟩
def node1355 : Tree := .branch 1 7 node1351 node1354
theorem valid1355 : node1355.valid ![0,6,2,3,0,0,0] ![0,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1351,valid1354⟩
def node1356 : Tree := (.bad r955)
theorem valid1356 : node1356.valid ![0,6,2,8,0,0,0] ![0,10,2,8,3,2,2]=true := by decide +kernel
def node1357 : Tree := .branch 3 8 node1355 node1356
theorem valid1357 : node1357.valid ![0,6,2,3,0,0,0] ![0,10,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1355,valid1356⟩
def node1358 : Tree := .branch 1 6 node1350 node1357
theorem valid1358 : node1358.valid ![0,5,2,3,0,0,0] ![0,10,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1350,valid1357⟩
def node1359 : Tree := (.branch 3 4 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r728))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r605)) (.bad r829)))) (.branch 5 1 (.branch 4 3 .skip (.bad r606)) (.bad r844))) (.bad r1612))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r730)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r485)) (.bad r608))) (.bad r831))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r610)) (.bad r846)))) (.branch 3 6 (.branch 4 1 .skip (.bad r732)) (.bad r1667))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r611)) (.bad r832)) (.bad r1666))) (.bad r731))) (.bad r1665)) (.bad r845)))
theorem valid1359 : node1359.valid ![1,5,2,3,0,0,0] ![1,5,2,7,3,2,2]=true := by decide +kernel
def node1360 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r1611)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r605)) (.bad r829)))) (.branch 5 1 (.branch 4 3 .skip (.bad r606)) (.bad r844))) (.bad r1612))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r1611)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2715))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r829)) (.bad r3361))) (.bad r844))) (.bad r1612)) (.bad r2714))))
theorem valid1360 : node1360.valid ![2,5,2,3,0,0,0] ![5,5,2,3,3,2,2]=true := by decide +kernel
def node1361 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r730)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r485)) (.bad r608))) (.bad r831))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r1667))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r2298))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r846)) (.bad r732)) (.bad r1666))) (.bad r731)) (.bad r2297))) (.branch 3 5 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r830)) (.bad r3363))) (.bad r730))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r831)) (.bad r3364))) (.bad r2716))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 6 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 7 .skip (.bad r3367))) (.bad r1667))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r2298))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r1666)) (.bad r2717))) (.bad r731)) (.bad r2297)))) (.bad r1665)) (.bad r845))
theorem valid1361 : node1361.valid ![2,5,2,4,0,0,0] ![5,5,2,7,3,2,2]=true := by decide +kernel
def node1362 : Tree := .branch 3 4 node1360 node1361
theorem valid1362 : node1362.valid ![2,5,2,3,0,0,0] ![5,5,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1360,valid1361⟩
def node1363 : Tree := .branch 0 2 node1359 node1362
theorem valid1363 : node1363.valid ![1,5,2,3,0,0,0] ![5,5,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1359,valid1362⟩
def node1364 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r606))) (.branch 6 1 (.branch 4 3 .skip (.bad r829)) (.bad r844))) (.bad r939)) (.bad r1749))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r730)))) (.branch 5 1 (.branch 4 2 .skip (.bad r831)) (.bad r1751))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r953))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r954))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r951)) (.bad r1752))) (.bad r731)) (.bad r952))) (.bad r950)) (.bad r845)))
theorem valid1364 : node1364.valid ![1,6,2,3,0,0,0] ![1,6,2,7,3,2,2]=true := by decide +kernel
def node1365 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r844))) (.branch 5 1 (.branch 6 1 .skip (.bad r1072)) (.bad r1073))) (.bad r939)) (.bad r1071))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r952)) (.bad r1077)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1076)) (.bad r1824))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r954)) (.bad r1074)) (.bad r1823))) (.bad r845)) (.bad r1075)))
theorem valid1365 : node1365.valid ![1,7,2,3,0,0,0] ![1,7,2,6,2,2,2]=true := by decide +kernel
def node1366 : Tree := (.branch 6 2 (.branch 3 4 (.branch 6 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1071)) (.bad r1073)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1419))) (.bad r1946))) (.bad r1320))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1072)) (.bad r1321))) (.bad r1895))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 1 9 .skip (.bad r1323))) (.branch 1 9 (.branch 3 5 .skip (.bad r1190)) (.bad r1947))) (.branch 3 5 (.branch 6 1 (.branch 1 10 .skip (.bad r1421)) (.bad r1074)) (.bad r1191))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r1076)) (.bad r1188)) (.bad r1896))) (.bad r1075)) (.bad r1189))) (.bad r1186))
theorem valid1366 : node1366.valid ![1,8,2,3,0,0,0] ![1,10,2,6,2,2,2]=true := by decide +kernel
def node1367 : Tree := .branch 1 8 node1365 node1366
theorem valid1367 : node1367.valid ![1,7,2,3,0,0,0] ![1,10,2,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1365,valid1366⟩
def node1368 : Tree := (.bad r1825)
theorem valid1368 : node1368.valid ![1,7,2,7,0,0,0] ![1,10,2,7,2,2,2]=true := by decide +kernel
def node1369 : Tree := .branch 3 7 node1367 node1368
theorem valid1369 : node1369.valid ![1,7,2,3,0,0,0] ![1,10,2,7,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1367,valid1368⟩
def node1370 : Tree := (.bad r1822)
theorem valid1370 : node1370.valid ![1,7,2,3,3,0,0] ![1,10,2,7,3,2,2]=true := by decide +kernel
def node1371 : Tree := .branch 4 3 node1369 node1370
theorem valid1371 : node1371.valid ![1,7,2,3,0,0,0] ![1,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1369,valid1370⟩
def node1372 : Tree := .branch 1 7 node1364 node1371
theorem valid1372 : node1372.valid ![1,6,2,3,0,0,0] ![1,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1364,valid1371⟩
def node1373 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1750))) (.branch 4 2 (.branch 6 1 .skip (.bad r844)) (.bad r2332))) (.bad r939)) (.bad r1749))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r952)) (.bad r1752)))) (.branch 4 1 (.branch 3 6 .skip (.bad r953)) (.bad r2334))) (.branch 6 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r730)) (.bad r951))) (.bad r954)) (.bad r1751))) (.bad r950)) (.bad r845)) (.bad r2333)))
theorem valid1373 : node1373.valid ![2,6,2,3,0,0,0] ![2,6,2,6,3,2,2]=true := by decide +kernel
def node1374 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1320))) (.branch 5 2 (.branch 1 9 .skip (.bad r1946)) (.bad r1071))) (.bad r1073))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r1895))) (.branch 1 8 (.branch 5 1 .skip (.bad r844)) (.bad r2424))) (.bad r938)) (.bad r1072))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 9 .skip (.branch 3 6 .skip (.bad r1323))) (.branch 3 5 (.branch 1 9 .skip (.bad r1947)) (.bad r1824))) (.branch 3 5 (.branch 6 1 .skip (.bad r1074)) (.bad r2378))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 1 8 (.branch 3 6 .skip (.bad r1077)) (.bad r1896))) (.bad r1076)) (.bad r1823))) (.bad r1075)) (.bad r2377))) (.bad r1822)) (.bad r2376))
theorem valid1374 : node1374.valid ![2,7,2,3,0,0,0] ![2,9,2,6,3,2,2]=true := by decide +kernel
def node1375 : Tree := .branch 1 7 node1373 node1374
theorem valid1375 : node1375.valid ![2,6,2,3,0,0,0] ![2,9,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1373,valid1374⟩
def node1376 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r728)) (.bad r938)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r844))) (.branch 5 1 (.branch 6 1 .skip (.bad r1750)) (.bad r2332))) (.bad r939)) (.bad r1749))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1071)) (.bad r1073)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1072)) (.bad r2829))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2424))) (.branch 4 1 (.branch 6 1 .skip (.bad r1895)) (.bad r2882))) (.bad r2423))) (.bad r2376))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1749)) (.bad r2332)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1750)) (.bad r3482))) (.branch 5 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r1072))) (.branch 6 1 (.branch 4 2 .skip (.bad r1073)) (.bad r2829))) (.bad r3571))) (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1749)) (.bad r2332)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1750)) (.bad r3482))) .skip)) (.bad r3481)) .skip))
theorem valid1376 : node1376.valid ![3,6,2,3,0,0,0] ![5,8,2,3,2,2,2]=true := by decide +kernel
def node1377 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r952)) (.bad r1752)))) (.branch 4 2 (.branch 3 5 .skip (.branch 4 1 (.branch 1 8 .skip (.branch 3 6 .skip (.bad r2425))) (.bad r2830))) (.bad r2377))) (.branch 1 8 (.branch 4 2 (.branch 3 5 .skip (.branch 0 5 (.branch 4 1 .skip (.branch 1 7 (.branch 3 6 .skip (.bad r1752)) (.bad r2830))) (.branch 1 7 (.branch 4 1 .skip (.bad r4059)) .skip))) (.bad r3483)) .skip)) (.branch 3 5 (.branch 4 1 (.branch 1 8 .skip (.bad r2883)) (.bad r2334)) (.bad r2769))) (.branch 4 1 (.branch 6 1 (.branch 3 6 (.branch 3 5 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2378)) (.bad r3484))) (.bad r954)) (.bad r1751)) (.bad r2768))) (.bad r845)) (.bad r2333))
theorem valid1377 : node1377.valid ![3,6,2,4,0,0,0] ![5,8,2,6,2,2,2]=true := by decide +kernel
def node1378 : Tree := .branch 3 4 node1376 node1377
theorem valid1378 : node1378.valid ![3,6,2,3,0,0,0] ![5,8,2,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1376,valid1377⟩
def node1379 : Tree := (.bad r2767)
theorem valid1379 : node1379.valid ![3,6,2,3,3,0,0] ![5,8,2,6,3,2,2]=true := by decide +kernel
def node1380 : Tree := .branch 4 3 node1378 node1379
theorem valid1380 : node1380.valid ![3,6,2,3,0,0,0] ![5,8,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1378,valid1379⟩
def node1381 : Tree := .skip
theorem valid1381 : node1381.valid ![3,9,2,3,0,0,0] ![5,9,2,6,3,2,2]=true := by decide +kernel
def node1382 : Tree := .branch 1 9 node1380 node1381
theorem valid1382 : node1382.valid ![3,6,2,3,0,0,0] ![5,9,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1380,valid1381⟩
def node1383 : Tree := .branch 0 3 node1375 node1382
theorem valid1383 : node1383.valid ![2,6,2,3,0,0,0] ![5,9,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1375,valid1382⟩
def node1384 : Tree := (.bad r2335)
theorem valid1384 : node1384.valid ![2,6,2,7,0,0,0] ![5,9,2,7,3,2,2]=true := by decide +kernel
def node1385 : Tree := .branch 3 7 node1383 node1384
theorem valid1385 : node1385.valid ![2,6,2,3,0,0,0] ![5,9,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1383,valid1384⟩
def node1386 : Tree := .skip
theorem valid1386 : node1386.valid ![2,10,2,3,0,0,0] ![5,10,2,7,3,2,2]=true := by decide +kernel
def node1387 : Tree := .branch 1 10 node1385 node1386
theorem valid1387 : node1387.valid ![2,6,2,3,0,0,0] ![5,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1385,valid1386⟩
def node1388 : Tree := .branch 0 2 node1372 node1387
theorem valid1388 : node1388.valid ![1,6,2,3,0,0,0] ![5,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1372,valid1387⟩
def node1389 : Tree := .branch 1 6 node1363 node1388
theorem valid1389 : node1389.valid ![1,5,2,3,0,0,0] ![5,10,2,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1363,valid1388⟩
def node1390 : Tree := (.bad r1668)
theorem valid1390 : node1390.valid ![1,5,2,8,0,0,0] ![5,10,2,8,3,2,2]=true := by decide +kernel
def node1391 : Tree := .branch 3 8 node1389 node1390
theorem valid1391 : node1391.valid ![1,5,2,3,0,0,0] ![5,10,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1389,valid1390⟩
def node1392 : Tree := .branch 0 1 node1358 node1391
theorem valid1392 : node1392.valid ![0,5,2,3,0,0,0] ![5,10,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1358,valid1391⟩
def node1393 : Tree := (.bad r729)
theorem valid1393 : node1393.valid ![0,5,2,3,4,0,0] ![5,10,2,8,4,2,2]=true := by decide +kernel
def node1394 : Tree := .branch 4 4 node1392 node1393
theorem valid1394 : node1394.valid ![0,5,2,3,0,0,0] ![5,10,2,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1392,valid1393⟩
def node1395 : Tree := (.bad r604)
theorem valid1395 : node1395.valid ![0,5,2,3,0,0,3] ![5,10,2,8,4,2,3]=true := by decide +kernel
def node1396 : Tree := .branch 6 3 node1394 node1395
theorem valid1396 : node1396.valid ![0,5,2,3,0,0,0] ![5,10,2,8,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1394,valid1395⟩
def node1397 : Tree := (.bad r843)
theorem valid1397 : node1397.valid ![0,5,2,3,0,3,0] ![5,10,2,8,4,3,3]=true := by decide +kernel
def node1398 : Tree := .branch 5 3 node1396 node1397
theorem valid1398 : node1398.valid ![0,5,2,3,0,0,0] ![5,10,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1396,valid1397⟩
def node1399 : Tree := .branch 3 3 node1349 node1398
theorem valid1399 : node1399.valid ![0,5,2,2,0,0,0] ![5,10,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1349,valid1398⟩
def node1400 : Tree := (.bad r827)
theorem valid1400 : node1400.valid ![0,5,2,2,5,0,0] ![5,10,2,8,5,3,3]=true := by decide +kernel
def node1401 : Tree := .branch 4 5 node1399 node1400
theorem valid1401 : node1401.valid ![0,5,2,2,0,0,0] ![5,10,2,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1399,valid1400⟩
def node1402 : Tree := .branch 1 5 node1328 node1401
theorem valid1402 : node1402.valid ![0,4,2,2,0,0,0] ![5,10,2,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1328,valid1401⟩
def node1403 : Tree := (.bad r725)
theorem valid1403 : node1403.valid ![0,4,2,2,0,4,0] ![5,10,2,8,5,4,3]=true := by decide +kernel
def node1404 : Tree := .branch 5 4 node1402 node1403
theorem valid1404 : node1404.valid ![0,4,2,2,0,0,0] ![5,10,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1402,valid1403⟩
def node1405 : Tree := .branch 3 2 node1301 node1404
theorem valid1405 : node1405.valid ![0,4,2,1,0,0,0] ![5,10,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1301,valid1404⟩
def node1406 : Tree := .branch 1 4 node1260 node1405
theorem valid1406 : node1406.valid ![0,3,2,1,0,0,0] ![5,10,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1260,valid1405⟩
def node1407 : Tree := (.bad r600)
theorem valid1407 : node1407.valid ![0,3,2,1,6,0,0] ![5,10,2,8,6,4,3]=true := by decide +kernel
def node1408 : Tree := .branch 4 6 node1406 node1407
theorem valid1408 : node1408.valid ![0,3,2,1,0,0,0] ![5,10,2,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1406,valid1407⟩
def node1409 : Tree := (.bad r140)
theorem valid1409 : node1409.valid ![0,3,2,1,0,5,0] ![5,10,2,8,6,5,3]=true := by decide +kernel
def node1410 : Tree := .branch 5 5 node1408 node1409
theorem valid1410 : node1410.valid ![0,3,2,1,0,0,0] ![5,10,2,8,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1408,valid1409⟩
def node1411 : Tree := (.bad r139)
theorem valid1411 : node1411.valid ![0,3,2,1,0,0,4] ![5,10,2,8,6,5,4]=true := by decide +kernel
def node1412 : Tree := .branch 6 4 node1410 node1411
theorem valid1412 : node1412.valid ![0,3,2,1,0,0,0] ![5,10,2,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1410,valid1411⟩
def node1413 : Tree := .branch 3 1 node1227 node1412
theorem valid1413 : node1413.valid ![0,3,2,0,0,0,0] ![5,10,2,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1227,valid1412⟩
def node1414 : Tree := .branch 1 3 node1152 node1413
theorem valid1414 : node1414.valid ![0,2,2,0,0,0,0] ![5,10,2,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1152,valid1413⟩
def node1415 : Tree := (.bad r491)
theorem valid1415 : node1415.valid ![0,2,2,9,0,0,0] ![5,10,2,9,6,5,4]=true := by decide +kernel
def node1416 : Tree := .branch 3 9 node1414 node1415
theorem valid1416 : node1416.valid ![0,2,2,0,0,0,0] ![5,10,2,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1414,valid1415⟩
def node1417 : Tree := (.bad r479)
theorem valid1417 : node1417.valid ![0,2,2,0,7,0,0] ![5,10,2,9,7,5,4]=true := by decide +kernel
def node1418 : Tree := .branch 4 7 node1416 node1417
theorem valid1418 : node1418.valid ![0,2,2,0,0,0,0] ![5,10,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1416,valid1417⟩
def node1419 : Tree := .branch 1 2 node1101 node1418
theorem valid1419 : node1419.valid ![0,1,2,0,0,0,0] ![5,10,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1101,valid1418⟩
def node1420 : Tree := .branch 1 1 node1046 node1419
theorem valid1420 : node1420.valid ![0,0,2,0,0,0,0] ![5,10,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1046,valid1419⟩
def node1421 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r169))) (.bad r1))))
theorem valid1421 : node1421.valid ![0,0,3,0,0,0,0] ![5,0,3,0,0,5,4]=true := by decide +kernel
def node1422 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.bad r137))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1422 : node1422.valid ![0,0,3,0,1,0,0] ![0,0,3,0,6,4,3]=true := by decide +kernel
def node1423 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r138)) (.bad r173))) (.bad r137))) (.bad r172))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r138)) (.bad r173))) (.bad r137))) (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r173))) (.bad r137)))) (.bad r172)))) (.bad r135)) (.bad r171)))
theorem valid1423 : node1423.valid ![1,0,3,0,1,0,0] ![5,0,3,0,6,4,3]=true := by decide +kernel
def node1424 : Tree := .branch 0 1 node1422 node1423
theorem valid1424 : node1424.valid ![0,0,3,0,1,0,0] ![5,0,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1422,valid1423⟩
def node1425 : Tree := (.bad r97)
theorem valid1425 : node1425.valid ![0,0,3,0,1,5,0] ![5,0,3,0,6,5,3]=true := by decide +kernel
def node1426 : Tree := .branch 5 5 node1424 node1425
theorem valid1426 : node1426.valid ![0,0,3,0,1,0,0] ![5,0,3,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1424,valid1425⟩
def node1427 : Tree := (.bad r96)
theorem valid1427 : node1427.valid ![0,0,3,0,1,0,4] ![5,0,3,0,6,5,4]=true := by decide +kernel
def node1428 : Tree := .branch 6 4 node1426 node1427
theorem valid1428 : node1428.valid ![0,0,3,0,1,0,0] ![5,0,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1426,valid1427⟩
def node1429 : Tree := .branch 4 1 node1421 node1428
theorem valid1429 : node1429.valid ![0,0,3,0,0,0,0] ![5,0,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1421,valid1428⟩
def node1430 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102))))
theorem valid1430 : node1430.valid ![0,0,3,1,0,0,0] ![5,0,3,1,0,4,3]=true := by decide +kernel
def node1431 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 6 2 (.branch 5 3 (.branch 4 4 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r144)) (.bad r179))) (.bad r143))) (.bad r105)) (.bad r178))) (.bad r104)))
theorem valid1431 : node1431.valid ![0,0,3,1,1,0,0] ![0,0,3,1,6,3,3]=true := by decide +kernel
def node1432 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 6 3 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 3 (.branch 4 4 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r144)) (.bad r179))) (.bad r143))) (.bad r105)) (.bad r178))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r144)) (.bad r179))) (.bad r143))) (.branch 4 6 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r179)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r144))) (.bad r2498))) (.bad r105)) (.bad r178)))) (.bad r104)))
theorem valid1432 : node1432.valid ![1,0,3,1,1,0,0] ![5,0,3,1,6,3,3]=true := by decide +kernel
def node1433 : Tree := .branch 0 1 node1431 node1432
theorem valid1433 : node1433.valid ![0,0,3,1,1,0,0] ![5,0,3,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1431,valid1432⟩
def node1434 : Tree := (.bad r176)
theorem valid1434 : node1434.valid ![0,0,3,1,1,4,0] ![5,0,3,1,6,4,3]=true := by decide +kernel
def node1435 : Tree := .branch 5 4 node1433 node1434
theorem valid1435 : node1435.valid ![0,0,3,1,1,0,0] ![5,0,3,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1433,valid1434⟩
def node1436 : Tree := .branch 4 1 node1430 node1435
theorem valid1436 : node1436.valid ![0,0,3,1,0,0,0] ![5,0,3,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1430,valid1435⟩
def node1437 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 .skip (.bad r148)) (.bad r183))) (.bad r182))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1437 : node1437.valid ![0,0,3,2,0,0,0] ![0,0,3,2,5,4,3]=true := by decide +kernel
def node1438 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r108)) (.bad r180)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r181))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r183))) (.bad r111)) (.bad r182))) (.bad r147))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r183))) (.bad r111)) (.bad r182))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r183))) (.branch 4 4 (.branch 6 1 .skip (.bad r148)) (.bad r2499))) (.bad r111)) (.bad r182)))) (.bad r147)))) (.bad r109)) (.bad r146)))
theorem valid1438 : node1438.valid ![1,0,3,2,0,0,0] ![5,0,3,2,5,4,3]=true := by decide +kernel
def node1439 : Tree := .branch 0 1 node1437 node1438
theorem valid1439 : node1439.valid ![0,0,3,2,0,0,0] ![5,0,3,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1437,valid1438⟩

end
end Profile60

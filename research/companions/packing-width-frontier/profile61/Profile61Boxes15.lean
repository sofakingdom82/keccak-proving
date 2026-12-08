import Profile61Boxes10
import Profile61Boxes14
import Profile61Boxes3
import Profile61Boxes5
import Profile61Boxes7
import Profile61Boxes8
import Profile61Rows0
import Profile61Rows1
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1350 : Tree := (.bad r867)
theorem valid1350 : node1350.valid ![0,2,0,3,6,0,0,0] ![5,10,0,11,6,4,3,3]=true := by decide +kernel
def node1351 : Tree := .branch 4 6 node1349 node1350
theorem valid1351 : node1351.valid ![0,2,0,3,0,0,0,0] ![5,10,0,11,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1349,valid1350⟩
def node1352 : Tree := (.bad r129)
theorem valid1352 : node1352.valid ![0,2,0,3,0,5,0,0] ![5,10,0,11,6,5,3,3]=true := by decide +kernel
def node1353 : Tree := .branch 5 5 node1351 node1352
theorem valid1353 : node1353.valid ![0,2,0,3,0,0,0,0] ![5,10,0,11,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1351,valid1352⟩
def node1354 : Tree := (.bad r124)
theorem valid1354 : node1354.valid ![0,2,0,3,0,0,4,0] ![5,10,0,11,6,5,4,3]=true := by decide +kernel
def node1355 : Tree := .branch 6 4 node1353 node1354
theorem valid1355 : node1355.valid ![0,2,0,3,0,0,0,0] ![5,10,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1353,valid1354⟩
def node1356 : Tree := .branch 3 3 node970 node1355
theorem valid1356 : node1356.valid ![0,2,0,2,0,0,0,0] ![5,10,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid970,valid1355⟩
def node1357 : Tree := .branch 1 2 node801 node1356
theorem valid1357 : node1357.valid ![0,1,0,2,0,0,0,0] ![5,10,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid801,valid1356⟩
def node1358 : Tree := (.bad r123)
theorem valid1358 : node1358.valid ![0,1,0,2,7,0,0,0] ![5,10,0,11,7,5,4,3]=true := by decide +kernel
def node1359 : Tree := .branch 4 7 node1357 node1358
theorem valid1359 : node1359.valid ![0,1,0,2,0,0,0,0] ![5,10,0,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1357,valid1358⟩
def node1360 : Tree := .branch 3 2 node698 node1359
theorem valid1360 : node1360.valid ![0,1,0,1,0,0,0,0] ![5,10,0,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid698,valid1359⟩
def node1361 : Tree := .branch 1 1 node455 node1360
theorem valid1361 : node1361.valid ![0,0,0,1,0,0,0,0] ![5,10,0,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid455,valid1360⟩
def node1362 : Tree := (.bad r97)
theorem valid1362 : node1362.valid ![0,0,0,1,8,0,0,0] ![5,10,0,11,8,5,4,3]=true := by decide +kernel
def node1363 : Tree := .branch 4 8 node1361 node1362
theorem valid1363 : node1363.valid ![0,0,0,1,0,0,0,0] ![5,10,0,11,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1361,valid1362⟩
def node1364 : Tree := (.bad r73)
theorem valid1364 : node1364.valid ![0,0,0,1,0,6,0,0] ![5,10,0,11,8,6,4,3]=true := by decide +kernel
def node1365 : Tree := .branch 5 6 node1363 node1364
theorem valid1365 : node1365.valid ![0,0,0,1,0,0,0,0] ![5,10,0,11,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1363,valid1364⟩
def node1366 : Tree := (.bad r66)
theorem valid1366 : node1366.valid ![0,0,0,1,0,0,0,4] ![5,10,0,11,8,6,4,4]=true := by decide +kernel
def node1367 : Tree := .branch 7 4 node1365 node1366
theorem valid1367 : node1367.valid ![0,0,0,1,0,0,0,0] ![5,10,0,11,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1365,valid1366⟩
def node1368 : Tree := .branch 3 1 node342 node1367
theorem valid1368 : node1368.valid ![0,0,0,0,0,0,0,0] ![5,10,0,11,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid342,valid1367⟩
def node1369 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 3 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 5 4 (.branch 7 1 .skip (.bad r208)) (.bad r17))) (.bad r11))) (.bad r10))) (.bad r207))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r209))) (.bad r10))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209)))) (.bad r10)))) (.bad r207))))
theorem valid1369 : node1369.valid ![0,0,1,0,0,0,0,0] ![5,0,1,0,0,5,4,3]=true := by decide +kernel
def node1370 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24))))
theorem valid1370 : node1370.valid ![0,0,1,0,1,0,0,0] ![5,0,1,0,1,5,4,3]=true := by decide +kernel
def node1371 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 .skip (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad r51)))) (.branch 6 2 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r61)) (.bad r222))) (.branch 5 1 (.branch 4 7 .skip (.bad r63)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1371 : node1371.valid ![0,0,1,0,2,0,0,0] ![0,0,1,0,7,4,3,2]=true := by decide +kernel
def node1372 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215)))) (.bad r37))))
theorem valid1372 : node1372.valid ![1,0,1,0,2,0,0,0] ![5,0,1,0,2,4,3,2]=true := by decide +kernel
def node1373 : Tree := (.branch 4 4 (.branch 5 1 .skip (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r61)) (.bad r222))) (.branch 5 1 (.branch 4 7 .skip (.bad r63)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219)))
theorem valid1373 : node1373.valid ![1,0,1,0,3,0,0,0] ![1,0,1,0,7,3,2,2]=true := by decide +kernel
def node1374 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.bad r45))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r218))) (.bad r45)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58))) (.branch 5 1 (.branch 7 1 .skip (.bad r56)) (.bad r221))) (.bad r57))) (.branch 4 5 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r61))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r221))) (.bad r57)))) (.bad r220)) (.bad r219)))
theorem valid1374 : node1374.valid ![2,0,1,0,3,0,0,0] ![5,0,1,0,7,3,2,2]=true := by decide +kernel
def node1375 : Tree := .branch 0 2 node1373 node1374
theorem valid1375 : node1375.valid ![1,0,1,0,3,0,0,0] ![5,0,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1373,valid1374⟩
def node1376 : Tree := (.bad r49)
theorem valid1376 : node1376.valid ![1,0,1,0,3,4,0,0] ![5,0,1,0,7,4,2,2]=true := by decide +kernel
def node1377 : Tree := .branch 5 4 node1375 node1376
theorem valid1377 : node1377.valid ![1,0,1,0,3,0,0,0] ![5,0,1,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1375,valid1376⟩
def node1378 : Tree := (.bad r217)
theorem valid1378 : node1378.valid ![1,0,1,0,3,0,3,0] ![5,0,1,0,7,4,3,2]=true := by decide +kernel
def node1379 : Tree := .branch 6 3 node1377 node1378
theorem valid1379 : node1379.valid ![1,0,1,0,3,0,0,0] ![5,0,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1377,valid1378⟩
def node1380 : Tree := .branch 4 3 node1372 node1379
theorem valid1380 : node1380.valid ![1,0,1,0,2,0,0,0] ![5,0,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1372,valid1379⟩
def node1381 : Tree := .branch 0 1 node1371 node1380
theorem valid1381 : node1381.valid ![0,0,1,0,2,0,0,0] ![5,0,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1371,valid1380⟩
def node1382 : Tree := (.bad r41)
theorem valid1382 : node1382.valid ![0,0,1,0,2,5,0,0] ![5,0,1,0,7,5,3,2]=true := by decide +kernel
def node1383 : Tree := .branch 5 5 node1381 node1382
theorem valid1383 : node1383.valid ![0,0,1,0,2,0,0,0] ![5,0,1,0,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1381,valid1382⟩
def node1384 : Tree := (.bad r34)
theorem valid1384 : node1384.valid ![0,0,1,0,2,0,4,0] ![5,0,1,0,7,5,4,2]=true := by decide +kernel
def node1385 : Tree := .branch 6 4 node1383 node1384
theorem valid1385 : node1385.valid ![0,0,1,0,2,0,0,0] ![5,0,1,0,7,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1383,valid1384⟩
def node1386 : Tree := (.bad r214)
theorem valid1386 : node1386.valid ![0,0,1,0,2,0,0,3] ![5,0,1,0,7,5,4,3]=true := by decide +kernel
def node1387 : Tree := .branch 7 3 node1385 node1386
theorem valid1387 : node1387.valid ![0,0,1,0,2,0,0,0] ![5,0,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1385,valid1386⟩
def node1388 : Tree := .branch 4 2 node1370 node1387
theorem valid1388 : node1388.valid ![0,0,1,0,1,0,0,0] ![5,0,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1370,valid1387⟩
def node1389 : Tree := .branch 4 1 node1369 node1388
theorem valid1389 : node1389.valid ![0,0,1,0,0,0,0,0] ![5,0,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1369,valid1388⟩
def node1390 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r227))) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225))))
theorem valid1390 : node1390.valid ![0,0,1,1,0,0,0,0] ![5,0,1,1,0,5,4,3]=true := by decide +kernel
def node1391 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r22))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.bad r78))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r229))) (.bad r78)))) (.bad r24)) (.bad r228)))))
theorem valid1391 : node1391.valid ![0,0,1,1,1,0,0,0] ![5,0,1,1,1,4,3,3]=true := by decide +kernel
def node1392 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r95))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r236))) (.bad r94))) (.bad r92)) (.bad r90)) (.bad r234))) (.bad r86)))
theorem valid1392 : node1392.valid ![0,0,1,1,2,0,0,0] ![0,0,1,1,7,3,3,2]=true := by decide +kernel
def node1393 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 0 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r36)) (.bad r83))) (.bad r85))) (.bad r231)))))
theorem valid1393 : node1393.valid ![1,0,1,1,2,0,0,0] ![5,0,1,1,2,3,3,2]=true := by decide +kernel
def node1394 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r236))) (.bad r94))) (.bad r92)) (.bad r90)) (.bad r234)))
theorem valid1394 : node1394.valid ![1,0,1,1,3,0,0,0] ![1,0,1,1,7,3,2,2]=true := by decide +kernel
def node1395 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r91))) (.branch 5 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r236))) (.bad r94))) (.branch 4 5 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r235))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r95))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93)) (.bad r236))) (.bad r94)))) (.bad r92)) (.bad r90)) (.bad r234)))
theorem valid1395 : node1395.valid ![2,0,1,1,3,0,0,0] ![5,0,1,1,7,3,2,2]=true := by decide +kernel
def node1396 : Tree := .branch 0 2 node1394 node1395
theorem valid1396 : node1396.valid ![1,0,1,1,3,0,0,0] ![5,0,1,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1394,valid1395⟩
def node1397 : Tree := (.bad r86)
theorem valid1397 : node1397.valid ![1,0,1,1,3,0,3,0] ![5,0,1,1,7,3,3,2]=true := by decide +kernel
def node1398 : Tree := .branch 6 3 node1396 node1397
theorem valid1398 : node1398.valid ![1,0,1,1,3,0,0,0] ![5,0,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1396,valid1397⟩
def node1399 : Tree := .branch 4 3 node1393 node1398
theorem valid1399 : node1399.valid ![1,0,1,1,2,0,0,0] ![5,0,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1393,valid1398⟩
def node1400 : Tree := .branch 0 1 node1392 node1399
theorem valid1400 : node1400.valid ![0,0,1,1,2,0,0,0] ![5,0,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1392,valid1399⟩
def node1401 : Tree := (.bad r232)
theorem valid1401 : node1401.valid ![0,0,1,1,2,4,0,0] ![5,0,1,1,7,4,3,2]=true := by decide +kernel
def node1402 : Tree := .branch 5 4 node1400 node1401
theorem valid1402 : node1402.valid ![0,0,1,1,2,0,0,0] ![5,0,1,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1400,valid1401⟩
def node1403 : Tree := (.bad r81)
theorem valid1403 : node1403.valid ![0,0,1,1,2,0,0,3] ![5,0,1,1,7,4,3,3]=true := by decide +kernel
def node1404 : Tree := .branch 7 3 node1402 node1403
theorem valid1404 : node1404.valid ![0,0,1,1,2,0,0,0] ![5,0,1,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1402,valid1403⟩
def node1405 : Tree := .branch 4 2 node1391 node1404
theorem valid1405 : node1405.valid ![0,0,1,1,1,0,0,0] ![5,0,1,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1391,valid1404⟩
def node1406 : Tree := (.bad r80)
theorem valid1406 : node1406.valid ![0,0,1,1,1,5,0,0] ![5,0,1,1,7,5,3,3]=true := by decide +kernel
def node1407 : Tree := .branch 5 5 node1405 node1406
theorem valid1407 : node1407.valid ![0,0,1,1,1,0,0,0] ![5,0,1,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1405,valid1406⟩
def node1408 : Tree := (.bad r75)
theorem valid1408 : node1408.valid ![0,0,1,1,1,0,4,0] ![5,0,1,1,7,5,4,3]=true := by decide +kernel
def node1409 : Tree := .branch 6 4 node1407 node1408
theorem valid1409 : node1409.valid ![0,0,1,1,1,0,0,0] ![5,0,1,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1407,valid1408⟩
def node1410 : Tree := .branch 4 1 node1390 node1409
theorem valid1410 : node1410.valid ![0,0,1,1,0,0,0,0] ![5,0,1,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1390,valid1409⟩
def node1411 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100))) (.branch 0 2 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r67))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r69)) (.bad r102))) (.bad r104))) (.bad r239)))) (.bad r100)))))
theorem valid1411 : node1411.valid ![0,0,1,2,0,0,0,0] ![5,0,1,2,0,4,3,3]=true := by decide +kernel
def node1412 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r247))) (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid1412 : node1412.valid ![0,0,1,2,1,0,0,0] ![0,0,1,2,6,4,3,2]=true := by decide +kernel
def node1413 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108)))) (.bad r106))))
theorem valid1413 : node1413.valid ![1,0,1,2,1,0,0,0] ![5,0,1,2,1,4,3,2]=true := by decide +kernel
def node1414 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115)))
theorem valid1414 : node1414.valid ![1,0,1,2,2,0,0,0] ![1,0,1,2,6,3,2,2]=true := by decide +kernel
def node1415 : Tree := (.branch 4 3 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r116)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r247))) (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246)))) (.bad r117)) (.bad r115)))
theorem valid1415 : node1415.valid ![2,0,1,2,2,0,0,0] ![5,0,1,2,6,3,2,2]=true := by decide +kernel
def node1416 : Tree := .branch 0 2 node1414 node1415
theorem valid1416 : node1416.valid ![1,0,1,2,2,0,0,0] ![5,0,1,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1414,valid1415⟩
def node1417 : Tree := (.bad r114)
theorem valid1417 : node1417.valid ![1,0,1,2,2,4,0,0] ![5,0,1,2,6,4,2,2]=true := by decide +kernel
def node1418 : Tree := .branch 5 4 node1416 node1417
theorem valid1418 : node1418.valid ![1,0,1,2,2,0,0,0] ![5,0,1,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1416,valid1417⟩
def node1419 : Tree := (.bad r111)
theorem valid1419 : node1419.valid ![1,0,1,2,2,0,3,0] ![5,0,1,2,6,4,3,2]=true := by decide +kernel
def node1420 : Tree := .branch 6 3 node1418 node1419
theorem valid1420 : node1420.valid ![1,0,1,2,2,0,0,0] ![5,0,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1418,valid1419⟩
def node1421 : Tree := .branch 4 2 node1413 node1420
theorem valid1421 : node1421.valid ![1,0,1,2,1,0,0,0] ![5,0,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1413,valid1420⟩
def node1422 : Tree := .branch 0 1 node1412 node1421
theorem valid1422 : node1422.valid ![0,0,1,2,1,0,0,0] ![5,0,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1412,valid1421⟩
def node1423 : Tree := (.bad r105)
theorem valid1423 : node1423.valid ![0,0,1,2,1,0,0,3] ![5,0,1,2,6,4,3,3]=true := by decide +kernel
def node1424 : Tree := .branch 7 3 node1422 node1423
theorem valid1424 : node1424.valid ![0,0,1,2,1,0,0,0] ![5,0,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1422,valid1423⟩
def node1425 : Tree := .branch 4 1 node1411 node1424
theorem valid1425 : node1425.valid ![0,0,1,2,0,0,0,0] ![5,0,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1411,valid1424⟩
def node1426 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140))) (.branch 5 1 (.branch 7 1 .skip (.bad r138)) (.bad r255))) (.bad r139))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid1426 : node1426.valid ![0,0,1,3,0,0,0,0] ![0,0,1,3,5,4,3,2]=true := by decide +kernel
def node1427 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249)))) (.bad r126))))
theorem valid1427 : node1427.valid ![1,0,1,3,0,0,0,0] ![5,0,1,3,0,4,3,2]=true := by decide +kernel
def node1428 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140))) (.branch 5 1 (.branch 7 1 .skip (.bad r138)) (.bad r255))) (.bad r139))) (.bad r254)) (.bad r253)))
theorem valid1428 : node1428.valid ![1,0,1,3,1,0,0,0] ![1,0,1,3,5,3,2,2]=true := by decide +kernel
def node1429 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r133)) (.bad r252))) (.bad r132))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))))
theorem valid1429 : node1429.valid ![2,0,1,3,1,0,0,0] ![5,0,1,3,1,3,2,2]=true := by decide +kernel
def node1430 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r143))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r256))) (.branch 5 1 (.branch 7 1 .skip (.bad r138)) (.bad r255))) (.bad r139))) (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r141)) (.bad r143)))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r256))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r255))) (.bad r139)))) (.bad r254)) (.bad r253))
theorem valid1430 : node1430.valid ![2,0,1,3,2,0,0,0] ![5,0,1,3,5,3,2,2]=true := by decide +kernel
def node1431 : Tree := .branch 4 2 node1429 node1430
theorem valid1431 : node1431.valid ![2,0,1,3,1,0,0,0] ![5,0,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1429,valid1430⟩
def node1432 : Tree := .branch 0 2 node1428 node1431
theorem valid1432 : node1432.valid ![1,0,1,3,1,0,0,0] ![5,0,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1428,valid1431⟩
def node1433 : Tree := (.bad r134)
theorem valid1433 : node1433.valid ![1,0,1,3,1,4,0,0] ![5,0,1,3,5,4,2,2]=true := by decide +kernel
def node1434 : Tree := .branch 5 4 node1432 node1433
theorem valid1434 : node1434.valid ![1,0,1,3,1,0,0,0] ![5,0,1,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1432,valid1433⟩
def node1435 : Tree := (.bad r251)
theorem valid1435 : node1435.valid ![1,0,1,3,1,0,3,0] ![5,0,1,3,5,4,3,2]=true := by decide +kernel
def node1436 : Tree := .branch 6 3 node1434 node1435
theorem valid1436 : node1436.valid ![1,0,1,3,1,0,0,0] ![5,0,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1434,valid1435⟩
def node1437 : Tree := .branch 4 1 node1427 node1436
theorem valid1437 : node1437.valid ![1,0,1,3,0,0,0,0] ![5,0,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1427,valid1436⟩
def node1438 : Tree := .branch 0 1 node1426 node1437
theorem valid1438 : node1438.valid ![0,0,1,3,0,0,0,0] ![5,0,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1426,valid1437⟩
def node1439 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r126)) (.bad r146))) (.bad r148))) (.bad r259))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r154))) (.branch 5 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r158)) (.bad r159))) (.branch 4 4 (.branch 6 1 .skip (.bad r156)) (.bad r264))) (.bad r157))) (.bad r155)) (.bad r153)) (.bad r262))) (.bad r149)))
theorem valid1439 : node1439.valid ![0,0,1,4,0,0,0,0] ![0,0,1,4,5,3,3,2]=true := by decide +kernel

end
end Profile61

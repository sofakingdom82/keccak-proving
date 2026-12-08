import Profile61Boxes71
import Profile61Rows10
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows39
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
def node6480 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 3 (.branch 3 2 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5756))) (.branch 4 2 (.branch 0 5 .skip (.bad r6948)) (.bad r1422))) (.bad r2902))) (.branch 3 2 (.branch 4 1 .skip (.bad r2901)) (.bad r3998))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1014)) (.bad r3997)) (.bad r4751))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r1424)) (.bad r5757))) (.bad r1419)) (.bad r2900)) (.bad r4750))) (.bad r1418)) (.bad r3996))
theorem valid6480 : node6480.valid ![3,4,8,1,0,0,0,0] ![5,4,8,3,2,2,2,1]=true := by decide +kernel
def node6481 : Tree := .branch 3 1 node6479 node6480
theorem valid6481 : node6481.valid ![3,4,8,0,0,0,0,0] ![5,4,8,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6479,valid6480⟩
def node6482 : Tree := (.bad r4749)
theorem valid6482 : node6482.valid ![3,4,8,0,3,0,0,0] ![5,4,8,3,3,2,2,1]=true := by decide +kernel
def node6483 : Tree := .branch 4 3 node6481 node6482
theorem valid6483 : node6483.valid ![3,4,8,0,0,0,0,0] ![5,4,8,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6481,valid6482⟩
def node6484 : Tree := .branch 0 3 node6478 node6483
theorem valid6484 : node6484.valid ![2,4,8,0,0,0,0,0] ![5,4,8,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6478,valid6483⟩
def node6485 : Tree := (.bad r3999)
theorem valid6485 : node6485.valid ![2,4,8,4,0,0,0,0] ![5,4,8,4,3,2,2,1]=true := by decide +kernel
def node6486 : Tree := .branch 3 4 node6484 node6485
theorem valid6486 : node6486.valid ![2,4,8,0,0,0,0,0] ![5,4,8,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6484,valid6485⟩
def node6487 : Tree := (.bad r3993)
theorem valid6487 : node6487.valid ![2,4,8,0,0,0,0,2] ![5,4,8,4,3,2,2,2]=true := by decide +kernel
def node6488 : Tree := .branch 7 2 node6486 node6487
theorem valid6488 : node6488.valid ![2,4,8,0,0,0,0,0] ![5,4,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6486,valid6487⟩
def node6489 : Tree := .branch 0 2 node6477 node6488
theorem valid6489 : node6489.valid ![1,4,8,0,0,0,0,0] ![5,4,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6477,valid6488⟩
def node6490 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1217)) (.bad r1426)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r2904))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1011)) (.bad r826))) (.bad r1218)) (.bad r1425))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1431))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r1432))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r1219)) (.bad r2906))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1223)) (.bad r1220)) (.bad r1429)) (.bad r1430))) (.bad r1428)) (.bad r2905)))
theorem valid6490 : node6490.valid ![1,4,9,0,0,0,0,0] ![1,4,9,3,2,2,1,1]=true := by decide +kernel
def node6491 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1228)) (.bad r1439)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1436)) (.bad r1438))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r1437)) (.bad r2908))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1230)) (.bad r1225)) (.bad r1434)) (.bad r2907))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 12 .skip (.bad r1444))) (.branch 2 12 (.branch 6 1 .skip (.bad r1030)) (.bad r1445))) (.branch 2 12 (.branch 5 1 (.branch 6 1 .skip (.bad r1232)) (.bad r1233)) (.bad r2911))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 13 .skip (.bad r1446)) (.bad r1235)) (.bad r1442)) (.bad r1443))) (.bad r1441)) (.bad r2910)) (.bad r2909))) (.bad r1440)) (.bad r1435))
theorem valid6491 : node6491.valid ![1,4,10,0,0,0,0,0] ![1,4,13,3,2,2,1,1]=true := by decide +kernel
def node6492 : Tree := .branch 2 10 node6490 node6491
theorem valid6492 : node6492.valid ![1,4,9,0,0,0,0,0] ![1,4,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6490,valid6491⟩
def node6493 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1217)) (.bad r1426)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2904)) (.bad r4001))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1218)) (.bad r1425)) (.bad r4000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1431))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r1432))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r1219)) (.bad r2906))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1220)) (.bad r1429)) (.bad r1430)) (.bad r4002))) (.bad r1428)) (.bad r2905)))
theorem valid6493 : node6493.valid ![2,4,9,0,0,0,0,0] ![2,4,9,3,2,2,1,1]=true := by decide +kernel
def node6494 : Tree := (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.branch 3 1 (.branch 0 5 .skip (.bad r6949)) (.bad r2905))) (.bad r4002))) (.branch 3 1 (.branch 4 1 .skip (.bad r4001)) (.bad r4754))) (.branch 4 1 (.branch 7 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r1432)) (.bad r5759))) (.bad r1425)) (.bad r4753))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5758))) (.branch 4 1 (.branch 0 5 .skip (.bad r6950)) (.bad r1430))) (.bad r1426)) (.bad r2906)) (.bad r2904)) (.bad r4000))) (.bad r4755)) (.bad r4752))
theorem valid6494 : node6494.valid ![3,4,9,0,0,0,0,0] ![5,4,9,3,2,2,1,1]=true := by decide +kernel
def node6495 : Tree := .branch 0 3 node6493 node6494
theorem valid6495 : node6495.valid ![2,4,9,0,0,0,0,0] ![5,4,9,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6493,valid6494⟩
def node6496 : Tree := (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r1438))) (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r2908))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1225)) (.bad r1434)) (.bad r4004))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1439)) (.bad r1436)) (.bad r1437)) (.bad r2907))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 12 .skip (.bad r1445))) (.branch 2 12 (.branch 5 1 .skip (.bad r1233)) (.bad r2911))) (.branch 2 12 (.branch 4 1 (.branch 5 1 .skip (.bad r1442)) (.bad r1443)) (.bad r4006))) (.bad r2910)) (.bad r2909)) (.bad r4005)))
theorem valid6496 : node6496.valid ![2,4,10,0,0,0,0,0] ![2,4,13,2,1,1,1,1]=true := by decide +kernel
def node6497 : Tree := (.branch 2 13 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 2 12 (.branch 2 11 (.branch 3 2 .skip (.branch 0 4 .skip (.bad r5761))) (.branch 3 2 (.branch 0 5 .skip (.bad r6952)) (.bad r2910))) (.bad r4006))) (.branch 0 4 (.branch 2 11 (.branch 3 1 .skip (.bad r1438)) (.bad r2909)) (.bad r5760))) (.branch 2 11 (.branch 3 1 (.branch 7 1 (.branch 0 5 .skip (.bad r6951)) (.bad r834)) (.bad r2908)) (.bad r4005))) (.branch 2 11 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1225)) (.bad r1434)) (.bad r4004)) (.bad r4757))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 11 .skip (.branch 0 4 (.branch 2 12 .skip (.bad r2911)) (.bad r5762))) (.bad r1436)) (.bad r1437)) (.bad r2907)) (.bad r4756))) (.bad r4758))
theorem valid6497 : node6497.valid ![3,4,10,0,0,0,0,0] ![5,4,13,2,1,1,1,1]=true := by decide +kernel
def node6498 : Tree := .branch 0 3 node6496 node6497
theorem valid6498 : node6498.valid ![2,4,10,0,0,0,0,0] ![5,4,13,2,1,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6496,valid6497⟩
def node6499 : Tree := (.bad r1440)
theorem valid6499 : node6499.valid ![2,4,10,3,0,0,0,0] ![5,4,13,3,1,1,1,1]=true := by decide +kernel
def node6500 : Tree := .branch 3 3 node6498 node6499
theorem valid6500 : node6500.valid ![2,4,10,0,0,0,0,0] ![5,4,13,3,1,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6498,valid6499⟩
def node6501 : Tree := (.bad r1435)
theorem valid6501 : node6501.valid ![2,4,10,0,0,2,0,0] ![5,4,13,3,1,2,1,1]=true := by decide +kernel
def node6502 : Tree := .branch 5 2 node6500 node6501
theorem valid6502 : node6502.valid ![2,4,10,0,0,0,0,0] ![5,4,13,3,1,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6500,valid6501⟩
def node6503 : Tree := (.bad r4003)
theorem valid6503 : node6503.valid ![2,4,10,0,2,0,0,0] ![5,4,13,3,2,2,1,1]=true := by decide +kernel
def node6504 : Tree := .branch 4 2 node6502 node6503
theorem valid6504 : node6504.valid ![2,4,10,0,0,0,0,0] ![5,4,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6502,valid6503⟩
def node6505 : Tree := .branch 2 10 node6495 node6504
theorem valid6505 : node6505.valid ![2,4,9,0,0,0,0,0] ![5,4,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6495,valid6504⟩
def node6506 : Tree := .branch 0 2 node6492 node6505
theorem valid6506 : node6506.valid ![1,4,9,0,0,0,0,0] ![5,4,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6492,valid6505⟩
def node6507 : Tree := (.bad r1433)
theorem valid6507 : node6507.valid ![1,4,9,4,0,0,0,0] ![5,4,13,4,2,2,1,1]=true := by decide +kernel
def node6508 : Tree := .branch 3 4 node6506 node6507
theorem valid6508 : node6508.valid ![1,4,9,0,0,0,0,0] ![5,4,13,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6506,valid6507⟩
def node6509 : Tree := (.bad r1427)
theorem valid6509 : node6509.valid ![1,4,9,0,3,0,0,0] ![5,4,13,4,3,2,1,1]=true := by decide +kernel
def node6510 : Tree := .branch 4 3 node6508 node6509
theorem valid6510 : node6510.valid ![1,4,9,0,0,0,0,0] ![5,4,13,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6508,valid6509⟩
def node6511 : Tree := (.bad r1018)
theorem valid6511 : node6511.valid ![1,4,9,0,0,0,0,2] ![5,4,13,4,3,2,1,2]=true := by decide +kernel
def node6512 : Tree := .branch 7 2 node6510 node6511
theorem valid6512 : node6512.valid ![1,4,9,0,0,0,0,0] ![5,4,13,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6510,valid6511⟩
def node6513 : Tree := (.bad r2903)
theorem valid6513 : node6513.valid ![1,4,9,0,0,0,2,0] ![5,4,13,4,3,2,2,2]=true := by decide +kernel
def node6514 : Tree := .branch 6 2 node6512 node6513
theorem valid6514 : node6514.valid ![1,4,9,0,0,0,0,0] ![5,4,13,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6512,valid6513⟩
def node6515 : Tree := .branch 2 9 node6489 node6514
theorem valid6515 : node6515.valid ![1,4,8,0,0,0,0,0] ![5,4,13,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6489,valid6514⟩
def node6516 : Tree := .branch 0 1 node6474 node6515
theorem valid6516 : node6516.valid ![0,4,8,0,0,0,0,0] ![5,4,13,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6474,valid6515⟩
def node6517 : Tree := (.bad r1216)
theorem valid6517 : node6517.valid ![0,4,8,5,0,0,0,0] ![5,4,13,5,3,2,2,2]=true := by decide +kernel
def node6518 : Tree := .branch 3 5 node6516 node6517
theorem valid6518 : node6518.valid ![0,4,8,0,0,0,0,0] ![5,4,13,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6516,valid6517⟩
def node6519 : Tree := (.bad r1210)
theorem valid6519 : node6519.valid ![0,4,8,0,4,0,0,0] ![5,4,13,5,4,2,2,2]=true := by decide +kernel
def node6520 : Tree := .branch 4 4 node6518 node6519
theorem valid6520 : node6520.valid ![0,4,8,0,0,0,0,0] ![5,4,13,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6518,valid6519⟩
def node6521 : Tree := (.bad r1415)
theorem valid6521 : node6521.valid ![0,4,8,0,0,3,0,0] ![5,4,13,5,4,3,2,2]=true := by decide +kernel
def node6522 : Tree := .branch 5 3 node6520 node6521
theorem valid6522 : node6522.valid ![0,4,8,0,0,0,0,0] ![5,4,13,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6520,valid6521⟩
def node6523 : Tree := .branch 2 8 node6461 node6522
theorem valid6523 : node6523.valid ![0,4,7,0,0,0,0,0] ![5,4,13,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6461,valid6522⟩
def node6524 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1202))) (.branch 5 2 (.branch 7 1 .skip (.bad r1398)) (.bad r1609))) (.bad r1003)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r1407)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1193)) (.bad r1611))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r802)) (.bad r1192))) (.bad r1005)) (.bad r1203))) (.bad r1191)) (.bad r1399)) (.bad r1610)))
theorem valid6524 : node6524.valid ![0,5,7,0,0,0,0,0] ![0,5,7,0,3,3,2,2]=true := by decide +kernel
def node6525 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1007))) (.branch 5 1 (.branch 6 1 .skip (.bad r1409)) (.bad r1614))) (.bad r1195)) (.bad r1408))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r806)) (.bad r1196))) (.bad r1008)) (.bad r1613))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1412)) (.bad r1414)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1411)) (.bad r1619))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r1197)) (.bad r1617)) (.bad r1620))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1413)) (.bad r1010)) (.bad r1410)) (.bad r1618))) (.bad r1009)) (.bad r1616))) (.bad r1006)) (.bad r1615)) (.bad r1204))
theorem valid6525 : node6525.valid ![0,5,7,1,0,0,0,0] ![0,5,7,4,3,3,2,2]=true := by decide +kernel
def node6526 : Tree := .branch 3 1 node6524 node6525
theorem valid6526 : node6526.valid ![0,5,7,0,0,0,0,0] ![0,5,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6524,valid6525⟩
def node6527 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1609)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1002)) (.bad r1398))) (.bad r1202))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1839))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r1840))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1407)) (.bad r1611)) (.bad r1837))) (.bad r1610)) (.bad r1838))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1408)) (.bad r1614)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1842)) (.bad r1844))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1409)) (.bad r1613)) (.bad r1843))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1619))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r1620))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r1410)) (.bad r1846))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1411)) (.bad r1617)) (.bad r1618)) (.bad r1847))) (.bad r1616)) (.bad r1845))) (.bad r1615)) (.bad r1841)))
theorem valid6527 : node6527.valid ![0,6,7,0,0,0,0,0] ![0,6,7,4,3,2,2,1]=true := by decide +kernel
def node6528 : Tree := (.branch 3 1 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1609)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1837))) (.branch 5 1 (.branch 6 1 .skip (.bad r1840)) (.bad r2033))) (.bad r1610)) (.bad r1838))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1202)) (.bad r1611))) (.bad r1839)) (.bad r2032))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1845)) (.bad r1847)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1844)) (.bad r2038))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1613)) (.bad r2036)) (.bad r2039))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1846)) (.bad r1842)) (.bad r1843)) (.bad r2037))) (.bad r1841)) (.bad r2035)))
theorem valid6528 : node6528.valid ![0,7,7,0,0,0,0,0] ![0,7,7,3,2,2,2,1]=true := by decide +kernel
def node6529 : Tree := (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 2 (.branch 3 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2442))) (.branch 4 2 (.branch 1 10 .skip (.bad r2599)) (.bad r2256))) (.bad r2258))) (.branch 3 1 (.branch 4 1 .skip (.bad r2253)) (.bad r2255))) (.branch 4 1 (.branch 7 1 (.branch 3 1 .skip (.branch 1 9 (.branch 3 2 .skip (.bad r2039)) (.bad r2443))) (.bad r2032)) (.bad r2254))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r2441))) (.branch 1 9 (.branch 4 1 .skip (.bad r2037)) (.bad r2444))) (.bad r2033)) (.bad r2257)) (.bad r2250)) (.bad r2251))) (.bad r2259)) (.bad r2249)) (.bad r2252))
theorem valid6529 : node6529.valid ![0,8,7,0,0,0,0,0] ![0,10,7,3,2,2,2,1]=true := by decide +kernel
def node6530 : Tree := .branch 1 8 node6528 node6529
theorem valid6530 : node6530.valid ![0,7,7,0,0,0,0,0] ![0,10,7,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6528,valid6529⟩
def node6531 : Tree := (.bad r2040)
theorem valid6531 : node6531.valid ![0,7,7,4,0,0,0,0] ![0,10,7,4,2,2,2,1]=true := by decide +kernel
def node6532 : Tree := .branch 3 4 node6530 node6531
theorem valid6532 : node6532.valid ![0,7,7,0,0,0,0,0] ![0,10,7,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6530,valid6531⟩
def node6533 : Tree := (.bad r2034)
theorem valid6533 : node6533.valid ![0,7,7,0,3,0,0,0] ![0,10,7,4,3,2,2,1]=true := by decide +kernel
def node6534 : Tree := .branch 4 3 node6532 node6533
theorem valid6534 : node6534.valid ![0,7,7,0,0,0,0,0] ![0,10,7,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6532,valid6533⟩
def node6535 : Tree := .branch 1 7 node6527 node6534
theorem valid6535 : node6535.valid ![0,6,7,0,0,0,0,0] ![0,10,7,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6527,valid6534⟩
def node6536 : Tree := (.bad r1836)
theorem valid6536 : node6536.valid ![0,6,7,0,0,3,0,0] ![0,10,7,4,3,3,2,1]=true := by decide +kernel
def node6537 : Tree := .branch 5 3 node6535 node6536
theorem valid6537 : node6537.valid ![0,6,7,0,0,0,0,0] ![0,10,7,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6535,valid6536⟩
def node6538 : Tree := (.bad r1835)
theorem valid6538 : node6538.valid ![0,6,7,0,0,0,0,2] ![0,10,7,4,3,3,2,2]=true := by decide +kernel
def node6539 : Tree := .branch 7 2 node6537 node6538
theorem valid6539 : node6539.valid ![0,6,7,0,0,0,0,0] ![0,10,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6537,valid6538⟩
def node6540 : Tree := .branch 1 6 node6526 node6539
theorem valid6540 : node6540.valid ![0,5,7,0,0,0,0,0] ![0,10,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6526,valid6539⟩
def node6541 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r1609))) (.bad r1003)) (.bad r1201))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3028))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r3029))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1407)) (.bad r1611)) (.bad r3026))) (.bad r1399)) (.bad r1610)) (.bad r3027)))
theorem valid6541 : node6541.valid ![1,5,7,0,0,0,0,0] ![1,5,7,0,3,2,2,2]=true := by decide +kernel
def node6542 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1408)) (.bad r1614)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3031)) (.bad r3033))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1409)) (.bad r1613)) (.bad r3032))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1619))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r1620))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r1410)) (.bad r3035))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1411)) (.bad r1617)) (.bad r1618)) (.bad r3036))) (.bad r1616)) (.bad r3034))) (.bad r1615)) (.bad r1204)) (.bad r3030))
theorem valid6542 : node6542.valid ![1,5,7,1,0,0,0,0] ![1,5,7,4,3,2,2,2]=true := by decide +kernel
def node6543 : Tree := .branch 3 1 node6541 node6542
theorem valid6543 : node6543.valid ![1,5,7,0,0,0,0,0] ![1,5,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6541,valid6542⟩
def node6544 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1609)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1002)) (.bad r1398))) (.bad r1202))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3028))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r3029))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1611)) (.bad r3026)) (.bad r4073))) (.bad r1610)) (.bad r3027))) (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r1201)) (.bad r5958))) (.bad r1609))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r1202)) (.bad r5959))) (.bad r4830))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5960))) (.bad r3028))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r3029))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1611)) (.bad r3026)) (.bad r4073))) (.bad r1610)) (.bad r3027))))
theorem valid6544 : node6544.valid ![2,5,7,0,0,0,0,0] ![5,5,7,0,3,2,2,1]=true := by decide +kernel
def node6545 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3033))) (.branch 4 1 (.branch 7 1 .skip (.bad r1613)) (.bad r4075))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1614)) (.bad r3031)) (.bad r3032))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1620))) (.branch 3 3 (.branch 6 1 .skip (.bad r1410)) (.bad r3035))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1617)) (.bad r1618)) (.bad r3036))) (.bad r3034)) (.bad r4076))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.branch 3 2 (.branch 0 5 .skip (.bad r7046)) (.bad r3034))) (.bad r3036))) (.branch 3 2 (.branch 4 1 .skip (.bad r3033)) (.bad r4076))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r1620)) (.bad r5962))) (.bad r1613)) (.bad r4075))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 2 (.branch 3 2 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5961))) (.branch 4 1 (.branch 0 5 .skip (.bad r7047)) (.bad r1618))) (.bad r1614)) (.bad r3035)) (.bad r3031)) (.bad r3032))) (.bad r4831))) (.bad r1615)) (.bad r3030)) (.bad r4074))
theorem valid6545 : node6545.valid ![2,5,7,1,0,0,0,0] ![5,5,7,4,3,2,2,1]=true := by decide +kernel
def node6546 : Tree := .branch 3 1 node6544 node6545
theorem valid6546 : node6546.valid ![2,5,7,0,0,0,0,0] ![5,5,7,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6544,valid6545⟩
def node6547 : Tree := (.bad r4072)
theorem valid6547 : node6547.valid ![2,5,7,0,0,0,0,2] ![5,5,7,4,3,2,2,2]=true := by decide +kernel
def node6548 : Tree := .branch 7 2 node6546 node6547
theorem valid6548 : node6548.valid ![2,5,7,0,0,0,0,0] ![5,5,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6546,valid6547⟩
def node6549 : Tree := .branch 0 2 node6543 node6548
theorem valid6549 : node6549.valid ![1,5,7,0,0,0,0,0] ![5,5,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6543,valid6548⟩
def node6550 : Tree := (.branch 3 1 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1609)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1837))) (.branch 5 1 (.branch 6 1 .skip (.bad r1840)) (.bad r3161))) (.bad r1610)) (.bad r1838))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1202)) (.bad r1611))) (.bad r1839)) (.bad r3160))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1845)) (.bad r1847)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1844)) (.bad r3166))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1613)) (.bad r3164)) (.bad r3167))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1846)) (.bad r1842)) (.bad r1843)) (.bad r3165))) (.bad r1841)) (.bad r3163)))
theorem valid6550 : node6550.valid ![1,6,7,0,0,0,0,0] ![1,6,7,3,2,2,2,1]=true := by decide +kernel
def node6551 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1838)) (.bad r2033)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3290)) (.bad r3292))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1840)) (.bad r2032)) (.bad r3291))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r2038))) (.branch 3 2 (.branch 7 1 .skip (.bad r1613)) (.bad r2039))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1842)) (.bad r1843)) (.bad r3294))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1847)) (.bad r1844)) (.bad r2036)) (.bad r2037))) (.bad r2035)) (.bad r3293)))
theorem valid6551 : node6551.valid ![1,7,7,0,0,0,0,0] ![1,7,7,3,2,2,1,1]=true := by decide +kernel
def node6552 : Tree := (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r2256)) (.bad r2258)))) (.branch 4 2 (.branch 3 1 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 2 .skip (.bad r2600))) (.bad r3470))) (.bad r2442))) (.branch 3 1 (.branch 4 1 (.branch 1 10 .skip (.bad r2598)) (.bad r2253)) (.bad r2255))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r2032)) (.bad r2254)) (.bad r3387))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 1 9 (.branch 3 2 .skip (.bad r2257)) (.bad r2444))) (.bad r2250)) (.bad r2251)) (.bad r3386))) (.bad r2259)) (.bad r2252))
theorem valid6552 : node6552.valid ![1,8,7,0,0,0,0,0] ![1,10,7,3,2,2,1,1]=true := by decide +kernel
def node6553 : Tree := .branch 1 8 node6551 node6552
theorem valid6553 : node6553.valid ![1,7,7,0,0,0,0,0] ![1,10,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6551,valid6552⟩
def node6554 : Tree := (.bad r3289)
theorem valid6554 : node6554.valid ![1,7,7,0,0,0,2,0] ![1,10,7,3,2,2,2,1]=true := by decide +kernel
def node6555 : Tree := .branch 6 2 node6553 node6554
theorem valid6555 : node6555.valid ![1,7,7,0,0,0,0,0] ![1,10,7,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6553,valid6554⟩
def node6556 : Tree := .branch 1 7 node6550 node6555
theorem valid6556 : node6556.valid ![1,6,7,0,0,0,0,0] ![1,10,7,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6550,valid6555⟩
def node6557 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1838)) (.bad r3161)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1839)) (.bad r4142))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1609)) (.bad r1837))) (.bad r1840)) (.bad r3160))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1845)) (.bad r1847)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1844)) (.bad r3166))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1613)) (.bad r3164)) (.bad r3167))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1846)) (.bad r1842)) (.bad r1843)) (.bad r3165))) (.bad r3163)))
theorem valid6557 : node6557.valid ![2,6,7,0,0,0,0,0] ![2,6,7,3,2,2,1,1]=true := by decide +kernel
def node6558 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1838)) (.bad r2033)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r2252)) (.bad r3386))) (.bad r4282))) (.branch 4 1 (.branch 5 1 .skip (.bad r3290)) (.bad r3292))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1840)) (.bad r2254))) (.bad r2032)) (.bad r3291))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 1 8 .skip (.bad r2259))) (.branch 1 8 (.branch 3 2 .skip (.bad r2038)) (.bad r2255))) (.branch 1 8 (.branch 3 2 (.branch 7 1 .skip (.bad r1613)) (.bad r2039)) (.bad r3387))) (.branch 1 8 (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1842)) (.bad r1843)) (.bad r3294)) (.bad r4283))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 .skip (.bad r3470)) (.bad r1844)) (.bad r2036)) (.bad r2037)) (.bad r4206))) (.bad r2035)) (.bad r3293)))
theorem valid6558 : node6558.valid ![2,7,7,0,0,0,0,0] ![2,9,7,3,2,2,1,1]=true := by decide +kernel
def node6559 : Tree := .branch 1 7 node6557 node6558
theorem valid6559 : node6559.valid ![2,6,7,0,0,0,0,0] ![2,9,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6557,valid6558⟩
def node6560 : Tree := (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1838)) (.bad r3161)))) (.branch 5 2 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r2033))) (.branch 4 2 (.branch 5 1 .skip (.bad r3386)) (.bad r4282)))) (.bad r5014))) (.branch 1 8 (.branch 5 2 (.branch 4 1 .skip (.branch 0 5 (.branch 5 1 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r3161)) (.bad r6291))) (.branch 1 7 (.branch 5 1 .skip (.bad r7122)) .skip))) (.bad r6143)) .skip)) (.branch 4 1 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r4142)) (.bad r4919))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1840)) (.bad r5015)) (.bad r6144))) (.bad r3160)) (.bad r4918)))
theorem valid6560 : node6560.valid ![3,6,7,0,0,0,0,0] ![5,8,7,0,2,2,1,1]=true := by decide +kernel
def node6561 : Tree := (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 3 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 7 (.branch 0 5 .skip (.bad r7124)) (.bad r5017)))) (.branch 0 4 (.branch 1 7 (.branch 3 2 .skip (.bad r3166)) (.bad r5016)) (.bad r6145))) (.branch 3 2 (.branch 7 1 (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3387)) (.bad r6293))) (.bad r7123)) (.bad r1613)) (.bad r3167))) (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4283)) (.bad r6294))) (.bad r1842)) (.bad r1843)) (.bad r4921))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 3 2 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4206)) (.bad r6146))) (.bad r1847)) (.bad r1844)) (.bad r3164)) (.bad r3165))) (.bad r3163)) (.bad r4920))
theorem valid6561 : node6561.valid ![3,6,7,1,0,0,0,0] ![5,8,7,3,2,2,1,1]=true := by decide +kernel
def node6562 : Tree := .branch 3 1 node6560 node6561
theorem valid6562 : node6562.valid ![3,6,7,0,0,0,0,0] ![5,8,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6560,valid6561⟩
def node6563 : Tree := .skip
theorem valid6563 : node6563.valid ![3,9,7,0,0,0,0,0] ![5,9,7,3,2,2,1,1]=true := by decide +kernel
def node6564 : Tree := .branch 1 9 node6562 node6563
theorem valid6564 : node6564.valid ![3,6,7,0,0,0,0,0] ![5,9,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6562,valid6563⟩
def node6565 : Tree := .branch 0 3 node6559 node6564
theorem valid6565 : node6565.valid ![2,6,7,0,0,0,0,0] ![5,9,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6559,valid6564⟩
def node6566 : Tree := .skip
theorem valid6566 : node6566.valid ![2,10,7,0,0,0,0,0] ![5,10,7,3,2,2,1,1]=true := by decide +kernel
def node6567 : Tree := .branch 1 10 node6565 node6566
theorem valid6567 : node6567.valid ![2,6,7,0,0,0,0,0] ![5,10,7,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6565,valid6566⟩
def node6568 : Tree := (.bad r4141)
theorem valid6568 : node6568.valid ![2,6,7,0,0,0,2,0] ![5,10,7,3,2,2,2,1]=true := by decide +kernel
def node6569 : Tree := .branch 6 2 node6567 node6568
theorem valid6569 : node6569.valid ![2,6,7,0,0,0,0,0] ![5,10,7,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6567,valid6568⟩

end
end Profile61

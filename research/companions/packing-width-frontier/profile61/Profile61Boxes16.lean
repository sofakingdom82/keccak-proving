import Profile61Boxes15
import Profile61Rows0
import Profile61Rows1
import Profile61Rows23
import Profile61Rows28
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1440 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r126)) (.bad r146))) (.bad r148))) (.bad r259))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r126)) (.bad r146))) (.bad r148))) (.bad r259))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r259)))))
theorem valid1440 : node1440.valid ![1,0,1,4,0,0,0,0] ![5,0,1,4,0,3,3,2]=true := by decide +kernel
def node1441 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r263))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 4 4 (.branch 6 1 .skip (.bad r156)) (.bad r264))) (.bad r157))) (.bad r155)) (.bad r153)) (.bad r262)))
theorem valid1441 : node1441.valid ![1,0,1,4,1,0,0,0] ![1,0,1,4,5,3,2,2]=true := by decide +kernel
def node1442 : Tree := (.branch 4 2 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 5 2 (.branch 7 1 .skip (.bad r150)) (.bad r261))) (.bad r132)) (.bad r151)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r137))) (.bad r263))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r264))) (.bad r157))) (.branch 4 5 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r264)))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r263))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r4359))) (.bad r155)) (.bad r153)) (.bad r262)))
theorem valid1442 : node1442.valid ![2,0,1,4,1,0,0,0] ![5,0,1,4,5,3,2,2]=true := by decide +kernel
def node1443 : Tree := .branch 0 2 node1441 node1442
theorem valid1443 : node1443.valid ![1,0,1,4,1,0,0,0] ![5,0,1,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1441,valid1442⟩
def node1444 : Tree := (.bad r149)
theorem valid1444 : node1444.valid ![1,0,1,4,1,0,3,0] ![5,0,1,4,5,3,3,2]=true := by decide +kernel
def node1445 : Tree := .branch 6 3 node1443 node1444
theorem valid1445 : node1445.valid ![1,0,1,4,1,0,0,0] ![5,0,1,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1443,valid1444⟩
def node1446 : Tree := .branch 4 1 node1440 node1445
theorem valid1446 : node1446.valid ![1,0,1,4,0,0,0,0] ![5,0,1,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1440,valid1445⟩
def node1447 : Tree := .branch 0 1 node1439 node1446
theorem valid1447 : node1447.valid ![0,0,1,4,0,0,0,0] ![5,0,1,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1439,valid1446⟩
def node1448 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r164)) (.bad r266))) (.bad r265))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r167)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r172)) (.bad r269))) (.branch 6 1 (.branch 7 1 .skip (.bad r170)) (.bad r171))) (.bad r169)) (.bad r268))) (.bad r168)) (.bad r166)))
theorem valid1448 : node1448.valid ![0,0,1,5,0,0,0,0] ![0,0,1,5,4,3,2,2]=true := by decide +kernel
def node1449 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r183))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r273))) (.branch 5 1 (.branch 7 1 .skip (.bad r178)) (.bad r272))) (.bad r179))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 2 .skip (.bad r277)) (.bad r276))) (.branch 7 1 (.branch 4 2 (.branch 5 2 .skip (.bad r177)) (.bad r190)) (.bad r185))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.branch 4 1 .skip (.bad r284))) (.branch 3 9 (.branch 4 1 .skip (.bad r195)) (.bad r282))) (.branch 3 9 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r280)) (.bad r283))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r281))) (.bad r279))) (.bad r278)) (.bad r275))) (.bad r274)) (.bad r271)) (.bad r270))
theorem valid1449 : node1449.valid ![0,0,1,6,0,0,0,0] ![0,0,1,10,4,3,2,2]=true := by decide +kernel
def node1450 : Tree := .branch 3 6 node1448 node1449
theorem valid1450 : node1450.valid ![0,0,1,5,0,0,0,0] ![0,0,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1448,valid1449⟩
def node1451 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r164)) (.bad r266))) (.bad r265))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r167)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r172)) (.bad r269))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170)) (.bad r171))) (.bad r169)) (.bad r268))) (.bad r168)) (.bad r166)))
theorem valid1451 : node1451.valid ![1,0,1,5,0,0,0,0] ![1,0,1,5,4,3,2,2]=true := by decide +kernel
def node1452 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r266))) (.bad r163)) (.bad r265))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r266))) (.bad r163)) (.bad r265))))
theorem valid1452 : node1452.valid ![2,0,1,5,0,0,0,0] ![5,0,1,5,0,3,2,2]=true := by decide +kernel
def node1453 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r269))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170)) (.bad r171))) (.bad r169)) (.bad r268))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r172))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r269))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r170)) (.bad r171)) (.bad r4360))) (.bad r169)) (.bad r268)))) (.bad r168)) (.bad r166))
theorem valid1453 : node1453.valid ![2,0,1,5,1,0,0,0] ![5,0,1,5,4,3,2,2]=true := by decide +kernel
def node1454 : Tree := .branch 4 1 node1452 node1453
theorem valid1454 : node1454.valid ![2,0,1,5,0,0,0,0] ![5,0,1,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1452,valid1453⟩
def node1455 : Tree := .branch 0 2 node1451 node1454
theorem valid1455 : node1455.valid ![1,0,1,5,0,0,0,0] ![5,0,1,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1451,valid1454⟩
def node1456 : Tree := (.branch 3 7 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r181))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r273))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r182)) (.bad r178)) (.bad r272))) (.bad r179))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r277))) (.branch 5 1 (.branch 4 2 .skip (.bad r189)) (.bad r276))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r187))) (.bad r190)) (.bad r185))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 9 .skip (.bad r201))) (.branch 3 9 (.branch 4 1 .skip (.bad r195)) (.bad r282))) (.branch 3 9 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r280)) (.bad r283))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r281))) (.bad r279))) (.bad r278)) (.bad r275)))
theorem valid1456 : node1456.valid ![1,0,1,6,0,0,0,0] ![1,0,1,10,3,2,2,1]=true := by decide +kernel
def node1457 : Tree := (.branch 0 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r181)) (.bad r183)))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r273))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r182)) (.bad r178)) (.bad r272))) (.bad r179))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r273))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r4362))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r272))) (.bad r179)) (.bad r4361))))
theorem valid1457 : node1457.valid ![2,0,1,6,0,0,0,0] ![5,0,1,6,3,2,2,1]=true := by decide +kernel
def node1458 : Tree := (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r188))) (.branch 5 1 (.branch 4 2 .skip (.bad r189)) (.bad r276))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r187))) (.bad r190)) (.bad r185))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r283))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r3540))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r280)) (.bad r281))) (.bad r279)) (.bad r3539)))
theorem valid1458 : node1458.valid ![2,0,1,7,0,0,0,0] ![2,0,1,10,2,2,1,1]=true := by decide +kernel
def node1459 : Tree := (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r277)))) (.branch 4 1 (.branch 5 1 .skip (.bad r276)) (.bad r4364))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r4363))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 9 .skip (.bad r282))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r283))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r3540))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r284)) (.bad r195)) (.bad r280)) (.bad r281))) (.bad r279)) (.bad r3539)))
theorem valid1459 : node1459.valid ![3,0,1,7,0,0,0,0] ![5,0,1,10,2,2,1,1]=true := by decide +kernel
def node1460 : Tree := .branch 0 3 node1458 node1459
theorem valid1460 : node1460.valid ![2,0,1,7,0,0,0,0] ![5,0,1,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1458,valid1459⟩
def node1461 : Tree := (.bad r278)
theorem valid1461 : node1461.valid ![2,0,1,7,3,0,0,0] ![5,0,1,10,3,2,1,1]=true := by decide +kernel
def node1462 : Tree := .branch 4 3 node1460 node1461
theorem valid1462 : node1462.valid ![2,0,1,7,0,0,0,0] ![5,0,1,10,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1460,valid1461⟩
def node1463 : Tree := (.bad r275)
theorem valid1463 : node1463.valid ![2,0,1,7,0,0,2,0] ![5,0,1,10,3,2,2,1]=true := by decide +kernel
def node1464 : Tree := .branch 6 2 node1462 node1463
theorem valid1464 : node1464.valid ![2,0,1,7,0,0,0,0] ![5,0,1,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1462,valid1463⟩
def node1465 : Tree := .branch 3 7 node1457 node1464
theorem valid1465 : node1465.valid ![2,0,1,6,0,0,0,0] ![5,0,1,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1457,valid1464⟩
def node1466 : Tree := .branch 0 2 node1456 node1465
theorem valid1466 : node1466.valid ![1,0,1,6,0,0,0,0] ![5,0,1,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1456,valid1465⟩
def node1467 : Tree := (.bad r274)
theorem valid1467 : node1467.valid ![1,0,1,6,4,0,0,0] ![5,0,1,10,4,2,2,1]=true := by decide +kernel
def node1468 : Tree := .branch 4 4 node1466 node1467
theorem valid1468 : node1468.valid ![1,0,1,6,0,0,0,0] ![5,0,1,10,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1466,valid1467⟩
def node1469 : Tree := (.bad r271)
theorem valid1469 : node1469.valid ![1,0,1,6,0,3,0,0] ![5,0,1,10,4,3,2,1]=true := by decide +kernel
def node1470 : Tree := .branch 5 3 node1468 node1469
theorem valid1470 : node1470.valid ![1,0,1,6,0,0,0,0] ![5,0,1,10,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1468,valid1469⟩
def node1471 : Tree := (.bad r270)
theorem valid1471 : node1471.valid ![1,0,1,6,0,0,0,2] ![5,0,1,10,4,3,2,2]=true := by decide +kernel
def node1472 : Tree := .branch 7 2 node1470 node1471
theorem valid1472 : node1472.valid ![1,0,1,6,0,0,0,0] ![5,0,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1470,valid1471⟩
def node1473 : Tree := .branch 3 6 node1455 node1472
theorem valid1473 : node1473.valid ![1,0,1,5,0,0,0,0] ![5,0,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1455,valid1472⟩
def node1474 : Tree := .branch 0 1 node1450 node1473
theorem valid1474 : node1474.valid ![0,0,1,5,0,0,0,0] ![5,0,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1450,valid1473⟩
def node1475 : Tree := (.bad r174)
theorem valid1475 : node1475.valid ![0,0,1,5,5,0,0,0] ![5,0,1,10,5,3,2,2]=true := by decide +kernel
def node1476 : Tree := .branch 4 5 node1474 node1475
theorem valid1476 : node1476.valid ![0,0,1,5,0,0,0,0] ![5,0,1,10,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1474,valid1475⟩
def node1477 : Tree := (.bad r162)
theorem valid1477 : node1477.valid ![0,0,1,5,0,0,3,0] ![5,0,1,10,5,3,3,2]=true := by decide +kernel
def node1478 : Tree := .branch 6 3 node1476 node1477
theorem valid1478 : node1478.valid ![0,0,1,5,0,0,0,0] ![5,0,1,10,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1476,valid1477⟩
def node1479 : Tree := .branch 3 5 node1447 node1478
theorem valid1479 : node1479.valid ![0,0,1,4,0,0,0,0] ![5,0,1,10,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1447,valid1478⟩
def node1480 : Tree := (.bad r260)
theorem valid1480 : node1480.valid ![0,0,1,4,0,4,0,0] ![5,0,1,10,5,4,3,2]=true := by decide +kernel
def node1481 : Tree := .branch 5 4 node1479 node1480
theorem valid1481 : node1481.valid ![0,0,1,4,0,0,0,0] ![5,0,1,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1479,valid1480⟩
def node1482 : Tree := .branch 3 4 node1438 node1481
theorem valid1482 : node1482.valid ![0,0,1,3,0,0,0,0] ![5,0,1,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1438,valid1481⟩
def node1483 : Tree := (.bad r257)
theorem valid1483 : node1483.valid ![0,0,1,3,6,0,0,0] ![5,0,1,10,6,4,3,2]=true := by decide +kernel
def node1484 : Tree := .branch 4 6 node1482 node1483
theorem valid1484 : node1484.valid ![0,0,1,3,0,0,0,0] ![5,0,1,10,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1482,valid1483⟩
def node1485 : Tree := (.bad r248)
theorem valid1485 : node1485.valid ![0,0,1,3,0,0,0,3] ![5,0,1,10,6,4,3,3]=true := by decide +kernel
def node1486 : Tree := .branch 7 3 node1484 node1485
theorem valid1486 : node1486.valid ![0,0,1,3,0,0,0,0] ![5,0,1,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1484,valid1485⟩
def node1487 : Tree := .branch 3 3 node1425 node1486
theorem valid1487 : node1487.valid ![0,0,1,2,0,0,0,0] ![5,0,1,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1425,valid1486⟩
def node1488 : Tree := (.bad r123)
theorem valid1488 : node1488.valid ![0,0,1,2,7,0,0,0] ![5,0,1,10,7,4,3,3]=true := by decide +kernel
def node1489 : Tree := .branch 4 7 node1487 node1488
theorem valid1489 : node1489.valid ![0,0,1,2,0,0,0,0] ![5,0,1,10,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1487,valid1488⟩
def node1490 : Tree := (.bad r240)
theorem valid1490 : node1490.valid ![0,0,1,2,0,5,0,0] ![5,0,1,10,7,5,3,3]=true := by decide +kernel
def node1491 : Tree := .branch 5 5 node1489 node1490
theorem valid1491 : node1491.valid ![0,0,1,2,0,0,0,0] ![5,0,1,10,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1489,valid1490⟩
def node1492 : Tree := (.bad r237)
theorem valid1492 : node1492.valid ![0,0,1,2,0,0,4,0] ![5,0,1,10,7,5,4,3]=true := by decide +kernel
def node1493 : Tree := .branch 6 4 node1491 node1492
theorem valid1493 : node1493.valid ![0,0,1,2,0,0,0,0] ![5,0,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1491,valid1492⟩
def node1494 : Tree := .branch 3 2 node1410 node1493
theorem valid1494 : node1494.valid ![0,0,1,1,0,0,0,0] ![5,0,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1410,valid1493⟩
def node1495 : Tree := .branch 3 1 node1389 node1494
theorem valid1495 : node1495.valid ![0,0,1,0,0,0,0,0] ![5,0,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1389,valid1494⟩
def node1496 : Tree := (.branch 5 1 (.branch 7 3 .skip (.branch 6 2 .skip (.bad r2))) (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.bad r207)))
theorem valid1496 : node1496.valid ![0,1,1,0,0,0,0,0] ![0,1,1,0,0,5,4,3]=true := by decide +kernel
def node1497 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r7))) (.branch 7 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 7 1 .skip (.bad r13)) (.bad r17))) (.bad r19))) (.bad r209)))) (.bad r10)))) (.bad r207)))
theorem valid1497 : node1497.valid ![1,1,1,0,0,0,0,0] ![5,1,1,0,0,5,4,3]=true := by decide +kernel
def node1498 : Tree := .branch 0 1 node1496 node1497
theorem valid1498 : node1498.valid ![0,1,1,0,0,0,0,0] ![5,1,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1496,valid1497⟩
def node1499 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid1499 : node1499.valid ![0,1,1,0,1,0,0,0] ![0,1,1,0,1,5,4,3]=true := by decide +kernel
def node1500 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24)))
theorem valid1500 : node1500.valid ![1,1,1,0,1,0,0,0] ![5,1,1,0,1,5,4,3]=true := by decide +kernel
def node1501 : Tree := .branch 0 1 node1499 node1500
theorem valid1501 : node1501.valid ![0,1,1,0,1,0,0,0] ![5,1,1,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1499,valid1500⟩
def node1502 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58))) (.branch 5 1 (.branch 7 1 .skip (.bad r56)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1502 : node1502.valid ![0,1,1,0,2,0,0,0] ![0,1,1,0,7,4,3,2]=true := by decide +kernel
def node1503 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215)))) (.bad r37))))
theorem valid1503 : node1503.valid ![1,1,1,0,2,0,0,0] ![5,1,1,0,2,4,3,2]=true := by decide +kernel
def node1504 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58))) (.branch 5 1 (.branch 7 1 .skip (.bad r56)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219)))
theorem valid1504 : node1504.valid ![1,1,1,0,3,0,0,0] ![1,1,1,0,7,3,2,2]=true := by decide +kernel
def node1505 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r218))) (.bad r45))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))))
theorem valid1505 : node1505.valid ![2,1,1,0,3,0,0,0] ![5,1,1,0,3,3,2,2]=true := by decide +kernel
def node1506 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r64))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 .skip (.bad r56)) (.bad r221))) (.bad r57))) (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r61)) (.bad r64)))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r221))) (.bad r57)))) (.bad r220)) (.bad r219))
theorem valid1506 : node1506.valid ![2,1,1,0,4,0,0,0] ![5,1,1,0,7,3,2,2]=true := by decide +kernel
def node1507 : Tree := .branch 4 4 node1505 node1506
theorem valid1507 : node1507.valid ![2,1,1,0,3,0,0,0] ![5,1,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1505,valid1506⟩
def node1508 : Tree := .branch 0 2 node1504 node1507
theorem valid1508 : node1508.valid ![1,1,1,0,3,0,0,0] ![5,1,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1504,valid1507⟩
def node1509 : Tree := (.bad r49)
theorem valid1509 : node1509.valid ![1,1,1,0,3,4,0,0] ![5,1,1,0,7,4,2,2]=true := by decide +kernel
def node1510 : Tree := .branch 5 4 node1508 node1509
theorem valid1510 : node1510.valid ![1,1,1,0,3,0,0,0] ![5,1,1,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1508,valid1509⟩
def node1511 : Tree := (.bad r217)
theorem valid1511 : node1511.valid ![1,1,1,0,3,0,3,0] ![5,1,1,0,7,4,3,2]=true := by decide +kernel
def node1512 : Tree := .branch 6 3 node1510 node1511
theorem valid1512 : node1512.valid ![1,1,1,0,3,0,0,0] ![5,1,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1510,valid1511⟩
def node1513 : Tree := .branch 4 3 node1503 node1512
theorem valid1513 : node1513.valid ![1,1,1,0,2,0,0,0] ![5,1,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1503,valid1512⟩
def node1514 : Tree := .branch 0 1 node1502 node1513
theorem valid1514 : node1514.valid ![0,1,1,0,2,0,0,0] ![5,1,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1502,valid1513⟩
def node1515 : Tree := (.bad r41)
theorem valid1515 : node1515.valid ![0,1,1,0,2,5,0,0] ![5,1,1,0,7,5,3,2]=true := by decide +kernel
def node1516 : Tree := .branch 5 5 node1514 node1515
theorem valid1516 : node1516.valid ![0,1,1,0,2,0,0,0] ![5,1,1,0,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1514,valid1515⟩
def node1517 : Tree := (.bad r34)
theorem valid1517 : node1517.valid ![0,1,1,0,2,0,4,0] ![5,1,1,0,7,5,4,2]=true := by decide +kernel
def node1518 : Tree := .branch 6 4 node1516 node1517
theorem valid1518 : node1518.valid ![0,1,1,0,2,0,0,0] ![5,1,1,0,7,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1516,valid1517⟩
def node1519 : Tree := (.bad r214)
theorem valid1519 : node1519.valid ![0,1,1,0,2,0,0,3] ![5,1,1,0,7,5,4,3]=true := by decide +kernel
def node1520 : Tree := .branch 7 3 node1518 node1519
theorem valid1520 : node1520.valid ![0,1,1,0,2,0,0,0] ![5,1,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1518,valid1519⟩
def node1521 : Tree := .branch 4 2 node1501 node1520
theorem valid1521 : node1521.valid ![0,1,1,0,1,0,0,0] ![5,1,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1501,valid1520⟩
def node1522 : Tree := .branch 4 1 node1498 node1521
theorem valid1522 : node1522.valid ![0,1,1,0,0,0,0,0] ![5,1,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1498,valid1521⟩
def node1523 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.bad r207)))
theorem valid1523 : node1523.valid ![0,2,1,0,0,0,0,0] ![0,2,1,0,0,5,4,3]=true := by decide +kernel
def node1524 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r209)))) (.bad r10)))) (.bad r207)))
theorem valid1524 : node1524.valid ![1,2,1,0,0,0,0,0] ![5,2,1,0,0,5,4,3]=true := by decide +kernel
def node1525 : Tree := .branch 0 1 node1523 node1524
theorem valid1525 : node1525.valid ![0,2,1,0,0,0,0,0] ![5,2,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1523,valid1524⟩
def node1526 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid1526 : node1526.valid ![0,2,1,0,1,0,0,0] ![0,2,1,0,1,5,4,3]=true := by decide +kernel
def node1527 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 4 (.branch 7 1 .skip (.bad r29)) (.bad r213))) (.bad r28)) (.bad r30)))) (.bad r27)))) (.bad r25)) (.bad r24)))
theorem valid1527 : node1527.valid ![1,2,1,0,1,0,0,0] ![5,2,1,0,1,5,4,3]=true := by decide +kernel
def node1528 : Tree := .branch 0 1 node1526 node1527
theorem valid1528 : node1528.valid ![0,2,1,0,1,0,0,0] ![5,2,1,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1526,valid1527⟩
def node1529 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r218))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r64))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 .skip (.bad r56)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1529 : node1529.valid ![0,2,1,0,2,0,0,0] ![0,2,1,0,7,4,3,2]=true := by decide +kernel

end
end Profile61

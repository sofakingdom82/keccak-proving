import Profile60Boxes15
import Profile60Rows0
import Profile60Rows1
import Profile60Rows13
import Profile60Rows16
import Profile60Rows2
import Profile60Rows20
import Profile60Rows3
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1440 : Tree := (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r113))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 4 .skip (.bad r153)) (.bad r186))) (.bad r152))) (.bad r185)))
theorem valid1440 : node1440.valid ![0,0,3,3,0,0,0] ![0,0,3,3,4,3,2]=true := by decide +kernel
def node1441 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r113))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r115))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r186))) (.bad r152))) (.bad r185))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r153)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r186))) (.bad r152))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r116))) (.branch 6 1 (.branch 4 4 .skip (.bad r153)) (.bad r186))) (.bad r152)) (.bad r2500)))) (.bad r185))))
theorem valid1441 : node1441.valid ![1,0,3,3,0,0,0] ![5,0,3,3,4,3,2]=true := by decide +kernel
def node1442 : Tree := .branch 0 1 node1440 node1441
theorem valid1442 : node1442.valid ![0,0,3,3,0,0,0] ![5,0,3,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1440,valid1441⟩
def node1443 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r63)) (.bad r155))) (.bad r190))) (.bad r189))) (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r193)) (.bad r194))) (.bad r122)) (.bad r192))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r161))) (.bad r197))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r199))) (.branch 3 8 (.branch 6 1 .skip (.bad r164)) (.bad r200))) (.bad r198))) (.bad r162)) (.bad r160)) (.bad r196))) (.bad r157)))
theorem valid1443 : node1443.valid ![0,0,3,4,0,0,0] ![0,0,3,9,3,3,2]=true := by decide +kernel
def node1444 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r118)) (.bad r190))) (.bad r189))) (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r193)) (.bad r194))) (.bad r122)) (.bad r192))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 3 8 .skip (.bad r200)) (.bad r197))) (.branch 6 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r161)) (.bad r165))) (.bad r199)) (.bad r195))) (.bad r162)) (.bad r160)) (.bad r196))) (.bad r157)))
theorem valid1444 : node1444.valid ![1,0,3,4,0,0,0] ![1,0,3,8,3,3,2]=true := by decide +kernel
def node1445 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r155))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r156))) (.bad r118)) (.bad r189))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r190)))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r2503))) (.bad r189))) (.bad r2502)))
theorem valid1445 : node1445.valid ![2,0,3,4,0,0,0] ![5,0,3,4,3,3,2]=true := by decide +kernel
def node1446 : Tree := (.branch 4 3 (.branch 5 3 (.branch 0 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r122)) (.bad r158)) (.bad r193))) (.bad r192))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 7 .skip (.bad r198))) (.branch 3 7 (.branch 4 1 .skip (.bad r197)) (.bad r2009))) (.branch 4 1 (.branch 6 1 .skip (.bad r195)) (.bad r2008))) (.bad r160)) (.bad r196))) (.branch 6 2 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r192)) (.bad r194)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r158))) (.bad r193))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r198)) (.bad r200)))) (.branch 3 7 (.branch 4 1 .skip (.bad r197)) (.bad r2009))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r199)) (.bad r195)) (.bad r2008))) (.bad r196))) (.bad r2504))) (.bad r157)) (.bad r2007))
theorem valid1446 : node1446.valid ![2,0,3,5,0,0,0] ![5,0,3,8,3,3,2]=true := by decide +kernel
def node1447 : Tree := .branch 3 5 node1445 node1446
theorem valid1447 : node1447.valid ![2,0,3,4,0,0,0] ![5,0,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1445,valid1446⟩
def node1448 : Tree := .branch 0 2 node1444 node1447
theorem valid1448 : node1448.valid ![1,0,3,4,0,0,0] ![5,0,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1444,valid1447⟩
def node1449 : Tree := (.bad r1454)
theorem valid1449 : node1449.valid ![1,0,3,9,0,0,0] ![5,0,3,9,3,3,2]=true := by decide +kernel
def node1450 : Tree := .branch 3 9 node1448 node1449
theorem valid1450 : node1450.valid ![1,0,3,4,0,0,0] ![5,0,3,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1448,valid1449⟩
def node1451 : Tree := .branch 0 1 node1443 node1450
theorem valid1451 : node1451.valid ![0,0,3,4,0,0,0] ![5,0,3,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1443,valid1450⟩
def node1452 : Tree := (.bad r191)
theorem valid1452 : node1452.valid ![0,0,3,4,4,0,0] ![5,0,3,9,4,3,2]=true := by decide +kernel
def node1453 : Tree := .branch 4 4 node1451 node1452
theorem valid1453 : node1453.valid ![0,0,3,4,0,0,0] ![5,0,3,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1451,valid1452⟩
def node1454 : Tree := .branch 3 4 node1442 node1453
theorem valid1454 : node1454.valid ![0,0,3,3,0,0,0] ![5,0,3,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1442,valid1453⟩
def node1455 : Tree := (.bad r187)
theorem valid1455 : node1455.valid ![0,0,3,3,5,0,0] ![5,0,3,9,5,3,2]=true := by decide +kernel
def node1456 : Tree := .branch 4 5 node1454 node1455
theorem valid1456 : node1456.valid ![0,0,3,3,0,0,0] ![5,0,3,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1454,valid1455⟩
def node1457 : Tree := (.bad r150)
theorem valid1457 : node1457.valid ![0,0,3,3,0,4,0] ![5,0,3,9,5,4,2]=true := by decide +kernel
def node1458 : Tree := .branch 5 4 node1456 node1457
theorem valid1458 : node1458.valid ![0,0,3,3,0,0,0] ![5,0,3,9,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1456,valid1457⟩
def node1459 : Tree := (.bad r184)
theorem valid1459 : node1459.valid ![0,0,3,3,0,0,3] ![5,0,3,9,5,4,3]=true := by decide +kernel
def node1460 : Tree := .branch 6 3 node1458 node1459
theorem valid1460 : node1460.valid ![0,0,3,3,0,0,0] ![5,0,3,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1458,valid1459⟩
def node1461 : Tree := .branch 3 3 node1439 node1460
theorem valid1461 : node1461.valid ![0,0,3,2,0,0,0] ![5,0,3,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1439,valid1460⟩
def node1462 : Tree := (.bad r149)
theorem valid1462 : node1462.valid ![0,0,3,2,6,0,0] ![5,0,3,9,6,4,3]=true := by decide +kernel
def node1463 : Tree := .branch 4 6 node1461 node1462
theorem valid1463 : node1463.valid ![0,0,3,2,0,0,0] ![5,0,3,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1461,valid1462⟩
def node1464 : Tree := .branch 3 2 node1436 node1463
theorem valid1464 : node1464.valid ![0,0,3,1,0,0,0] ![5,0,3,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1436,valid1463⟩
def node1465 : Tree := (.bad r140)
theorem valid1465 : node1465.valid ![0,0,3,1,0,5,0] ![5,0,3,9,6,5,3]=true := by decide +kernel
def node1466 : Tree := .branch 5 5 node1464 node1465
theorem valid1466 : node1466.valid ![0,0,3,1,0,0,0] ![5,0,3,9,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1464,valid1465⟩
def node1467 : Tree := (.bad r139)
theorem valid1467 : node1467.valid ![0,0,3,1,0,0,4] ![5,0,3,9,6,5,4]=true := by decide +kernel
def node1468 : Tree := .branch 6 4 node1466 node1467
theorem valid1468 : node1468.valid ![0,0,3,1,0,0,0] ![5,0,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1466,valid1467⟩
def node1469 : Tree := .branch 3 1 node1429 node1468
theorem valid1469 : node1469.valid ![0,0,3,0,0,0,0] ![5,0,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1429,valid1468⟩
def node1470 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r95)) (.bad r169))) (.bad r1))))
theorem valid1470 : node1470.valid ![0,1,3,0,0,0,0] ![5,1,3,0,0,5,4]=true := by decide +kernel
def node1471 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r138)) (.bad r173))) (.bad r137))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1471 : node1471.valid ![0,1,3,0,1,0,0] ![0,1,3,0,6,4,3]=true := by decide +kernel
def node1472 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r100))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r173))) (.bad r137))) (.bad r172))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r173))) (.bad r137))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 1 (.branch 4 6 .skip (.bad r138)) (.bad r173))) (.bad r137)) (.bad r2547)))) (.bad r172)))) (.bad r135)) (.bad r171)))
theorem valid1472 : node1472.valid ![1,1,3,0,1,0,0] ![5,1,3,0,6,4,3]=true := by decide +kernel
def node1473 : Tree := .branch 0 1 node1471 node1472
theorem valid1473 : node1473.valid ![0,1,3,0,1,0,0] ![5,1,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1471,valid1472⟩
def node1474 : Tree := (.bad r97)
theorem valid1474 : node1474.valid ![0,1,3,0,1,5,0] ![5,1,3,0,6,5,3]=true := by decide +kernel
def node1475 : Tree := .branch 5 5 node1473 node1474
theorem valid1475 : node1475.valid ![0,1,3,0,1,0,0] ![5,1,3,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1473,valid1474⟩
def node1476 : Tree := (.bad r96)
theorem valid1476 : node1476.valid ![0,1,3,0,1,0,4] ![5,1,3,0,6,5,4]=true := by decide +kernel
def node1477 : Tree := .branch 6 4 node1475 node1476
theorem valid1477 : node1477.valid ![0,1,3,0,1,0,0] ![5,1,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1475,valid1476⟩
def node1478 : Tree := .branch 4 1 node1470 node1477
theorem valid1478 : node1478.valid ![0,1,3,0,0,0,0] ![5,1,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1470,valid1477⟩
def node1479 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r33)) (.bad r143))) (.bad r179))) (.bad r178))) (.bad r104))) (.bad r176)))
theorem valid1479 : node1479.valid ![0,1,3,1,0,0,0] ![0,1,3,1,5,4,3]=true := by decide +kernel
def node1480 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102))))
theorem valid1480 : node1480.valid ![1,1,3,1,0,0,0] ![5,1,3,1,0,4,3]=true := by decide +kernel
def node1481 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r105)) (.bad r179))) (.bad r178))) (.bad r104))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r141)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r143))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r144))) (.bad r105)) (.bad r178))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r179)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r2550))) (.bad r178))) (.bad r2549))) (.bad r104)))) (.bad r176))
theorem valid1481 : node1481.valid ![1,1,3,1,1,0,0] ![5,1,3,1,5,4,3]=true := by decide +kernel
def node1482 : Tree := .branch 4 1 node1480 node1481
theorem valid1482 : node1482.valid ![1,1,3,1,0,0,0] ![5,1,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1480,valid1481⟩
def node1483 : Tree := .branch 0 1 node1479 node1482
theorem valid1483 : node1483.valid ![0,1,3,1,0,0,0] ![5,1,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1479,valid1482⟩
def node1484 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r183)) (.bad r378))) (.bad r111)) (.bad r182))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1484 : node1484.valid ![0,1,3,2,0,0,0] ![0,1,3,2,5,4,3]=true := by decide +kernel
def node1485 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r180))))
theorem valid1485 : node1485.valid ![1,1,3,2,0,0,0] ![5,1,3,2,0,4,3]=true := by decide +kernel
def node1486 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r183)) (.bad r378))) (.bad r111)) (.bad r182))) (.bad r147))) (.branch 4 5 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r111)) (.bad r148)) (.bad r183))) (.bad r182))) (.bad r147))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r181)))) (.bad r2552))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r378)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r183))) (.bad r147)) (.bad r2553)))) (.bad r2063))) (.bad r109)) (.bad r146))
theorem valid1486 : node1486.valid ![1,1,3,2,1,0,0] ![5,1,3,2,5,4,3]=true := by decide +kernel
def node1487 : Tree := .branch 4 1 node1485 node1486
theorem valid1487 : node1487.valid ![1,1,3,2,0,0,0] ![5,1,3,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1485,valid1486⟩
def node1488 : Tree := .branch 0 1 node1484 node1487
theorem valid1488 : node1488.valid ![0,1,3,2,0,0,0] ![5,1,3,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1484,valid1487⟩
def node1489 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r153))) (.bad r380))) (.bad r152)) (.bad r379))) (.bad r185)))
theorem valid1489 : node1489.valid ![0,1,3,3,0,0,0] ![0,1,3,3,4,3,2]=true := by decide +kernel
def node1490 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r153))) (.bad r380))) (.bad r152)) (.bad r379))) (.bad r185))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r380)) (.bad r2064))) (.bad r152)) (.bad r379))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r380))) (.branch 4 3 (.branch 6 1 .skip (.bad r186)) (.bad r2064))) (.bad r152)) (.bad r379)))) (.bad r185))))
theorem valid1490 : node1490.valid ![1,1,3,3,0,0,0] ![5,1,3,3,4,3,2]=true := by decide +kernel
def node1491 : Tree := .branch 0 1 node1489 node1490
theorem valid1491 : node1491.valid ![0,1,3,3,0,0,0] ![5,1,3,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1489,valid1490⟩
def node1492 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r155))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r382))) (.bad r189))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 .skip (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r158))) (.bad r194))) (.branch 5 2 (.branch 3 7 (.branch 4 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r385))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 8 .skip (.bad r199))) (.branch 3 8 (.branch 5 1 .skip (.bad r165)) (.bad r200))) (.bad r198)) (.bad r386))) (.bad r196))) (.bad r384)) (.bad r383)))
theorem valid1492 : node1492.valid ![0,1,3,4,0,0,0] ![0,1,3,9,3,2,2]=true := by decide +kernel
def node1493 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r190)))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r382))) (.bad r189))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r192))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r158))) (.bad r193))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r200)) (.bad r197)) (.bad r385))) (.bad r196)) (.bad r1487))) (.bad r384)) (.bad r383)))
theorem valid1493 : node1493.valid ![1,1,3,4,0,0,0] ![1,1,3,8,3,2,2]=true := by decide +kernel
def node1494 : Tree := (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r190))) (.bad r2066))) (.bad r189)) (.bad r2065))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2066))) (.branch 6 1 (.branch 4 3 .skip (.bad r190)) (.bad r382))) (.bad r189)) (.bad r2065))))
theorem valid1494 : node1494.valid ![2,1,3,4,0,0,0] ![5,1,3,4,3,2,2]=true := by decide +kernel
def node1495 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r192)) (.bad r194)))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r2067))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r200)) (.bad r197)) (.bad r385))) (.bad r196)) (.bad r1487))) (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r192)) (.bad r194)))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r2067))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r386))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 3 8 (.branch 0 5 .skip (.bad r3615)) (.bad r200))) (.bad r197)) (.bad r385))) (.bad r196)) (.bad r1487)))) (.bad r384)) (.bad r383))
theorem valid1495 : node1495.valid ![2,1,3,5,0,0,0] ![5,1,3,8,3,2,2]=true := by decide +kernel
def node1496 : Tree := .branch 3 5 node1494 node1495
theorem valid1496 : node1496.valid ![2,1,3,4,0,0,0] ![5,1,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1494,valid1495⟩
def node1497 : Tree := .branch 0 2 node1493 node1496
theorem valid1497 : node1497.valid ![1,1,3,4,0,0,0] ![5,1,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1493,valid1496⟩
def node1498 : Tree := (.bad r1454)
theorem valid1498 : node1498.valid ![1,1,3,9,0,0,0] ![5,1,3,9,3,2,2]=true := by decide +kernel
def node1499 : Tree := .branch 3 9 node1497 node1498
theorem valid1499 : node1499.valid ![1,1,3,4,0,0,0] ![5,1,3,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1497,valid1498⟩
def node1500 : Tree := .branch 0 1 node1492 node1499
theorem valid1500 : node1500.valid ![0,1,3,4,0,0,0] ![5,1,3,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1492,valid1499⟩
def node1501 : Tree := (.bad r191)
theorem valid1501 : node1501.valid ![0,1,3,4,4,0,0] ![5,1,3,9,4,2,2]=true := by decide +kernel
def node1502 : Tree := .branch 4 4 node1500 node1501
theorem valid1502 : node1502.valid ![0,1,3,4,0,0,0] ![5,1,3,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1500,valid1501⟩
def node1503 : Tree := (.bad r381)
theorem valid1503 : node1503.valid ![0,1,3,4,0,3,0] ![5,1,3,9,4,3,2]=true := by decide +kernel
def node1504 : Tree := .branch 5 3 node1502 node1503
theorem valid1504 : node1504.valid ![0,1,3,4,0,0,0] ![5,1,3,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1502,valid1503⟩
def node1505 : Tree := .branch 3 4 node1491 node1504
theorem valid1505 : node1505.valid ![0,1,3,3,0,0,0] ![5,1,3,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1491,valid1504⟩
def node1506 : Tree := (.bad r187)
theorem valid1506 : node1506.valid ![0,1,3,3,5,0,0] ![5,1,3,9,5,3,2]=true := by decide +kernel
def node1507 : Tree := .branch 4 5 node1505 node1506
theorem valid1507 : node1507.valid ![0,1,3,3,0,0,0] ![5,1,3,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1505,valid1506⟩
def node1508 : Tree := (.bad r150)
theorem valid1508 : node1508.valid ![0,1,3,3,0,4,0] ![5,1,3,9,5,4,2]=true := by decide +kernel
def node1509 : Tree := .branch 5 4 node1507 node1508
theorem valid1509 : node1509.valid ![0,1,3,3,0,0,0] ![5,1,3,9,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1507,valid1508⟩
def node1510 : Tree := (.bad r184)
theorem valid1510 : node1510.valid ![0,1,3,3,0,0,3] ![5,1,3,9,5,4,3]=true := by decide +kernel
def node1511 : Tree := .branch 6 3 node1509 node1510
theorem valid1511 : node1511.valid ![0,1,3,3,0,0,0] ![5,1,3,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1509,valid1510⟩
def node1512 : Tree := .branch 3 3 node1488 node1511
theorem valid1512 : node1512.valid ![0,1,3,2,0,0,0] ![5,1,3,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1488,valid1511⟩
def node1513 : Tree := .branch 3 2 node1483 node1512
theorem valid1513 : node1513.valid ![0,1,3,1,0,0,0] ![5,1,3,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1483,valid1512⟩
def node1514 : Tree := (.bad r377)
theorem valid1514 : node1514.valid ![0,1,3,1,6,0,0] ![5,1,3,9,6,4,3]=true := by decide +kernel
def node1515 : Tree := .branch 4 6 node1513 node1514
theorem valid1515 : node1515.valid ![0,1,3,1,0,0,0] ![5,1,3,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1513,valid1514⟩
def node1516 : Tree := (.bad r140)
theorem valid1516 : node1516.valid ![0,1,3,1,0,5,0] ![5,1,3,9,6,5,3]=true := by decide +kernel
def node1517 : Tree := .branch 5 5 node1515 node1516
theorem valid1517 : node1517.valid ![0,1,3,1,0,0,0] ![5,1,3,9,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1515,valid1516⟩
def node1518 : Tree := (.bad r139)
theorem valid1518 : node1518.valid ![0,1,3,1,0,0,4] ![5,1,3,9,6,5,4]=true := by decide +kernel
def node1519 : Tree := .branch 6 4 node1517 node1518
theorem valid1519 : node1519.valid ![0,1,3,1,0,0,0] ![5,1,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1517,valid1518⟩
def node1520 : Tree := .branch 3 1 node1478 node1519
theorem valid1520 : node1520.valid ![0,1,3,0,0,0,0] ![5,1,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1478,valid1519⟩
def node1521 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169))) (.bad r1))))
theorem valid1521 : node1521.valid ![0,2,3,0,0,0,0] ![5,2,3,0,0,5,4]=true := by decide +kernel
def node1522 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r493))) (.bad r137)) (.bad r492))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1522 : node1522.valid ![0,2,3,0,1,0,0] ![0,2,3,0,6,4,3]=true := by decide +kernel
def node1523 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r8)) (.bad r170))) (.bad r134)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r493))) (.bad r137)) (.bad r492))) (.bad r172))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r493)) (.bad r2115))) (.bad r137)) (.bad r492))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r493))) (.branch 4 5 (.branch 6 1 .skip (.bad r173)) (.bad r2115))) (.bad r137)) (.bad r492)))) (.bad r172)))) (.bad r135)) (.bad r171)))
theorem valid1523 : node1523.valid ![1,2,3,0,1,0,0] ![5,2,3,0,6,4,3]=true := by decide +kernel
def node1524 : Tree := .branch 0 1 node1522 node1523
theorem valid1524 : node1524.valid ![0,2,3,0,1,0,0] ![5,2,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1522,valid1523⟩
def node1525 : Tree := (.bad r97)
theorem valid1525 : node1525.valid ![0,2,3,0,1,5,0] ![5,2,3,0,6,5,3]=true := by decide +kernel
def node1526 : Tree := .branch 5 5 node1524 node1525
theorem valid1526 : node1526.valid ![0,2,3,0,1,0,0] ![5,2,3,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1524,valid1525⟩
def node1527 : Tree := (.bad r96)
theorem valid1527 : node1527.valid ![0,2,3,0,1,0,4] ![5,2,3,0,6,5,4]=true := by decide +kernel
def node1528 : Tree := .branch 6 4 node1526 node1527
theorem valid1528 : node1528.valid ![0,2,3,0,1,0,0] ![5,2,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1526,valid1527⟩
def node1529 : Tree := .branch 4 1 node1521 node1528
theorem valid1529 : node1529.valid ![0,2,3,0,0,0,0] ![5,2,3,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1521,valid1528⟩

end
end Profile60

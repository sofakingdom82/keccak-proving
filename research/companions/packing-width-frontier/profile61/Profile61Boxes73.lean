import Profile61Boxes72
import Profile61Rows10
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows39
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
def node6570 : Tree := .branch 0 2 node6556 node6569
theorem valid6570 : node6570.valid ![1,6,7,0,0,0,0,0] ![5,10,7,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6556,valid6569⟩
def node6571 : Tree := (.bad r3168)
theorem valid6571 : node6571.valid ![1,6,7,4,0,0,0,0] ![5,10,7,4,2,2,2,1]=true := by decide +kernel
def node6572 : Tree := .branch 3 4 node6570 node6571
theorem valid6572 : node6572.valid ![1,6,7,0,0,0,0,0] ![5,10,7,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6570,valid6571⟩
def node6573 : Tree := (.bad r3162)
theorem valid6573 : node6573.valid ![1,6,7,0,3,0,0,0] ![5,10,7,4,3,2,2,1]=true := by decide +kernel
def node6574 : Tree := .branch 4 3 node6572 node6573
theorem valid6574 : node6574.valid ![1,6,7,0,0,0,0,0] ![5,10,7,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6572,valid6573⟩
def node6575 : Tree := (.bad r1835)
theorem valid6575 : node6575.valid ![1,6,7,0,0,0,0,2] ![5,10,7,4,3,2,2,2]=true := by decide +kernel
def node6576 : Tree := .branch 7 2 node6574 node6575
theorem valid6576 : node6576.valid ![1,6,7,0,0,0,0,0] ![5,10,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6574,valid6575⟩
def node6577 : Tree := .branch 1 6 node6549 node6576
theorem valid6577 : node6577.valid ![1,5,7,0,0,0,0,0] ![5,10,7,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6549,valid6576⟩
def node6578 : Tree := (.bad r3025)
theorem valid6578 : node6578.valid ![1,5,7,0,0,3,0,0] ![5,10,7,4,3,3,2,2]=true := by decide +kernel
def node6579 : Tree := .branch 5 3 node6577 node6578
theorem valid6579 : node6579.valid ![1,5,7,0,0,0,0,0] ![5,10,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6577,valid6578⟩
def node6580 : Tree := .branch 0 1 node6540 node6579
theorem valid6580 : node6580.valid ![0,5,7,0,0,0,0,0] ![5,10,7,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6540,valid6579⟩
def node6581 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r816))) (.bad r1202))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1417))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r1624))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1013)) (.bad r1416)) (.bad r1625))) (.bad r1012)) (.bad r1623))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1422)) (.bad r1631)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1628)) (.bad r1630))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1423)) (.bad r1014)) (.bad r1629))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1211)) (.bad r1421))) (.bad r1424)) (.bad r1419)) (.bad r1626))) (.bad r1420)) (.bad r1418)) (.bad r1627)))
theorem valid6581 : node6581.valid ![0,5,8,0,0,0,0,0] ![0,5,8,3,3,2,2,1]=true := by decide +kernel
def node6582 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1217)) (.bad r1426)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1634)) (.bad r1636))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1218)) (.bad r1425)) (.bad r1635))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1431))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r1432))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r1219)) (.bad r1638))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1220)) (.bad r1429)) (.bad r1430)) (.bad r1639))) (.bad r1428)) (.bad r1637)))
theorem valid6582 : node6582.valid ![0,5,9,0,0,0,0,0] ![0,5,9,3,2,2,1,1]=true := by decide +kernel
def node6583 : Tree := (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r1438))) (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r1642))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1225)) (.bad r1434)) (.bad r1643))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1439)) (.bad r1436)) (.bad r1437)) (.bad r1640))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 12 .skip (.bad r1445))) (.branch 2 12 (.branch 5 1 .skip (.bad r1233)) (.bad r1647))) (.branch 2 12 (.branch 4 1 (.branch 5 1 .skip (.bad r1442)) (.bad r1443)) (.bad r1648))) (.bad r1646)) (.bad r1644)) (.bad r1645))) (.bad r1440)) (.bad r1435)) (.bad r1641))
theorem valid6583 : node6583.valid ![0,5,10,0,0,0,0,0] ![0,5,13,3,2,2,1,1]=true := by decide +kernel
def node6584 : Tree := .branch 2 10 node6582 node6583
theorem valid6584 : node6584.valid ![0,5,9,0,0,0,0,0] ![0,5,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6582,valid6583⟩
def node6585 : Tree := (.bad r1427)
theorem valid6585 : node6585.valid ![0,5,9,0,3,0,0,0] ![0,5,13,3,3,2,1,1]=true := by decide +kernel
def node6586 : Tree := .branch 4 3 node6584 node6585
theorem valid6586 : node6586.valid ![0,5,9,0,0,0,0,0] ![0,5,13,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6584,valid6585⟩
def node6587 : Tree := (.bad r1633)
theorem valid6587 : node6587.valid ![0,5,9,0,0,0,2,0] ![0,5,13,3,3,2,2,1]=true := by decide +kernel
def node6588 : Tree := .branch 6 2 node6586 node6587
theorem valid6588 : node6588.valid ![0,5,9,0,0,0,0,0] ![0,5,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6586,valid6587⟩
def node6589 : Tree := .branch 2 9 node6581 node6588
theorem valid6589 : node6589.valid ![0,5,8,0,0,0,0,0] ![0,5,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6581,valid6588⟩
def node6590 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1623)) (.bad r1625)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1417)) (.bad r1850))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1011)) (.bad r1416))) (.bad r1624)) (.bad r1848))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1630))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r1854))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1419)) (.bad r1626)) (.bad r1855))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1631)) (.bad r1628)) (.bad r1629)) (.bad r1852))) (.bad r1627)) (.bad r1853)))
theorem valid6590 : node6590.valid ![0,6,8,0,0,0,0,0] ![0,6,8,3,2,2,1,1]=true := by decide +kernel
def node6591 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1637)) (.bad r1639)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1636)) (.bad r1859))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r1425)) (.bad r1857)) (.bad r1860))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1638)) (.bad r1634)) (.bad r1635)) (.bad r1858))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 11 .skip (.bad r1645))) (.branch 2 11 (.branch 6 1 .skip (.bad r1434)) (.bad r1865))) (.branch 2 11 (.branch 5 1 (.branch 6 1 .skip (.bad r1437)) (.bad r1640)) (.bad r1866))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.bad r1648)) (.bad r1642)) (.bad r1643)) (.bad r1863))) (.bad r1641)) (.bad r1864)) (.bad r1862))) (.bad r1861)) (.bad r1856))
theorem valid6591 : node6591.valid ![0,6,9,0,0,0,0,0] ![0,6,12,3,2,2,1,1]=true := by decide +kernel
def node6592 : Tree := .branch 2 9 node6590 node6591
theorem valid6592 : node6592.valid ![0,6,8,0,0,0,0,0] ![0,6,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6590,valid6591⟩
def node6593 : Tree := (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1853)) (.bad r2046)))) (.branch 3 1 (.branch 4 1 .skip (.bad r2043)) (.bad r2045))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1854)) (.bad r1848)) (.bad r2044))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r1625)) (.bad r1852))) (.bad r1855)) (.bad r1850)) (.bad r2041))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 10 .skip (.branch 3 1 .skip (.branch 2 11 (.branch 3 2 .skip (.bad r1864)) (.bad r2053)))) (.branch 2 10 (.branch 3 1 .skip (.bad r1859)) (.bad r1862))) (.branch 2 10 (.branch 3 1 (.branch 7 1 .skip (.bad r1425)) (.bad r1860)) (.bad r2051))) (.branch 2 10 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1634)) (.bad r1635)) (.bad r2049)) (.bad r2052))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 11 .skip (.bad r1866)) (.bad r1636)) (.bad r1857)) (.bad r1858)) (.bad r2050))) (.bad r2048)))
theorem valid6593 : node6593.valid ![0,7,8,0,0,0,0,0] ![0,7,11,2,2,1,1,1]=true := by decide +kernel
def node6594 : Tree := (.branch 4 2 (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 2 9 .skip (.branch 3 1 .skip (.branch 2 10 (.branch 3 2 .skip (.bad r2268)) (.bad r2270)))) (.branch 3 2 (.branch 2 9 .skip (.branch 3 1 (.branch 1 10 .skip (.branch 2 10 .skip (.bad r2603))) (.bad r2449))) (.bad r2447))) (.branch 1 9 (.branch 2 9 (.branch 3 1 .skip (.bad r2045)) (.bad r2265)) (.bad r2445))) (.branch 1 9 (.branch 2 9 (.branch 3 1 (.branch 7 1 .skip (.bad r1848)) (.bad r2262)) (.bad r2266)) (.bad r2446))) (.branch 2 9 (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.bad r2601)) (.bad r1850)) (.bad r2041)) (.bad r2263)) (.bad r2267))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 (.branch 2 9 .skip (.branch 1 9 (.branch 2 10 .skip (.bad r2269)) (.bad r2448))) (.bad r2602)) (.bad r2043)) (.bad r2044)) (.bad r2260)) (.bad r2264))) (.bad r2271)) (.bad r2261))
theorem valid6594 : node6594.valid ![0,8,8,0,0,0,0,0] ![0,10,11,2,2,1,1,1]=true := by decide +kernel
def node6595 : Tree := .branch 1 8 node6593 node6594
theorem valid6595 : node6595.valid ![0,7,8,0,0,0,0,0] ![0,10,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6593,valid6594⟩
def node6596 : Tree := (.bad r2054)
theorem valid6596 : node6596.valid ![0,7,12,0,0,0,0,0] ![0,10,12,2,2,1,1,1]=true := by decide +kernel
def node6597 : Tree := .branch 2 12 node6595 node6596
theorem valid6597 : node6597.valid ![0,7,8,0,0,0,0,0] ![0,10,12,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6595,valid6596⟩
def node6598 : Tree := (.bad r2047)
theorem valid6598 : node6598.valid ![0,7,8,3,0,0,0,0] ![0,10,12,3,2,1,1,1]=true := by decide +kernel
def node6599 : Tree := .branch 3 3 node6597 node6598
theorem valid6599 : node6599.valid ![0,7,8,0,0,0,0,0] ![0,10,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6597,valid6598⟩
def node6600 : Tree := (.bad r2042)
theorem valid6600 : node6600.valid ![0,7,8,0,0,2,0,0] ![0,10,12,3,2,2,1,1]=true := by decide +kernel
def node6601 : Tree := .branch 5 2 node6599 node6600
theorem valid6601 : node6601.valid ![0,7,8,0,0,0,0,0] ![0,10,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6599,valid6600⟩
def node6602 : Tree := .branch 1 7 node6592 node6601
theorem valid6602 : node6602.valid ![0,6,8,0,0,0,0,0] ![0,10,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6592,valid6601⟩
def node6603 : Tree := (.bad r1867)
theorem valid6603 : node6603.valid ![0,6,13,0,0,0,0,0] ![0,10,13,3,2,2,1,1]=true := by decide +kernel
def node6604 : Tree := .branch 2 13 node6602 node6603
theorem valid6604 : node6604.valid ![0,6,8,0,0,0,0,0] ![0,10,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6602,valid6603⟩
def node6605 : Tree := (.bad r1851)
theorem valid6605 : node6605.valid ![0,6,8,0,3,0,0,0] ![0,10,13,3,3,2,1,1]=true := by decide +kernel
def node6606 : Tree := .branch 4 3 node6604 node6605
theorem valid6606 : node6606.valid ![0,6,8,0,0,0,0,0] ![0,10,13,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6604,valid6605⟩
def node6607 : Tree := (.bad r1849)
theorem valid6607 : node6607.valid ![0,6,8,0,0,0,2,0] ![0,10,13,3,3,2,2,1]=true := by decide +kernel
def node6608 : Tree := .branch 6 2 node6606 node6607
theorem valid6608 : node6608.valid ![0,6,8,0,0,0,0,0] ![0,10,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6606,valid6607⟩
def node6609 : Tree := .branch 1 6 node6589 node6608
theorem valid6609 : node6609.valid ![0,5,8,0,0,0,0,0] ![0,10,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6589,valid6608⟩
def node6610 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1623)) (.bad r1625)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1417)) (.bad r3039))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1011)) (.bad r1416))) (.bad r1624)) (.bad r3037))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1630))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r3043))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1419)) (.bad r1626)) (.bad r3044))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1631)) (.bad r1628)) (.bad r1629)) (.bad r3041))) (.bad r1627)) (.bad r3042)))
theorem valid6610 : node6610.valid ![1,5,8,0,0,0,0,0] ![1,5,8,3,2,2,1,1]=true := by decide +kernel
def node6611 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1637)) (.bad r1639)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1636)) (.bad r3048))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r1425)) (.bad r3046)) (.bad r3049))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1638)) (.bad r1634)) (.bad r1635)) (.bad r3047))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.branch 3 1 .skip (.branch 2 12 (.branch 3 2 .skip (.bad r1646)) (.bad r1648)))) (.branch 2 11 (.branch 3 1 .skip (.bad r1642)) (.bad r1645))) (.branch 2 11 (.branch 3 1 (.branch 6 1 .skip (.bad r1434)) (.bad r1643)) (.bad r3053))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.bad r1647)) (.bad r1437)) (.bad r1640)) (.bad r3052))) (.bad r1641)) (.bad r3051))) (.bad r3050)) (.bad r3045))
theorem valid6611 : node6611.valid ![1,5,9,0,0,0,0,0] ![1,5,12,3,2,2,1,1]=true := by decide +kernel
def node6612 : Tree := .branch 2 9 node6610 node6611
theorem valid6612 : node6612.valid ![1,5,8,0,0,0,0,0] ![1,5,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6610,valid6611⟩
def node6613 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1623)) (.bad r1625)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3039)) (.bad r4078))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1624)) (.bad r3037)) (.bad r4077))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1630))) (.branch 3 2 (.branch 7 1 .skip (.bad r1014)) (.bad r3043))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1419)) (.bad r1626)) (.bad r3044))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1631)) (.bad r1628)) (.bad r1629)) (.bad r3041))) (.bad r1627)) (.bad r3042)))
theorem valid6613 : node6613.valid ![2,5,8,0,0,0,0,0] ![2,5,8,3,2,2,1,1]=true := by decide +kernel
def node6614 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5963))) (.branch 5 2 (.branch 0 5 .skip (.bad r7048)) (.bad r1623))) (.bad r1625))) (.branch 4 1 (.branch 5 1 .skip (.bad r3039)) (.bad r4078))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1624)) (.bad r5964))) (.bad r3037)) (.bad r4077))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 .skip (.bad r5966))) (.branch 0 4 (.branch 3 2 .skip (.bad r1630)) (.bad r5965))) (.branch 3 2 (.branch 7 1 (.branch 0 5 .skip (.bad r7049)) (.bad r1014)) (.bad r3043))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1419)) (.bad r1626)) (.bad r3044))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1628)) (.bad r1629)) (.bad r3041)) (.bad r4832))) (.bad r1627)) (.bad r3042)))
theorem valid6614 : node6614.valid ![3,5,8,0,0,0,0,0] ![5,5,8,3,2,2,1,1]=true := by decide +kernel
def node6615 : Tree := .branch 0 3 node6613 node6614
theorem valid6615 : node6615.valid ![2,5,8,0,0,0,0,0] ![5,5,8,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6613,valid6614⟩
def node6616 : Tree := (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1637)) (.bad r1639)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1636)) (.bad r3048))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r1425)) (.bad r3046)) (.bad r3049))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1638)) (.bad r1634)) (.bad r1635)) (.bad r3047))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 11 .skip (.bad r1645))) (.branch 2 11 (.branch 6 1 .skip (.bad r1434)) (.bad r3053))) (.branch 2 11 (.branch 5 1 (.branch 6 1 .skip (.bad r1437)) (.bad r1640)) (.bad r4080))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.bad r1648)) (.bad r1642)) (.bad r1643)) (.bad r3052))) (.bad r1641)) (.bad r4079)) (.bad r3051)))
theorem valid6616 : node6616.valid ![2,5,9,0,0,0,0,0] ![2,5,12,2,2,1,1,1]=true := by decide +kernel
def node6617 : Tree := (.branch 4 2 (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 2 .skip (.bad r7051))) (.branch 3 1 (.branch 0 5 .skip (.bad r7050)) (.bad r3048))) (.branch 3 1 (.branch 7 1 .skip (.bad r1425)) (.bad r3049))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1634)) (.bad r1635)) (.bad r4834))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r1639)) (.bad r5967))) (.bad r1636)) (.bad r3046)) (.bad r3047))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 12 .skip (.branch 0 4 .skip (.bad r5969))) (.branch 0 4 (.branch 2 11 .skip (.bad r3053)) (.bad r5968))) (.branch 2 11 (.branch 5 1 (.branch 0 5 .skip (.bad r7052)) (.bad r1640)) (.bad r4080))) (.branch 2 11 (.branch 4 1 (.branch 5 1 .skip (.bad r1643)) (.bad r3052)) (.bad r4836))) (.bad r4079)) (.bad r3051)) (.bad r4835))) (.bad r4833))
theorem valid6617 : node6617.valid ![3,5,9,0,0,0,0,0] ![5,5,12,2,2,1,1,1]=true := by decide +kernel
def node6618 : Tree := .branch 0 3 node6616 node6617
theorem valid6618 : node6618.valid ![2,5,9,0,0,0,0,0] ![5,5,12,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6616,valid6617⟩
def node6619 : Tree := (.bad r3050)
theorem valid6619 : node6619.valid ![2,5,9,3,0,0,0,0] ![5,5,12,3,2,1,1,1]=true := by decide +kernel
def node6620 : Tree := .branch 3 3 node6618 node6619
theorem valid6620 : node6620.valid ![2,5,9,0,0,0,0,0] ![5,5,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6618,valid6619⟩
def node6621 : Tree := (.bad r3045)
theorem valid6621 : node6621.valid ![2,5,9,0,0,2,0,0] ![5,5,12,3,2,2,1,1]=true := by decide +kernel
def node6622 : Tree := .branch 5 2 node6620 node6621
theorem valid6622 : node6622.valid ![2,5,9,0,0,0,0,0] ![5,5,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6620,valid6621⟩
def node6623 : Tree := .branch 2 9 node6615 node6622
theorem valid6623 : node6623.valid ![2,5,8,0,0,0,0,0] ![5,5,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6615,valid6622⟩
def node6624 : Tree := .branch 0 2 node6612 node6623
theorem valid6624 : node6624.valid ![1,5,8,0,0,0,0,0] ![5,5,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6612,valid6623⟩
def node6625 : Tree := (.branch 2 9 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3171))) (.branch 4 1 (.branch 7 1 .skip (.bad r1848)) (.bad r3172))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1625)) (.bad r1850)) (.bad r3169))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1854))) (.branch 3 2 (.branch 6 1 .skip (.bad r1626)) (.bad r1855))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r1629)) (.bad r1852)) (.bad r3174))) (.bad r1853)) (.bad r3173))) (.branch 4 2 (.branch 3 3 (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r1859))) (.branch 3 1 (.branch 7 1 .skip (.bad r1425)) (.bad r1860))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1634)) (.bad r1635)) (.bad r3176))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1639)) (.bad r1636)) (.bad r1857)) (.bad r1858))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 11 .skip (.bad r1865))) (.branch 2 11 (.branch 5 1 .skip (.bad r1640)) (.bad r1866))) (.branch 2 11 (.branch 4 1 (.branch 5 1 .skip (.bad r1643)) (.bad r1863)) (.bad r3178))) (.bad r1864)) (.bad r1862)) (.bad r3177))) (.bad r1861)) (.bad r3175)))
theorem valid6625 : node6625.valid ![1,6,8,0,0,0,0,0] ![1,6,12,3,2,1,1,1]=true := by decide +kernel
def node6626 : Tree := (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1853)) (.bad r2046)))) (.branch 3 1 (.branch 4 1 .skip (.bad r2043)) (.bad r2045))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r1848)) (.bad r2044)) (.bad r3296))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1855)) (.bad r1850)) (.bad r2041)) (.bad r3295))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 10 .skip (.bad r2051))) (.branch 2 10 (.branch 6 1 .skip (.bad r1635)) (.bad r2052))) (.branch 2 10 (.branch 5 1 (.branch 6 1 .skip (.bad r1857)) (.bad r1858)) (.bad r3299))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.bad r2053)) (.bad r1860)) (.bad r2049)) (.bad r2050))) (.bad r2048)) (.bad r3298)) (.bad r3297)))
theorem valid6626 : node6626.valid ![1,7,8,0,0,0,0,0] ![1,7,11,2,2,1,1,1]=true := by decide +kernel
def node6627 : Tree := (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 2 11 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 2 10 .skip (.bad r2603))) (.branch 1 9 (.branch 2 9 .skip (.bad r2266)) (.bad r2446))) (.branch 1 9 (.branch 2 9 (.branch 6 1 .skip (.bad r2041)) (.bad r2267)) (.bad r3471))) (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.bad r2602)) (.bad r2044)) (.bad r2260)) (.bad r3390))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 9 .skip (.branch 1 9 (.branch 2 10 .skip (.bad r2270)) (.bad r2449))) (.bad r2262)) (.bad r2263)) (.bad r2264))) (.bad r2271)) (.bad r2261)) (.bad r3389)) (.bad r3388))
theorem valid6627 : node6627.valid ![1,8,8,0,0,0,0,0] ![1,10,11,2,2,1,1,1]=true := by decide +kernel
def node6628 : Tree := .branch 1 8 node6626 node6627
theorem valid6628 : node6628.valid ![1,7,8,0,0,0,0,0] ![1,10,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6626,valid6627⟩
def node6629 : Tree := (.bad r2054)
theorem valid6629 : node6629.valid ![1,7,12,0,0,0,0,0] ![1,10,12,2,2,1,1,1]=true := by decide +kernel
def node6630 : Tree := .branch 2 12 node6628 node6629
theorem valid6630 : node6630.valid ![1,7,8,0,0,0,0,0] ![1,10,12,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6628,valid6629⟩
def node6631 : Tree := (.bad r2047)
theorem valid6631 : node6631.valid ![1,7,8,3,0,0,0,0] ![1,10,12,3,2,1,1,1]=true := by decide +kernel
def node6632 : Tree := .branch 3 3 node6630 node6631
theorem valid6632 : node6632.valid ![1,7,8,0,0,0,0,0] ![1,10,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6630,valid6631⟩
def node6633 : Tree := .branch 1 7 node6625 node6632
theorem valid6633 : node6633.valid ![1,6,8,0,0,0,0,0] ![1,10,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6625,valid6632⟩
def node6634 : Tree := (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1853)) (.bad r3174)))) (.branch 3 1 (.branch 4 1 .skip (.bad r3171)) (.bad r3173))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1854)) (.bad r1848)) (.bad r3172))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r1625)) (.bad r1852))) (.bad r1855)) (.bad r1850)) (.bad r3169))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 10 .skip (.branch 3 1 .skip (.branch 2 11 (.branch 3 2 .skip (.bad r1864)) (.bad r3178)))) (.branch 2 10 (.branch 3 1 .skip (.bad r1859)) (.bad r1862))) (.branch 2 10 (.branch 3 1 (.branch 7 1 .skip (.bad r1425)) (.bad r1860)) (.bad r3177))) (.branch 2 10 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1634)) (.bad r1635)) (.bad r3176)) (.bad r4145))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 11 .skip (.bad r1866)) (.bad r1636)) (.bad r1857)) (.bad r1858)) (.bad r4144))) (.bad r3175)))
theorem valid6634 : node6634.valid ![2,6,8,0,0,0,0,0] ![2,6,11,2,2,1,1,1]=true := by decide +kernel
def node6635 : Tree := (.branch 4 2 (.branch 2 9 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 1 8 .skip (.bad r3389))) (.branch 1 8 (.branch 3 1 .skip (.bad r2045)) (.bad r3388))) (.branch 1 8 (.branch 3 1 (.branch 7 1 .skip (.bad r1848)) (.bad r3296)) (.bad r4284))) (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 .skip (.bad r3471)) (.bad r1850)) (.bad r2041)) (.bad r4208))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 1 8 (.branch 3 2 .skip (.bad r2046)) (.bad r2264))) (.bad r2043)) (.bad r2044)) (.bad r3295))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 1 8 .skip (.branch 2 10 .skip (.branch 1 9 (.branch 2 11 .skip (.bad r2271)) (.bad r4353)))) (.branch 1 8 (.branch 2 10 .skip (.bad r2052)) (.bad r2267))) (.branch 1 8 (.branch 2 10 (.branch 5 1 .skip (.bad r1858)) (.bad r3299)) (.bad r3390))) (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 1 9 .skip (.bad r2449)) (.bad r2049)) (.bad r2050)) (.bad r4210))) (.bad r3298)) (.bad r3297)) (.bad r4209))) (.bad r4207))
theorem valid6635 : node6635.valid ![2,7,8,0,0,0,0,0] ![2,9,11,2,2,1,1,1]=true := by decide +kernel
def node6636 : Tree := .branch 1 7 node6634 node6635
theorem valid6636 : node6636.valid ![2,6,8,0,0,0,0,0] ![2,9,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6634,valid6635⟩
def node6637 : Tree := (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1853)) (.bad r3174)))) (.branch 4 2 (.branch 3 1 .skip (.branch 4 1 (.branch 1 8 .skip (.branch 3 2 .skip (.bad r3389))) (.bad r5018))) (.bad r4207))) (.branch 1 8 (.branch 4 2 (.branch 3 1 .skip (.branch 0 5 (.branch 1 7 (.branch 3 2 .skip (.branch 4 1 .skip (.bad r3174))) (.branch 3 2 (.branch 4 1 .skip (.bad r5018)) (.bad r6297))) (.branch 1 7 (.branch 4 1 .skip (.bad r7126)) .skip))) (.bad r6147)) .skip)) (.branch 3 1 (.branch 4 1 (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3388)) (.bad r6295))) (.bad r7125)) (.bad r3171)) (.bad r3173))) (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4284)) (.bad r6296))) (.bad r1848)) (.bad r3172)) (.bad r4923))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4208)) (.bad r6148))) (.bad r1855)) (.bad r1850)) (.bad r3169)) (.bad r4922)))
theorem valid6637 : node6637.valid ![3,6,8,0,0,0,0,0] ![5,8,8,2,2,1,1,1]=true := by decide +kernel
def node6638 : Tree := (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 10 .skip (.branch 2 11 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 1 7 (.branch 0 5 .skip (.bad r7128)) (.bad r5020)))) (.branch 0 4 (.branch 1 7 (.branch 2 10 .skip (.bad r3177)) (.bad r4209)) (.bad r6149))) (.branch 1 7 (.branch 2 10 (.branch 6 1 (.branch 0 5 .skip (.bad r7127)) (.bad r1635)) (.bad r4145)) (.bad r5019))) (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3390)) (.bad r6298))) (.bad r1857)) (.bad r1858)) (.bad r4926))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 8 (.branch 2 11 (.branch 1 7 (.branch 2 10 .skip (.branch 0 4 .skip (.bad r6150))) (.branch 2 10 (.branch 0 5 .skip .skip) (.bad r4210))) (.bad r3178)) (.bad r5099)) (.bad r1860)) (.bad r3176)) (.bad r4144))) (.bad r3175)) (.bad r4925)) (.bad r4924))
theorem valid6638 : node6638.valid ![3,6,9,0,0,0,0,0] ![5,8,11,2,2,1,1,1]=true := by decide +kernel
def node6639 : Tree := .branch 2 9 node6637 node6638
theorem valid6639 : node6639.valid ![3,6,8,0,0,0,0,0] ![5,8,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6637,valid6638⟩
def node6640 : Tree := .skip
theorem valid6640 : node6640.valid ![3,9,8,0,0,0,0,0] ![5,9,11,2,2,1,1,1]=true := by decide +kernel
def node6641 : Tree := .branch 1 9 node6639 node6640
theorem valid6641 : node6641.valid ![3,6,8,0,0,0,0,0] ![5,9,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6639,valid6640⟩
def node6642 : Tree := .branch 0 3 node6636 node6641
theorem valid6642 : node6642.valid ![2,6,8,0,0,0,0,0] ![5,9,11,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6636,valid6641⟩
def node6643 : Tree := (.bad r4146)
theorem valid6643 : node6643.valid ![2,6,12,0,0,0,0,0] ![5,9,12,2,2,1,1,1]=true := by decide +kernel
def node6644 : Tree := .branch 2 12 node6642 node6643
theorem valid6644 : node6644.valid ![2,6,8,0,0,0,0,0] ![5,9,12,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6642,valid6643⟩
def node6645 : Tree := .skip
theorem valid6645 : node6645.valid ![2,10,8,0,0,0,0,0] ![5,10,12,2,2,1,1,1]=true := by decide +kernel
def node6646 : Tree := .branch 1 10 node6644 node6645
theorem valid6646 : node6646.valid ![2,6,8,0,0,0,0,0] ![5,10,12,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6644,valid6645⟩
def node6647 : Tree := (.bad r4143)
theorem valid6647 : node6647.valid ![2,6,8,3,0,0,0,0] ![5,10,12,3,2,1,1,1]=true := by decide +kernel
def node6648 : Tree := .branch 3 3 node6646 node6647
theorem valid6648 : node6648.valid ![2,6,8,0,0,0,0,0] ![5,10,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6646,valid6647⟩
def node6649 : Tree := .branch 0 2 node6633 node6648
theorem valid6649 : node6649.valid ![1,6,8,0,0,0,0,0] ![5,10,12,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6633,valid6648⟩
def node6650 : Tree := (.bad r3170)
theorem valid6650 : node6650.valid ![1,6,8,0,0,2,0,0] ![5,10,12,3,2,2,1,1]=true := by decide +kernel
def node6651 : Tree := .branch 5 2 node6649 node6650
theorem valid6651 : node6651.valid ![1,6,8,0,0,0,0,0] ![5,10,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6649,valid6650⟩
def node6652 : Tree := .branch 1 6 node6624 node6651
theorem valid6652 : node6652.valid ![1,5,8,0,0,0,0,0] ![5,10,12,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6624,valid6651⟩
def node6653 : Tree := (.bad r3054)
theorem valid6653 : node6653.valid ![1,5,13,0,0,0,0,0] ![5,10,13,3,2,2,1,1]=true := by decide +kernel
def node6654 : Tree := .branch 2 13 node6652 node6653
theorem valid6654 : node6654.valid ![1,5,8,0,0,0,0,0] ![5,10,13,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6652,valid6653⟩
def node6655 : Tree := (.bad r3040)
theorem valid6655 : node6655.valid ![1,5,8,0,3,0,0,0] ![5,10,13,3,3,2,1,1]=true := by decide +kernel
def node6656 : Tree := .branch 4 3 node6654 node6655
theorem valid6656 : node6656.valid ![1,5,8,0,0,0,0,0] ![5,10,13,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6654,valid6655⟩
def node6657 : Tree := (.bad r3038)
theorem valid6657 : node6657.valid ![1,5,8,0,0,0,2,0] ![5,10,13,3,3,2,2,1]=true := by decide +kernel
def node6658 : Tree := .branch 6 2 node6656 node6657
theorem valid6658 : node6658.valid ![1,5,8,0,0,0,0,0] ![5,10,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6656,valid6657⟩
def node6659 : Tree := .branch 0 1 node6609 node6658
theorem valid6659 : node6659.valid ![0,5,8,0,0,0,0,0] ![5,10,13,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6609,valid6658⟩

end
end Profile61

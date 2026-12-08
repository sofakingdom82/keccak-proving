import Profile61Boxes17
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows30
import Profile61Rows31
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows38
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1620 : Tree := (.bad r207)
theorem valid1620 : node1620.valid ![1,6,1,0,0,1,4,0] ![5,10,1,0,0,5,4,3]=true := by decide +kernel
def node1621 : Tree := .branch 6 4 node1619 node1620
theorem valid1621 : node1621.valid ![1,6,1,0,0,1,0,0] ![5,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1619,valid1620⟩
def node1622 : Tree := .branch 5 1 node1604 node1621
theorem valid1622 : node1622.valid ![1,6,1,0,0,0,0,0] ![5,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1604,valid1621⟩
def node1623 : Tree := .branch 1 6 node1603 node1622
theorem valid1623 : node1623.valid ![1,5,1,0,0,0,0,0] ![5,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1603,valid1622⟩
def node1624 : Tree := .branch 0 1 node1600 node1623
theorem valid1624 : node1624.valid ![0,5,1,0,0,0,0,0] ![5,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1600,valid1623⟩
def node1625 : Tree := .branch 1 5 node1591 node1624
theorem valid1625 : node1625.valid ![0,4,1,0,0,0,0,0] ![5,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1591,valid1624⟩
def node1626 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 7 2 .skip (.bad r28)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid1626 : node1626.valid ![0,4,1,0,1,0,0,0] ![0,4,1,0,1,4,4,3]=true := by decide +kernel
def node1627 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid1627 : node1627.valid ![1,4,1,0,1,0,0,0] ![1,4,1,0,1,4,4,3]=true := by decide +kernel
def node1628 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 7 3 (.branch 6 4 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.bad r27))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r212)))) (.bad r4704))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r4705)))) (.bad r25)) (.bad r24)))
theorem valid1628 : node1628.valid ![2,4,1,0,1,0,0,0] ![5,4,1,0,1,4,4,3]=true := by decide +kernel
def node1629 : Tree := .branch 0 2 node1627 node1628
theorem valid1629 : node1629.valid ![1,4,1,0,1,0,0,0] ![5,4,1,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1627,valid1628⟩
def node1630 : Tree := .branch 0 1 node1626 node1629
theorem valid1630 : node1630.valid ![0,4,1,0,1,0,0,0] ![5,4,1,0,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1626,valid1629⟩
def node1631 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r1279))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r1281))) (.bad r45)) (.bad r1280))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r1282))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1068))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r1283))) (.bad r57)) (.bad r1067))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1631 : node1631.valid ![0,4,1,0,2,0,0,0] ![0,4,1,0,7,4,3,2]=true := by decide +kernel
def node1632 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r1279))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r1281))) (.bad r45)) (.bad r1280))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r57)) (.bad r221)) (.bad r1068))) (.bad r1067))) (.branch 6 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r53)) (.bad r58))) (.bad r222)) (.bad r1282))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1632 : node1632.valid ![1,4,1,0,2,0,0,0] ![1,4,1,0,6,4,3,2]=true := by decide +kernel
def node1633 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37)))
theorem valid1633 : node1633.valid ![2,4,1,0,2,0,0,0] ![2,4,1,0,2,3,3,2]=true := by decide +kernel
def node1634 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r39))) (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r1279))) (.bad r38)) (.bad r215))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r6853)))) (.bad r37)))
theorem valid1634 : node1634.valid ![3,4,1,0,2,0,0,0] ![5,4,1,0,2,3,3,2]=true := by decide +kernel
def node1635 : Tree := .branch 0 3 node1633 node1634
theorem valid1635 : node1635.valid ![2,4,1,0,2,0,0,0] ![5,4,1,0,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1633,valid1634⟩
def node1636 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1281)) (.bad r3905))) (.bad r45)) (.bad r1280))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r1067))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r3907))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r1068)) (.bad r1282))) (.bad r220)) (.bad r219)) (.bad r3906)))
theorem valid1636 : node1636.valid ![2,4,1,0,3,0,0,0] ![2,4,1,0,6,3,2,2]=true := by decide +kernel
def node1637 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1281))) (.branch 5 2 (.branch 7 1 .skip (.bad r218)) (.bad r3905))) (.bad r45)) (.bad r1280))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1067)) (.bad r1283)))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r3907))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 0 4 (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221)) (.bad r5599))) (.bad r1068)) (.bad r1282))) (.bad r220)) (.bad r219)) (.bad r3906)))
theorem valid1637 : node1637.valid ![3,4,1,0,3,0,0,0] ![5,4,1,0,6,3,2,2]=true := by decide +kernel
def node1638 : Tree := .branch 0 3 node1636 node1637
theorem valid1638 : node1638.valid ![2,4,1,0,3,0,0,0] ![5,4,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1636,valid1637⟩
def node1639 : Tree := (.bad r217)
theorem valid1639 : node1639.valid ![2,4,1,0,3,0,3,0] ![5,4,1,0,6,3,3,2]=true := by decide +kernel
def node1640 : Tree := .branch 6 3 node1638 node1639
theorem valid1640 : node1640.valid ![2,4,1,0,3,0,0,0] ![5,4,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1638,valid1639⟩
def node1641 : Tree := .branch 4 3 node1635 node1640
theorem valid1641 : node1641.valid ![2,4,1,0,2,0,0,0] ![5,4,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1635,valid1640⟩
def node1642 : Tree := (.bad r3904)
theorem valid1642 : node1642.valid ![2,4,1,0,2,4,0,0] ![5,4,1,0,6,4,3,2]=true := by decide +kernel
def node1643 : Tree := .branch 5 4 node1641 node1642
theorem valid1643 : node1643.valid ![2,4,1,0,2,0,0,0] ![5,4,1,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1641,valid1642⟩
def node1644 : Tree := .branch 0 2 node1632 node1643
theorem valid1644 : node1644.valid ![1,4,1,0,2,0,0,0] ![5,4,1,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1632,valid1643⟩
def node1645 : Tree := (.bad r2841)
theorem valid1645 : node1645.valid ![1,4,1,0,7,0,0,0] ![5,4,1,0,7,4,3,2]=true := by decide +kernel
def node1646 : Tree := .branch 4 7 node1644 node1645
theorem valid1646 : node1646.valid ![1,4,1,0,2,0,0,0] ![5,4,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1644,valid1645⟩
def node1647 : Tree := .branch 0 1 node1631 node1646
theorem valid1647 : node1647.valid ![0,4,1,0,2,0,0,0] ![5,4,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1631,valid1646⟩
def node1648 : Tree := (.bad r34)
theorem valid1648 : node1648.valid ![0,4,1,0,2,0,4,0] ![5,4,1,0,7,4,4,2]=true := by decide +kernel
def node1649 : Tree := .branch 6 4 node1647 node1648
theorem valid1649 : node1649.valid ![0,4,1,0,2,0,0,0] ![5,4,1,0,7,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1647,valid1648⟩
def node1650 : Tree := (.bad r214)
theorem valid1650 : node1650.valid ![0,4,1,0,2,0,0,3] ![5,4,1,0,7,4,4,3]=true := by decide +kernel
def node1651 : Tree := .branch 7 3 node1649 node1650
theorem valid1651 : node1651.valid ![0,4,1,0,2,0,0,0] ![5,4,1,0,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1649,valid1650⟩
def node1652 : Tree := .branch 4 2 node1630 node1651
theorem valid1652 : node1652.valid ![0,4,1,0,1,0,0,0] ![5,4,1,0,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1630,valid1651⟩
def node1653 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1496))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r1497))) (.bad r24)))
theorem valid1653 : node1653.valid ![0,5,1,0,1,0,0,0] ![0,5,1,0,1,4,3,3]=true := by decide +kernel
def node1654 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1496))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1700))) (.bad r1497))) (.bad r24)) (.bad r1699)))
theorem valid1654 : node1654.valid ![0,6,1,0,1,0,0,0] ![0,6,1,0,1,4,3,3]=true := by decide +kernel
def node1655 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23)))) (.branch 1 9 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r2104))) (.branch 7 3 (.branch 6 1 .skip (.branch 7 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2497))) (.bad r2104))) (.bad r2276)))) (.bad r211))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r1496)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1918))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1700))) (.bad r1497))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2499)) (.bad r212))) (.bad r1496))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 9 .skip (.bad r2318))) (.bad r2058))) (.branch 5 3 (.branch 7 1 .skip (.bad r1700)) (.bad r1918))) (.bad r1497)) (.bad r2057)))) (.bad r24)) (.bad r1699)))
theorem valid1655 : node1655.valid ![0,7,1,0,1,0,0,0] ![0,10,1,0,1,4,3,3]=true := by decide +kernel
def node1656 : Tree := .branch 1 7 node1654 node1655
theorem valid1656 : node1656.valid ![0,6,1,0,1,0,0,0] ![0,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1654,valid1655⟩
def node1657 : Tree := .branch 1 6 node1653 node1656
theorem valid1657 : node1657.valid ![0,5,1,0,1,0,0,0] ![0,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1653,valid1656⟩
def node1658 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1496))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r1497))) (.bad r24)))
theorem valid1658 : node1658.valid ![1,5,1,0,1,0,0,0] ![1,5,1,0,1,4,3,3]=true := by decide +kernel
def node1659 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1496))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r4027))) (.bad r1497))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r1496)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r4027))) (.bad r1497)))) (.bad r24)) (.bad r4026)))
theorem valid1659 : node1659.valid ![2,5,1,0,1,0,0,0] ![5,5,1,0,1,4,3,3]=true := by decide +kernel
def node1660 : Tree := .branch 0 2 node1658 node1659
theorem valid1660 : node1660.valid ![1,5,1,0,1,0,0,0] ![5,5,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1658,valid1659⟩
def node1661 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r3079))) (.bad r1497)) (.bad r3078))) (.bad r24)) (.bad r1699)))
theorem valid1661 : node1661.valid ![1,6,1,0,1,0,0,0] ![1,6,1,0,1,4,3,3]=true := by decide +kernel
def node1662 : Tree := (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 1 10 .skip (.branch 7 1 .skip (.bad r2497))) (.branch 7 1 (.branch 1 10 .skip (.bad r2498)) (.bad r211)))) (.bad r2104))))
theorem valid1662 : node1662.valid ![1,7,1,0,1,0,0,0] ![1,10,1,0,1,0,3,2]=true := by decide +kernel
def node1663 : Tree := (.branch 6 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r1496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r1700)) (.bad r1918))) (.bad r1497)) (.bad r3078))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r1496)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1700))) (.branch 6 1 (.branch 7 1 .skip (.bad r2058)) (.bad r1918))) (.bad r1497)) (.bad r2057))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2057)) (.bad r1918)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1496)) (.bad r1700))) (.bad r2058))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r2058))) (.branch 7 1 (.branch 5 3 .skip (.bad r1918)) (.bad r2500))) (.bad r3495))) (.bad r3417))) (.bad r3321))) (.bad r1699))
theorem valid1663 : node1663.valid ![1,7,1,0,1,1,0,0] ![1,10,1,0,1,4,3,2]=true := by decide +kernel
def node1664 : Tree := .branch 5 1 node1662 node1663
theorem valid1664 : node1664.valid ![1,7,1,0,1,0,0,0] ![1,10,1,0,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1662,valid1663⟩
def node1665 : Tree := (.bad r3203)
theorem valid1665 : node1665.valid ![1,7,1,0,1,0,0,3] ![1,10,1,0,1,4,3,3]=true := by decide +kernel
def node1666 : Tree := .branch 7 3 node1664 node1665
theorem valid1666 : node1666.valid ![1,7,1,0,1,0,0,0] ![1,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1664,valid1665⟩
def node1667 : Tree := .branch 1 7 node1661 node1666
theorem valid1667 : node1667.valid ![1,6,1,0,1,0,0,0] ![1,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1661,valid1666⟩
def node1668 : Tree := (.branch 0 3 (.branch 7 1 .skip (.branch 6 3 (.branch 1 7 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23)))) (.branch 7 3 (.branch 6 1 .skip (.branch 6 2 (.branch 1 9 .skip (.branch 7 2 .skip (.bad r2104))) (.branch 7 2 (.branch 1 9 .skip (.bad r3416)) (.bad r23)))) (.bad r3203))) (.bad r211))) (.branch 1 9 (.branch 6 1 (.branch 7 3 .skip (.branch 1 7 .skip (.bad r3203))) (.branch 7 3 (.branch 0 4 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 8 .skip (.bad r2104)) (.bad r23))) (.bad r211))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 0 5 (.branch 6 2 .skip (.bad r23)) (.bad r7079))) (.bad r211))) .skip)) (.bad r22))) .skip))
theorem valid1668 : node1668.valid ![2,6,1,0,1,0,0,0] ![5,9,1,0,1,0,3,3]=true := by decide +kernel
def node1669 : Tree := (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r1496)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r3079))) (.bad r1497)) (.bad r3078))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3417)) (.bad r212))) (.bad r1496))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 8 .skip (.bad r3321))) (.bad r3079))) (.branch 5 3 (.branch 7 1 .skip (.bad r1700)) (.bad r1918))) (.bad r1497)) (.bad r3078)))) (.branch 1 9 (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r212))) (.bad r1496))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 7 .skip (.bad r4946))) (.bad r3079))) (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 (.branch 5 4 .skip (.bad r213)) (.bad r1918)) (.bad r6024))) (.bad r1700))) (.bad r1497)) (.bad r3078))) .skip)) (.bad r24)) (.bad r1699))
theorem valid1669 : node1669.valid ![2,6,1,0,1,1,0,0] ![5,9,1,0,1,4,3,3]=true := by decide +kernel
def node1670 : Tree := .branch 5 1 node1668 node1669
theorem valid1670 : node1670.valid ![2,6,1,0,1,0,0,0] ![5,9,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1668,valid1669⟩
def node1671 : Tree := .skip
theorem valid1671 : node1671.valid ![2,10,1,0,1,0,0,0] ![5,10,1,0,1,4,3,3]=true := by decide +kernel
def node1672 : Tree := .branch 1 10 node1670 node1671
theorem valid1672 : node1672.valid ![2,6,1,0,1,0,0,0] ![5,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1670,valid1671⟩
def node1673 : Tree := .branch 0 2 node1667 node1672
theorem valid1673 : node1673.valid ![1,6,1,0,1,0,0,0] ![5,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1667,valid1672⟩
def node1674 : Tree := .branch 1 6 node1660 node1673
theorem valid1674 : node1674.valid ![1,5,1,0,1,0,0,0] ![5,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1660,valid1673⟩
def node1675 : Tree := .branch 0 1 node1657 node1674
theorem valid1675 : node1675.valid ![0,5,1,0,1,0,0,0] ![5,10,1,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1657,valid1674⟩
def node1676 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1281)) (.bad r1500))) (.bad r45)) (.bad r1280))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r1502))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r222))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1068))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221)) (.bad r1283))) (.bad r1067))) (.bad r220)) (.bad r219)) (.bad r1501))) (.bad r217)))
theorem valid1676 : node1676.valid ![0,5,1,0,2,0,0,0] ![0,5,1,0,7,3,3,2]=true := by decide +kernel
def node1677 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1701))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r1702))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1281))) (.branch 5 2 (.branch 7 1 .skip (.bad r218)) (.bad r1500))) (.bad r45)) (.bad r1280))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r1282)) (.bad r1704))) (.branch 7 1 (.branch 4 5 .skip (.branch 4 6 (.branch 6 1 .skip (.bad r221)) (.bad r1283))) (.bad r1502))) (.bad r219)) (.bad r1501)) (.bad r1703))) (.bad r217)))
theorem valid1677 : node1677.valid ![0,6,1,0,2,0,0,0] ![0,6,1,0,6,3,3,2]=true := by decide +kernel
def node1678 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1498))) (.bad r1701))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1279))) (.bad r1920))) (.bad r1702)) (.bad r1919))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1498)) (.bad r1701)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2320))) (.bad r1920))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1279)) (.bad r2319))) (.bad r2060))) (.bad r1702)) (.bad r1919))) (.bad r2059)))
theorem valid1678 : node1678.valid ![0,7,1,0,2,0,0,0] ![0,10,1,0,2,3,3,2]=true := by decide +kernel
def node1679 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1921))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r218))) (.branch 6 1 (.branch 7 1 .skip (.bad r1281)) (.bad r1500))) (.bad r45)) (.bad r1280))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1877))) (.branch 4 5 (.branch 7 1 .skip (.bad r1282)) (.bad r1704))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1283)) (.bad r1502)) (.bad r1876))) (.bad r219)) (.bad r1501)) (.bad r1703)))
theorem valid1679 : node1679.valid ![0,7,1,0,3,0,0,0] ![0,7,1,0,6,2,2,2]=true := by decide +kernel
def node1680 : Tree := (.branch 7 2 (.branch 4 6 (.branch 7 1 (.branch 1 9 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1876))) (.branch 5 1 (.branch 6 1 .skip (.bad r1704)) (.bad r2105))) (.bad r1501)) (.bad r1703))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r2105)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1704)) (.bad r2323))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r2503))) (.branch 4 4 (.branch 6 1 .skip (.bad r2323)) (.bad r2504))) (.bad r2502))) (.bad r2321))) (.branch 6 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2322))) (.branch 1 9 (.branch 5 1 .skip (.bad r1502)) (.bad r2324))) (.bad r1281)) (.bad r1877)) (.bad r1921))) (.bad r2106)) (.bad r2062))
theorem valid1680 : node1680.valid ![0,8,1,0,3,0,0,0] ![0,10,1,0,6,2,2,2]=true := by decide +kernel
def node1681 : Tree := .branch 1 8 node1679 node1680
theorem valid1681 : node1681.valid ![0,7,1,0,3,0,0,0] ![0,10,1,0,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1679,valid1680⟩
def node1682 : Tree := (.bad r217)
theorem valid1682 : node1682.valid ![0,7,1,0,3,0,3,0] ![0,10,1,0,6,2,3,2]=true := by decide +kernel
def node1683 : Tree := .branch 6 3 node1681 node1682
theorem valid1683 : node1683.valid ![0,7,1,0,3,0,0,0] ![0,10,1,0,6,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1681,valid1682⟩
def node1684 : Tree := (.bad r1875)
theorem valid1684 : node1684.valid ![0,7,1,0,3,3,0,0] ![0,10,1,0,6,3,3,2]=true := by decide +kernel
def node1685 : Tree := .branch 5 3 node1683 node1684
theorem valid1685 : node1685.valid ![0,7,1,0,3,0,0,0] ![0,10,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1683,valid1684⟩
def node1686 : Tree := .branch 4 3 node1678 node1685
theorem valid1686 : node1686.valid ![0,7,1,0,2,0,0,0] ![0,10,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1678,valid1685⟩
def node1687 : Tree := .branch 1 7 node1677 node1686
theorem valid1687 : node1687.valid ![0,6,1,0,2,0,0,0] ![0,10,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1677,valid1686⟩
def node1688 : Tree := (.bad r1660)
theorem valid1688 : node1688.valid ![0,6,1,0,7,0,0,0] ![0,10,1,0,7,3,3,2]=true := by decide +kernel
def node1689 : Tree := .branch 4 7 node1687 node1688
theorem valid1689 : node1689.valid ![0,6,1,0,2,0,0,0] ![0,10,1,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1687,valid1688⟩
def node1690 : Tree := .branch 1 6 node1676 node1689
theorem valid1690 : node1690.valid ![0,5,1,0,2,0,0,0] ![0,10,1,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1676,valid1689⟩
def node1691 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r1281))) (.bad r1280))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1067)) (.bad r1283)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1502)) (.bad r2930))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1068)) (.bad r1282)) (.bad r2929))) (.bad r219)) (.bad r1501))) (.bad r217)) (.bad r2928)))
theorem valid1691 : node1691.valid ![1,5,1,0,2,0,0,0] ![1,5,1,0,6,3,3,2]=true := by decide +kernel
def node1692 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r4028))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r4029))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1498))) (.bad r4028))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39)) (.bad r5808))) (.bad r216))) (.bad r37)) (.bad r4029))))
theorem valid1692 : node1692.valid ![2,5,1,0,2,0,0,0] ![5,5,1,0,2,3,3,2]=true := by decide +kernel
def node1693 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r1281))) (.bad r1280))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r1067)) (.bad r1283)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1502)) (.bad r2930))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1068)) (.bad r1282)) (.bad r2929))) (.bad r219)) (.bad r1501)))
theorem valid1693 : node1693.valid ![2,5,1,0,3,0,0,0] ![2,5,1,0,6,2,2,2]=true := by decide +kernel
def node1694 : Tree := (.branch 4 4 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r218))) (.branch 6 1 (.branch 7 1 .skip (.bad r1281)) (.bad r1500))) (.bad r45)) (.bad r1280))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r1281))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1281)) (.bad r6988)))) (.bad r5809))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r1067)) (.bad r5810))) (.bad r1283))) (.branch 4 5 (.branch 5 1 .skip (.bad r1502)) (.bad r2930))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.branch 0 4 (.branch 4 6 .skip (.bad r1068)) (.bad r5811))) (.bad r1282)) (.bad r2929))) (.bad r219)) (.bad r1501)))
theorem valid1694 : node1694.valid ![3,5,1,0,3,0,0,0] ![5,5,1,0,6,2,2,2]=true := by decide +kernel
def node1695 : Tree := .branch 0 3 node1693 node1694
theorem valid1695 : node1695.valid ![2,5,1,0,3,0,0,0] ![5,5,1,0,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1693,valid1694⟩
def node1696 : Tree := (.bad r217)
theorem valid1696 : node1696.valid ![2,5,1,0,3,0,3,0] ![5,5,1,0,6,2,3,2]=true := by decide +kernel
def node1697 : Tree := .branch 6 3 node1695 node1696
theorem valid1697 : node1697.valid ![2,5,1,0,3,0,0,0] ![5,5,1,0,6,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1695,valid1696⟩
def node1698 : Tree := (.bad r2928)
theorem valid1698 : node1698.valid ![2,5,1,0,3,3,0,0] ![5,5,1,0,6,3,3,2]=true := by decide +kernel
def node1699 : Tree := .branch 5 3 node1697 node1698
theorem valid1699 : node1699.valid ![2,5,1,0,3,0,0,0] ![5,5,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1697,valid1698⟩
def node1700 : Tree := .branch 4 3 node1692 node1699
theorem valid1700 : node1700.valid ![2,5,1,0,2,0,0,0] ![5,5,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1692,valid1699⟩
def node1701 : Tree := .branch 0 2 node1691 node1700
theorem valid1701 : node1701.valid ![1,5,1,0,2,0,0,0] ![5,5,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1691,valid1700⟩
def node1702 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1701))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r3081))) (.bad r1702))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r1281))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r1282)) (.bad r1704))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1283)) (.bad r1502)) (.bad r2929))) (.bad r1501)) (.bad r1703))) (.bad r2928)) (.bad r3082)))
theorem valid1702 : node1702.valid ![1,6,1,0,2,0,0,0] ![1,6,1,0,6,3,2,2]=true := by decide +kernel
def node1703 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1498)) (.bad r1701)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1279))) (.bad r1920))) (.bad r1702)) (.bad r1919))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2501)) (.bad r1498))) (.bad r1701))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2320))) (.bad r1920))) (.branch 5 2 (.branch 7 1 .skip (.bad r2060)) (.bad r3322))) (.bad r1702)) (.bad r1919))))
theorem valid1703 : node1703.valid ![1,7,1,0,2,0,0,0] ![1,10,1,0,2,3,2,2]=true := by decide +kernel
def node1704 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1281)) (.bad r1921))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1877))) (.branch 4 5 (.branch 7 1 .skip (.bad r1282)) (.bad r1704))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1502)) (.bad r1876)) (.bad r3204))) (.bad r1501)) (.bad r1703))) (.branch 6 2 (.branch 4 6 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2502))) (.branch 5 2 (.branch 1 10 .skip (.bad r2504)) (.bad r1703))) (.bad r2105))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1877)) (.bad r2324))) (.bad r3324))) (.branch 7 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2323))) (.branch 1 9 (.branch 5 1 .skip (.bad r1876)) (.bad r3419))) (.bad r1500)) (.bad r1704)) (.bad r1921))) (.bad r2106)) (.bad r3323))) (.bad r1875)) (.bad r3082))
theorem valid1704 : node1704.valid ![1,7,1,0,3,0,0,0] ![1,10,1,0,6,3,2,2]=true := by decide +kernel
def node1705 : Tree := .branch 4 3 node1703 node1704
theorem valid1705 : node1705.valid ![1,7,1,0,2,0,0,0] ![1,10,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1703,valid1704⟩
def node1706 : Tree := .branch 1 7 node1702 node1705
theorem valid1706 : node1706.valid ![1,6,1,0,2,0,0,0] ![1,10,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1702,valid1705⟩
def node1707 : Tree := (.branch 1 7 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1498))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r3081))) (.bad r1702))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1498)) (.bad r1701)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r2320))) (.bad r1920))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1279)) (.bad r3322))) (.bad r3081))) (.bad r1702)) (.bad r1919))))
theorem valid1707 : node1707.valid ![2,6,1,0,2,0,0,0] ![2,9,1,0,2,3,2,2]=true := by decide +kernel
def node1708 : Tree := (.branch 1 9 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1498))) (.bad r1701))) (.branch 7 2 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r1279)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r4224))) (.bad r4947))) (.bad r1919))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6028))) (.bad r6026)) .skip)) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r216)) (.bad r1920)) (.bad r6027))) (.bad r3081))) (.bad r1702))) .skip)
theorem valid1708 : node1708.valid ![3,6,1,0,2,0,0,0] ![5,9,1,0,2,3,2,2]=true := by decide +kernel
def node1709 : Tree := .branch 0 3 node1707 node1708
theorem valid1709 : node1709.valid ![2,6,1,0,2,0,0,0] ![5,9,1,0,2,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1707,valid1708⟩

end
end Profile61

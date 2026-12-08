import Profile60Boxes17
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows14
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
def node1620 : Tree := .branch 0 1 node1596 node1619
theorem valid1620 : node1620.valid ![0,5,3,0,0,0,0] ![5,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1596,valid1619⟩
def node1621 : Tree := (.bad r837)
theorem valid1621 : node1621.valid ![0,5,3,0,6,0,0] ![5,10,3,0,6,4,3]=true := by decide +kernel
def node1622 : Tree := .branch 4 6 node1620 node1621
theorem valid1622 : node1622.valid ![0,5,3,0,0,0,0] ![5,10,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1620,valid1621⟩
def node1623 : Tree := .branch 1 5 node1587 node1622
theorem valid1623 : node1623.valid ![0,4,3,0,0,0,0] ![5,10,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1587,valid1622⟩
def node1624 : Tree := (.bad r733)
theorem valid1624 : node1624.valid ![0,4,3,0,0,0,4] ![5,10,3,0,6,4,4]=true := by decide +kernel
def node1625 : Tree := .branch 6 4 node1623 node1624
theorem valid1625 : node1625.valid ![0,4,3,0,0,0,0] ![5,10,3,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1623,valid1624⟩
def node1626 : Tree := .branch 1 4 node1576 node1625
theorem valid1626 : node1626.valid ![0,3,3,0,0,0,0] ![5,10,3,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1576,valid1625⟩
def node1627 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r616))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r179))) (.bad r619))) (.bad r178)) (.bad r618))) (.bad r494))) (.bad r176)) (.bad r617)))
theorem valid1627 : node1627.valid ![0,3,3,1,0,0,0] ![0,3,3,1,5,4,3]=true := by decide +kernel
def node1628 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 2 (.branch 5 4 .skip (.bad r102)) (.bad r2174))) (.bad r616))) (.bad r175))))
theorem valid1628 : node1628.valid ![1,3,3,1,0,0,0] ![5,3,3,1,0,4,3]=true := by decide +kernel
def node1629 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r619)) (.bad r1563))) (.bad r178)) (.bad r618))) (.bad r494))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r141)) (.bad r2175)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r144))) (.branch 4 4 (.branch 6 1 .skip (.bad r495)) (.bad r1563))) (.bad r178)) (.bad r618))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r3122))) (.bad r619))) (.branch 4 4 (.branch 6 1 .skip (.bad r495)) (.bad r1563))) (.bad r178)) (.bad r618)))) (.bad r494)))) (.bad r176)) (.bad r617))
theorem valid1629 : node1629.valid ![1,3,3,1,1,0,0] ![5,3,3,1,5,4,3]=true := by decide +kernel
def node1630 : Tree := .branch 4 1 node1628 node1629
theorem valid1630 : node1630.valid ![1,3,3,1,0,0,0] ![5,3,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1628,valid1629⟩
def node1631 : Tree := .branch 0 1 node1627 node1630
theorem valid1631 : node1631.valid ![0,3,3,1,0,0,0] ![5,3,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1627,valid1630⟩
def node1632 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r497))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r378)))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r621))) (.bad r498))) (.bad r146)) (.bad r620)))
theorem valid1632 : node1632.valid ![0,3,3,2,0,0,0] ![0,3,3,2,4,3,3]=true := by decide +kernel
def node1633 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r180)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r181))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r378))) (.bad r1565))) (.bad r498)) (.bad r1564))) (.bad r146)) (.bad r620))) (.branch 6 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r378))) (.bad r1565))) (.bad r498)) (.bad r1564))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1565))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r378)) (.bad r3124))) (.bad r621))) (.bad r498)) (.bad r1564)))) (.bad r620))) (.bad r2176)))
theorem valid1633 : node1633.valid ![1,3,3,2,0,0,0] ![5,3,3,2,4,3,3]=true := by decide +kernel
def node1634 : Tree := .branch 0 1 node1632 node1633
theorem valid1634 : node1634.valid ![0,3,3,2,0,0,0] ![5,3,3,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1632,valid1633⟩
def node1635 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r622))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r380))) (.branch 4 3 (.branch 6 1 .skip (.bad r186)) (.bad r501))) (.bad r379))) (.bad r185)) (.bad r623))) (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r189)) (.bad r382)) (.bad r503))) (.bad r502))) (.branch 6 2 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r625))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r504))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 7 .skip (.bad r611))) (.branch 3 7 (.branch 5 1 .skip (.bad r385)) (.bad r505))) (.bad r196)) (.bad r610)) (.bad r626))) (.bad r383))) (.bad r624)) (.bad r191)) (.bad r381)))
theorem valid1635 : node1635.valid ![0,3,3,3,0,0,0] ![0,3,3,8,4,3,2]=true := by decide +kernel
def node1636 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r622))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r379)) (.bad r501)))) (.branch 5 1 (.branch 4 3 .skip (.bad r380)) (.bad r1567))) (.bad r623))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r500))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r379)) (.bad r501)))) (.branch 5 1 (.branch 4 3 .skip (.bad r380)) (.bad r1567))) (.bad r623))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r379)) (.bad r3126))) (.bad r501))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r380)) (.bad r3127))) (.bad r1567))) (.bad r623)))))
theorem valid1636 : node1636.valid ![1,3,3,3,0,0,0] ![5,3,3,3,3,2,2]=true := by decide +kernel
def node1637 : Tree := (.branch 3 5 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r502))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r382))) (.bad r503))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r193))) (.branch 4 1 (.branch 6 1 .skip (.bad r504)) (.bad r625))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 7 .skip (.bad r611))) (.branch 3 7 (.branch 5 1 .skip (.bad r385)) (.bad r505))) (.bad r610)) (.bad r626))) (.bad r1523)))
theorem valid1637 : node1637.valid ![1,3,3,4,0,0,0] ![1,3,3,8,2,2,1]=true := by decide +kernel
def node1638 : Tree := (.branch 3 8 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r502)) (.bad r1522)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r382))) (.bad r503))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r610)) (.bad r505)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1524)) (.bad r626))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r611)) (.bad r504)) (.bad r625))) (.bad r1523))) (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r502)) (.bad r1522)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r382)) (.bad r3129))) (.bad r503))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r626))) (.branch 3 6 (.branch 6 1 .skip (.bad r504)) (.bad r2641))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r505)) (.bad r3132))) (.bad r1524)) (.bad r625))) (.bad r1523)) (.bad r2640)))) (.bad r2177))
theorem valid1638 : node1638.valid ![2,3,3,4,0,0,0] ![5,3,3,8,2,2,1]=true := by decide +kernel
def node1639 : Tree := .branch 0 2 node1637 node1638
theorem valid1639 : node1639.valid ![1,3,3,4,0,0,0] ![5,3,3,8,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1637,valid1638⟩
def node1640 : Tree := (.bad r624)
theorem valid1640 : node1640.valid ![1,3,3,4,3,0,0] ![5,3,3,8,3,2,1]=true := by decide +kernel
def node1641 : Tree := .branch 4 3 node1639 node1640
theorem valid1641 : node1641.valid ![1,3,3,4,0,0,0] ![5,3,3,8,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1639,valid1640⟩
def node1642 : Tree := (.bad r1568)
theorem valid1642 : node1642.valid ![1,3,3,4,0,0,2] ![5,3,3,8,3,2,2]=true := by decide +kernel
def node1643 : Tree := .branch 6 2 node1641 node1642
theorem valid1643 : node1643.valid ![1,3,3,4,0,0,0] ![5,3,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1641,valid1642⟩
def node1644 : Tree := .branch 3 4 node1636 node1643
theorem valid1644 : node1644.valid ![1,3,3,3,0,0,0] ![5,3,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1636,valid1643⟩
def node1645 : Tree := (.bad r1521)
theorem valid1645 : node1645.valid ![1,3,3,3,4,0,0] ![5,3,3,8,4,2,2]=true := by decide +kernel
def node1646 : Tree := .branch 4 4 node1644 node1645
theorem valid1646 : node1646.valid ![1,3,3,3,0,0,0] ![5,3,3,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1644,valid1645⟩
def node1647 : Tree := (.bad r1566)
theorem valid1647 : node1647.valid ![1,3,3,3,0,3,0] ![5,3,3,8,4,3,2]=true := by decide +kernel
def node1648 : Tree := .branch 5 3 node1646 node1647
theorem valid1648 : node1648.valid ![1,3,3,3,0,0,0] ![5,3,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1646,valid1647⟩
def node1649 : Tree := .branch 0 1 node1635 node1648
theorem valid1649 : node1649.valid ![0,3,3,3,0,0,0] ![5,3,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1635,valid1648⟩
def node1650 : Tree := (.bad r184)
theorem valid1650 : node1650.valid ![0,3,3,3,0,0,3] ![5,3,3,8,4,3,3]=true := by decide +kernel
def node1651 : Tree := .branch 6 3 node1649 node1650
theorem valid1651 : node1651.valid ![0,3,3,3,0,0,0] ![5,3,3,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1649,valid1650⟩
def node1652 : Tree := .branch 3 3 node1634 node1651
theorem valid1652 : node1652.valid ![0,3,3,2,0,0,0] ![5,3,3,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1634,valid1651⟩
def node1653 : Tree := (.bad r499)
theorem valid1653 : node1653.valid ![0,3,3,2,5,0,0] ![5,3,3,8,5,3,3]=true := by decide +kernel
def node1654 : Tree := .branch 4 5 node1652 node1653
theorem valid1654 : node1654.valid ![0,3,3,2,0,0,0] ![5,3,3,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1652,valid1653⟩
def node1655 : Tree := (.bad r496)
theorem valid1655 : node1655.valid ![0,3,3,2,0,4,0] ![5,3,3,8,5,4,3]=true := by decide +kernel
def node1656 : Tree := .branch 5 4 node1654 node1655
theorem valid1656 : node1656.valid ![0,3,3,2,0,0,0] ![5,3,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1654,valid1655⟩
def node1657 : Tree := .branch 3 2 node1631 node1656
theorem valid1657 : node1657.valid ![0,3,3,1,0,0,0] ![5,3,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1631,valid1656⟩
def node1658 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r616))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r178)) (.bad r495)) (.bad r619))) (.bad r618))) (.bad r494))) (.bad r176)) (.bad r617)))
theorem valid1658 : node1658.valid ![0,4,3,1,0,0,0] ![0,4,3,1,4,4,3]=true := by decide +kernel
def node1659 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r616))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1616))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r618))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r495))) (.bad r619))) (.bad r494)) (.bad r1617))) (.bad r617)))
theorem valid1659 : node1659.valid ![1,4,3,1,0,0,0] ![1,4,3,1,4,3,3]=true := by decide +kernel
def node1660 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r616))) (.bad r737)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1616))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r618)) (.bad r1563)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r495))) (.bad r619))) (.bad r494)) (.bad r1617))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3248))) (.bad r1616))) (.bad r738))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r618)) (.bad r1563)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r495)) (.bad r3249))) (.bad r619))) (.bad r494)) (.bad r1617)))) (.bad r617)))
theorem valid1660 : node1660.valid ![2,4,3,1,0,0,0] ![5,4,3,1,4,3,3]=true := by decide +kernel
def node1661 : Tree := .branch 0 2 node1659 node1660
theorem valid1661 : node1661.valid ![1,4,3,1,0,0,0] ![5,4,3,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1659,valid1660⟩
def node1662 : Tree := (.bad r1615)
theorem valid1662 : node1662.valid ![1,4,3,1,0,4,0] ![5,4,3,1,4,4,3]=true := by decide +kernel
def node1663 : Tree := .branch 5 4 node1661 node1662
theorem valid1663 : node1663.valid ![1,4,3,1,0,0,0] ![5,4,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1661,valid1662⟩
def node1664 : Tree := .branch 0 1 node1658 node1663
theorem valid1664 : node1664.valid ![0,4,3,1,0,0,0] ![5,4,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1658,valid1663⟩
def node1665 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r616))) (.bad r737)))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r103))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r851))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r495))) (.branch 5 1 (.branch 6 1 .skip (.bad r619)) (.bad r840))) (.bad r178)) (.bad r618)))) (.bad r850)) (.bad r176)) (.bad r617)))
theorem valid1665 : node1665.valid ![0,5,3,1,0,0,0] ![0,5,3,1,4,4,3]=true := by decide +kernel
def node1666 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r616)) (.bad r737)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r618)) (.bad r840)))) (.branch 5 1 (.branch 4 4 .skip (.bad r619)) (.bad r851))) (.bad r948))) (.bad r850)))
theorem valid1666 : node1666.valid ![0,6,3,1,0,0,0] ![0,6,3,1,4,3,2]=true := by decide +kernel
def node1667 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r616)) (.bad r737)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1328))) (.bad r1199))) (.bad r1198)))) (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1081))) (.branch 4 3 (.branch 6 1 .skip (.bad r851)) (.bad r1082))) (.bad r948)) (.bad r1080))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1330))) (.branch 5 2 (.branch 1 10 .skip (.bad r1426)) (.bad r1080))) (.bad r1082))) (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1329))) (.branch 1 9 (.branch 5 1 .skip (.bad r851)) (.bad r1331))) (.bad r947)) (.bad r1081))) (.bad r1201)) (.bad r1200))) (.bad r850)))
theorem valid1667 : node1667.valid ![0,7,3,1,0,0,0] ![0,10,3,1,4,3,2]=true := by decide +kernel
def node1668 : Tree := .branch 1 7 node1666 node1667
theorem valid1668 : node1668.valid ![0,6,3,1,0,0,0] ![0,10,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1666,valid1667⟩
def node1669 : Tree := (.bad r946)
theorem valid1669 : node1669.valid ![0,6,3,1,0,4,0] ![0,10,3,1,4,4,2]=true := by decide +kernel
def node1670 : Tree := .branch 5 4 node1668 node1669
theorem valid1670 : node1670.valid ![0,6,3,1,0,0,0] ![0,10,3,1,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1668,valid1669⟩
def node1671 : Tree := (.bad r958)
theorem valid1671 : node1671.valid ![0,6,3,1,0,0,3] ![0,10,3,1,4,4,3]=true := by decide +kernel
def node1672 : Tree := .branch 6 3 node1670 node1671
theorem valid1672 : node1672.valid ![0,6,3,1,0,0,0] ![0,10,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1670,valid1671⟩
def node1673 : Tree := .branch 1 6 node1665 node1672
theorem valid1673 : node1673.valid ![0,5,3,1,0,0,0] ![0,10,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1665,valid1672⟩
def node1674 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r616))) (.bad r737)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r738))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r618)) (.bad r840)))) (.branch 5 1 (.branch 4 4 .skip (.bad r619)) (.bad r851))) (.bad r1617))) (.bad r617)) (.bad r850)))
theorem valid1674 : node1674.valid ![1,5,3,1,0,0,0] ![1,5,3,1,4,3,3]=true := by decide +kernel
def node1675 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r175)) (.bad r3374))) (.bad r616))) (.bad r737))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r1616)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r618)) (.bad r840)))) (.branch 5 1 (.branch 4 4 .skip (.bad r619)) (.bad r851))) (.bad r1617))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r1616)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2720))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r840)) (.bad r3376))) (.bad r851))) (.bad r1617)) (.bad r2719)))) (.bad r617)) (.bad r850)))
theorem valid1675 : node1675.valid ![2,5,3,1,0,0,0] ![5,5,3,1,4,3,3]=true := by decide +kernel
def node1676 : Tree := .branch 0 2 node1674 node1675
theorem valid1676 : node1676.valid ![1,5,3,1,0,0,0] ![5,5,3,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1674,valid1675⟩
def node1677 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r616)) (.bad r737)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r619))) (.branch 6 1 (.branch 4 4 .skip (.bad r840)) (.bad r851))) (.bad r948)) (.bad r1754))) (.bad r850)))
theorem valid1677 : node1677.valid ![1,6,3,1,0,0,0] ![1,6,3,1,4,3,2]=true := by decide +kernel
def node1678 : Tree := (.branch 4 4 (.branch 1 8 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r616)) (.bad r737)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r851))) (.branch 5 1 (.branch 6 1 .skip (.bad r1081)) (.bad r1082))) (.bad r948)) (.bad r1080))) (.bad r850))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1198)) (.bad r1199)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1080)) (.bad r1082)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r1427))) (.bad r1950))) (.bad r1330))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1081)) (.bad r1331))) (.bad r1900))) (.bad r1200))) (.bad r1899))) (.bad r1830))
theorem valid1678 : node1678.valid ![1,7,3,1,0,0,0] ![1,10,3,1,4,3,2]=true := by decide +kernel
def node1679 : Tree := .branch 1 7 node1677 node1678
theorem valid1679 : node1679.valid ![1,6,3,1,0,0,0] ![1,10,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1677,valid1678⟩
def node1680 : Tree := (.branch 0 3 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r616)) (.bad r737)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r1899))) (.bad r2381))) (.bad r1829)))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2381)) (.bad r3489))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r737)) (.bad r2833)) (.bad r3490)))) (.bad r2773))) .skip))
theorem valid1680 : node1680.valid ![2,6,3,1,0,0,0] ![5,9,3,1,0,3,2]=true := by decide +kernel
def node1681 : Tree := (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1755))) (.branch 4 3 (.branch 6 1 .skip (.bad r851)) (.bad r2337))) (.bad r948)) (.bad r1754))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1330))) (.branch 5 2 (.branch 1 9 .skip (.bad r1950)) (.bad r1080))) (.bad r1082))) (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r1900))) (.branch 1 8 (.branch 5 1 .skip (.bad r851)) (.bad r2429))) (.bad r947)) (.bad r1081))) (.bad r1830)) (.bad r2382)))
theorem valid1681 : node1681.valid ![2,6,3,1,1,0,0] ![2,9,3,1,4,2,2]=true := by decide +kernel
def node1682 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r738)) (.bad r947)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r851))) (.branch 5 1 (.branch 6 1 .skip (.bad r1755)) (.bad r2337))) (.bad r948)) (.bad r1754))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1080)) (.bad r1082)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1081)) (.bad r2834))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2429))) (.branch 4 2 (.branch 6 1 .skip (.bad r1900)) (.bad r2886))) (.bad r2428))) (.bad r2382))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1754)) (.bad r2337)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1755)) (.bad r3492))) (.branch 5 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r1081))) (.branch 6 1 (.branch 4 3 .skip (.bad r1082)) (.bad r2834))) (.bad r3577))) (.branch 1 7 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1754)) (.bad r2337)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1755)) (.bad r3492))) .skip)) (.bad r3491)) .skip))
theorem valid1682 : node1682.valid ![3,6,3,1,1,0,0] ![5,8,3,1,3,2,2]=true := by decide +kernel
def node1683 : Tree := (.bad r2774)
theorem valid1683 : node1683.valid ![3,6,3,1,4,0,0] ![5,8,3,1,4,2,2]=true := by decide +kernel
def node1684 : Tree := .branch 4 4 node1682 node1683
theorem valid1684 : node1684.valid ![3,6,3,1,1,0,0] ![5,8,3,1,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1682,valid1683⟩
def node1685 : Tree := .skip
theorem valid1685 : node1685.valid ![3,9,3,1,1,0,0] ![5,9,3,1,4,2,2]=true := by decide +kernel
def node1686 : Tree := .branch 1 9 node1684 node1685
theorem valid1686 : node1686.valid ![3,6,3,1,1,0,0] ![5,9,3,1,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1684,valid1685⟩
def node1687 : Tree := .branch 0 3 node1681 node1686
theorem valid1687 : node1687.valid ![2,6,3,1,1,0,0] ![5,9,3,1,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1681,valid1686⟩
def node1688 : Tree := (.bad r850)
theorem valid1688 : node1688.valid ![2,6,3,1,1,3,0] ![5,9,3,1,4,3,2]=true := by decide +kernel
def node1689 : Tree := .branch 5 3 node1687 node1688
theorem valid1689 : node1689.valid ![2,6,3,1,1,0,0] ![5,9,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1687,valid1688⟩
def node1690 : Tree := .branch 4 1 node1680 node1689
theorem valid1690 : node1690.valid ![2,6,3,1,0,0,0] ![5,9,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1680,valid1689⟩
def node1691 : Tree := .skip
theorem valid1691 : node1691.valid ![2,10,3,1,0,0,0] ![5,10,3,1,4,3,2]=true := by decide +kernel
def node1692 : Tree := .branch 1 10 node1690 node1691
theorem valid1692 : node1692.valid ![2,6,3,1,0,0,0] ![5,10,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1690,valid1691⟩
def node1693 : Tree := .branch 0 2 node1679 node1692
theorem valid1693 : node1693.valid ![1,6,3,1,0,0,0] ![5,10,3,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1679,valid1692⟩
def node1694 : Tree := (.bad r958)
theorem valid1694 : node1694.valid ![1,6,3,1,0,0,3] ![5,10,3,1,4,3,3]=true := by decide +kernel
def node1695 : Tree := .branch 6 3 node1693 node1694
theorem valid1695 : node1695.valid ![1,6,3,1,0,0,0] ![5,10,3,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1693,valid1694⟩
def node1696 : Tree := .branch 1 6 node1676 node1695
theorem valid1696 : node1696.valid ![1,5,3,1,0,0,0] ![5,10,3,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1676,valid1695⟩
def node1697 : Tree := (.bad r1615)
theorem valid1697 : node1697.valid ![1,5,3,1,0,4,0] ![5,10,3,1,4,4,3]=true := by decide +kernel
def node1698 : Tree := .branch 5 4 node1696 node1697
theorem valid1698 : node1698.valid ![1,5,3,1,0,0,0] ![5,10,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1696,valid1697⟩
def node1699 : Tree := .branch 0 1 node1673 node1698
theorem valid1699 : node1699.valid ![0,5,3,1,0,0,0] ![5,10,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1673,valid1698⟩
def node1700 : Tree := .branch 1 5 node1664 node1699
theorem valid1700 : node1700.valid ![0,4,3,1,0,0,0] ![5,10,3,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1664,valid1699⟩
def node1701 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r741))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r621))) (.bad r498))) (.bad r620)))
theorem valid1701 : node1701.valid ![0,4,3,2,0,0,0] ![0,4,3,2,4,3,2]=true := by decide +kernel
def node1702 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r183))) (.branch 4 3 (.branch 6 1 .skip (.bad r621)) (.bad r741))) (.bad r498)) (.bad r1564))) (.bad r620)))
theorem valid1702 : node1702.valid ![1,4,3,2,0,0,0] ![1,4,3,2,4,3,2]=true := by decide +kernel
def node1703 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r180)) (.bad r3252))) (.bad r1618)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1565))) (.branch 4 3 (.branch 6 1 .skip (.bad r621)) (.bad r741))) (.bad r498)) (.bad r1564))) (.branch 4 4 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r621))) (.branch 5 1 (.branch 6 1 .skip (.bad r1565)) (.bad r741))) (.bad r498)) (.bad r1564))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1564)) (.bad r741)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1565)) (.bad r3255))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r741))) (.bad r3953))) (.bad r3952))) (.bad r3254))) (.bad r2678))) (.bad r620)))
theorem valid1703 : node1703.valid ![2,4,3,2,0,0,0] ![5,4,3,2,4,3,2]=true := by decide +kernel
def node1704 : Tree := .branch 0 2 node1702 node1703
theorem valid1704 : node1704.valid ![1,4,3,2,0,0,0] ![5,4,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1702,valid1703⟩
def node1705 : Tree := .branch 0 1 node1701 node1704
theorem valid1705 : node1705.valid ![0,4,3,2,0,0,0] ![5,4,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1701,valid1704⟩
def node1706 : Tree := (.branch 3 4 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r500))) (.bad r622))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r501))) (.bad r743))) (.bad r623)) (.bad r742))) (.branch 4 3 (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r744))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r382))) (.branch 5 1 (.branch 6 1 .skip (.bad r503)) (.bad r730))) (.bad r189)) (.bad r502))) (.branch 5 2 (.branch 6 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r732))) (.branch 4 1 (.branch 6 1 .skip (.bad r504)) (.bad r625))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 3 7 .skip (.branch 5 1 (.branch 3 8 .skip (.row 3)) (.bad r611))) (.branch 3 7 (.branch 5 1 .skip (.bad r385)) (.bad r505))) (.bad r610)) (.bad r626))) (.bad r383)) (.bad r731))) (.bad r381)) (.bad r624)))
theorem valid1706 : node1706.valid ![0,4,3,3,0,0,0] ![0,4,3,8,3,3,2]=true := by decide +kernel
def node1707 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r501))) (.bad r743))) (.bad r623)) (.bad r742))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r502)) (.bad r730)))) (.branch 5 1 (.branch 4 2 .skip (.bad r503)) (.bad r744))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r610)) (.bad r505)))) (.branch 3 6 (.branch 4 1 .skip (.bad r732)) (.bad r626))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r611)) (.bad r504)) (.bad r625))) (.bad r731))) (.bad r624)) (.bad r1568)))
theorem valid1707 : node1707.valid ![1,4,3,3,0,0,0] ![1,4,3,7,3,2,2]=true := by decide +kernel
def node1708 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r380))) (.branch 6 1 (.branch 4 3 .skip (.bad r501)) (.bad r1567))) (.bad r623)) (.bad r742))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3257))) (.bad r743))) (.branch 4 2 (.branch 6 1 .skip (.bad r1567)) (.bad r2679))) (.bad r623)) (.bad r742))))
theorem valid1708 : node1708.valid ![2,4,3,3,0,0,0] ![5,4,3,3,3,2,2]=true := by decide +kernel
def node1709 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r502)) (.bad r730)))) (.branch 5 1 (.branch 4 2 .skip (.bad r503)) (.bad r744))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r626))) (.branch 3 6 (.branch 6 1 .skip (.bad r504)) (.bad r2240))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r625)) (.bad r2241))) (.bad r731)) (.bad r2239))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2681))) (.branch 6 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r730)) (.bad r3258))) (.bad r744))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 0 4 .skip (.bad r3133))) (.branch 0 4 (.branch 3 6 .skip (.bad r626)) (.bad r3260))) (.branch 0 4 (.branch 3 6 (.branch 6 1 .skip (.bad r504)) (.bad r2240)) (.bad r3261))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r625)) (.bad r2241))) (.bad r2239))) (.bad r2680))) (.bad r624)) (.bad r1568))
theorem valid1709 : node1709.valid ![2,4,3,4,0,0,0] ![5,4,3,7,3,2,2]=true := by decide +kernel

end
end Profile60

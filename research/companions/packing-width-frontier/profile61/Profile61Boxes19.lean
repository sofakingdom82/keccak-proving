import Profile61Boxes16
import Profile61Boxes17
import Profile61Boxes18
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows27
import Profile61Rows28
import Profile61Rows31
import Profile61Rows32
import Profile61Rows36
import Profile61Rows38
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1710 : Tree := (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r1281))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r2930))) (.branch 4 5 (.branch 7 1 .skip (.bad r1282)) (.bad r1704))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1283)) (.bad r1502)) (.bad r2929))) (.bad r1501)) (.bad r1703)))
theorem valid1710 : node1710.valid ![2,6,1,0,3,0,0,0] ![2,6,1,0,6,2,2,1]=true := by decide +kernel
def node1711 : Tree := (.branch 4 6 (.branch 7 1 (.branch 1 8 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1280)) (.bad r1500)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1876))) (.branch 5 1 (.branch 6 1 .skip (.bad r1704)) (.bad r3204))) (.bad r1501)) (.bad r1703))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r2105)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1704)) (.bad r4225))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r3419))) (.branch 4 4 (.branch 6 1 .skip (.bad r2323)) (.bad r4308))) (.bad r3418))) (.bad r3323))) (.branch 6 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3324))) (.branch 1 8 (.branch 5 1 .skip (.bad r1502)) (.bad r4226))) (.bad r1281)) (.bad r1877)) (.bad r1921))) (.bad r4155))
theorem valid1711 : node1711.valid ![2,7,1,0,3,0,0,0] ![2,9,1,0,6,2,2,1]=true := by decide +kernel
def node1712 : Tree := .branch 1 7 node1710 node1711
theorem valid1712 : node1712.valid ![2,6,1,0,3,0,0,0] ![2,9,1,0,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1710,valid1711⟩
def node1713 : Tree := (.branch 1 9 (.branch 4 4 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3323))) (.branch 6 2 (.branch 1 8 .skip (.bad r4225)) (.bad r1280))) (.bad r1500))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r1500)) (.bad r7081))) (.bad r6030))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1921)) (.bad r6029))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r218)) (.bad r4949)) (.bad r6031))) (.bad r44)) (.bad r1281))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4155)) (.bad r6032))) (.branch 4 5 (.branch 0 5 (.branch 1 8 .skip (.bad r4226)) (.bad r7082)) (.bad r2930))) (.branch 4 5 (.branch 7 1 (.branch 1 8 .skip (.bad r5049)) (.bad r1282)) (.bad r1704))) (.branch 4 5 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1502)) (.bad r2929)) (.bad r4849))) (.bad r1501)) (.bad r1703))) .skip)
theorem valid1713 : node1713.valid ![3,6,1,0,3,0,0,0] ![5,9,1,0,6,2,2,1]=true := by decide +kernel
def node1714 : Tree := .branch 0 3 node1712 node1713
theorem valid1714 : node1714.valid ![2,6,1,0,3,0,0,0] ![5,9,1,0,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1712,valid1713⟩
def node1715 : Tree := (.bad r2928)
theorem valid1715 : node1715.valid ![2,6,1,0,3,3,0,0] ![5,9,1,0,6,3,2,1]=true := by decide +kernel
def node1716 : Tree := .branch 5 3 node1714 node1715
theorem valid1716 : node1716.valid ![2,6,1,0,3,0,0,0] ![5,9,1,0,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1714,valid1715⟩
def node1717 : Tree := (.bad r3082)
theorem valid1717 : node1717.valid ![2,6,1,0,3,0,0,2] ![5,9,1,0,6,3,2,2]=true := by decide +kernel
def node1718 : Tree := .branch 7 2 node1716 node1717
theorem valid1718 : node1718.valid ![2,6,1,0,3,0,0,0] ![5,9,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1716,valid1717⟩
def node1719 : Tree := .branch 4 3 node1709 node1718
theorem valid1719 : node1719.valid ![2,6,1,0,2,0,0,0] ![5,9,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1709,valid1718⟩
def node1720 : Tree := .skip
theorem valid1720 : node1720.valid ![2,10,1,0,2,0,0,0] ![5,10,1,0,6,3,2,2]=true := by decide +kernel
def node1721 : Tree := .branch 1 10 node1719 node1720
theorem valid1721 : node1721.valid ![2,6,1,0,2,0,0,0] ![5,10,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1719,valid1720⟩
def node1722 : Tree := .branch 0 2 node1706 node1721
theorem valid1722 : node1722.valid ![1,6,1,0,2,0,0,0] ![5,10,1,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1706,valid1721⟩
def node1723 : Tree := (.bad r3080)
theorem valid1723 : node1723.valid ![1,6,1,0,2,0,3,0] ![5,10,1,0,6,3,3,2]=true := by decide +kernel
def node1724 : Tree := .branch 6 3 node1722 node1723
theorem valid1724 : node1724.valid ![1,6,1,0,2,0,0,0] ![5,10,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1722,valid1723⟩
def node1725 : Tree := .branch 1 6 node1701 node1724
theorem valid1725 : node1725.valid ![1,5,1,0,2,0,0,0] ![5,10,1,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1701,valid1724⟩
def node1726 : Tree := (.bad r2841)
theorem valid1726 : node1726.valid ![1,5,1,0,7,0,0,0] ![5,10,1,0,7,3,3,2]=true := by decide +kernel
def node1727 : Tree := .branch 4 7 node1725 node1726
theorem valid1727 : node1727.valid ![1,5,1,0,2,0,0,0] ![5,10,1,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1725,valid1726⟩
def node1728 : Tree := .branch 0 1 node1690 node1727
theorem valid1728 : node1728.valid ![0,5,1,0,2,0,0,0] ![5,10,1,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1690,valid1727⟩
def node1729 : Tree := (.bad r1499)
theorem valid1729 : node1729.valid ![0,5,1,0,2,4,0,0] ![5,10,1,0,7,4,3,2]=true := by decide +kernel
def node1730 : Tree := .branch 5 4 node1728 node1729
theorem valid1730 : node1730.valid ![0,5,1,0,2,0,0,0] ![5,10,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1728,valid1729⟩
def node1731 : Tree := (.bad r214)
theorem valid1731 : node1731.valid ![0,5,1,0,2,0,0,3] ![5,10,1,0,7,4,3,3]=true := by decide +kernel
def node1732 : Tree := .branch 7 3 node1730 node1731
theorem valid1732 : node1732.valid ![0,5,1,0,2,0,0,0] ![5,10,1,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1730,valid1731⟩
def node1733 : Tree := .branch 4 2 node1675 node1732
theorem valid1733 : node1733.valid ![0,5,1,0,1,0,0,0] ![5,10,1,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1675,valid1732⟩
def node1734 : Tree := (.bad r1495)
theorem valid1734 : node1734.valid ![0,5,1,0,1,0,4,0] ![5,10,1,0,7,4,4,3]=true := by decide +kernel
def node1735 : Tree := .branch 6 4 node1733 node1734
theorem valid1735 : node1735.valid ![0,5,1,0,1,0,0,0] ![5,10,1,0,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1733,valid1734⟩
def node1736 : Tree := .branch 1 5 node1652 node1735
theorem valid1736 : node1736.valid ![0,4,1,0,1,0,0,0] ![5,10,1,0,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1652,valid1735⟩
def node1737 : Tree := (.bad r1278)
theorem valid1737 : node1737.valid ![0,4,1,0,1,5,0,0] ![5,10,1,0,7,5,4,3]=true := by decide +kernel
def node1738 : Tree := .branch 5 5 node1736 node1737
theorem valid1738 : node1738.valid ![0,4,1,0,1,0,0,0] ![5,10,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1736,valid1737⟩
def node1739 : Tree := .branch 4 1 node1625 node1738
theorem valid1739 : node1739.valid ![0,4,1,0,0,0,0,0] ![5,10,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1625,valid1738⟩
def node1740 : Tree := .branch 1 4 node1584 node1739
theorem valid1740 : node1740.valid ![0,3,1,0,0,0,0,0] ![5,10,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1584,valid1739⟩
def node1741 : Tree := .branch 1 3 node1549 node1740
theorem valid1741 : node1741.valid ![0,2,1,0,0,0,0,0] ![5,10,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1549,valid1740⟩
def node1742 : Tree := .branch 1 2 node1522 node1741
theorem valid1742 : node1742.valid ![0,1,1,0,0,0,0,0] ![5,10,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1522,valid1741⟩
def node1743 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid1743 : node1743.valid ![0,1,1,1,0,0,0,0] ![0,1,1,1,0,5,4,3]=true := by decide +kernel
def node1744 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 0 5 .skip (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4)))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225)))
theorem valid1744 : node1744.valid ![1,1,1,1,0,0,0,0] ![5,1,1,1,0,5,4,3]=true := by decide +kernel
def node1745 : Tree := .branch 0 1 node1743 node1744
theorem valid1745 : node1745.valid ![0,1,1,1,0,0,0,0] ![5,1,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1743,valid1744⟩
def node1746 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.bad r78))) (.bad r24)) (.bad r228)))
theorem valid1746 : node1746.valid ![0,1,1,1,1,0,0,0] ![0,1,1,1,1,4,3,3]=true := by decide +kernel
def node1747 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22)))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r229))) (.bad r78))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78)))) (.bad r24)) (.bad r228))))
theorem valid1747 : node1747.valid ![1,1,1,1,1,0,0,0] ![5,1,1,1,1,4,3,3]=true := by decide +kernel
def node1748 : Tree := .branch 0 1 node1746 node1747
theorem valid1748 : node1748.valid ![0,1,1,1,1,0,0,0] ![5,1,1,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1746,valid1747⟩
def node1749 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r91))) (.branch 5 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r236))) (.bad r94))) (.bad r92)) (.bad r90)) (.bad r234))) (.bad r86)))
theorem valid1749 : node1749.valid ![0,1,1,1,2,0,0,0] ![0,1,1,1,7,3,3,2]=true := by decide +kernel
def node1750 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r231)))))
theorem valid1750 : node1750.valid ![1,1,1,1,2,0,0,0] ![5,1,1,1,2,3,3,2]=true := by decide +kernel
def node1751 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r235))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r236))) (.bad r94))) (.bad r92)) (.bad r90)) (.bad r234)))
theorem valid1751 : node1751.valid ![1,1,1,1,3,0,0,0] ![1,1,1,1,7,3,2,2]=true := by decide +kernel
def node1752 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r47))) (.branch 5 2 (.branch 7 1 .skip (.bad r87)) (.bad r233))) (.bad r45)) (.bad r88)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r235))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r236))) (.bad r94))) (.branch 4 7 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r236)))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r235))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r4437))) (.bad r92)) (.bad r90)) (.bad r234)))
theorem valid1752 : node1752.valid ![2,1,1,1,3,0,0,0] ![5,1,1,1,7,3,2,2]=true := by decide +kernel
def node1753 : Tree := .branch 0 2 node1751 node1752
theorem valid1753 : node1753.valid ![1,1,1,1,3,0,0,0] ![5,1,1,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1751,valid1752⟩
def node1754 : Tree := (.bad r86)
theorem valid1754 : node1754.valid ![1,1,1,1,3,0,3,0] ![5,1,1,1,7,3,3,2]=true := by decide +kernel
def node1755 : Tree := .branch 6 3 node1753 node1754
theorem valid1755 : node1755.valid ![1,1,1,1,3,0,0,0] ![5,1,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1753,valid1754⟩
def node1756 : Tree := .branch 4 3 node1750 node1755
theorem valid1756 : node1756.valid ![1,1,1,1,2,0,0,0] ![5,1,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1750,valid1755⟩
def node1757 : Tree := .branch 0 1 node1749 node1756
theorem valid1757 : node1757.valid ![0,1,1,1,2,0,0,0] ![5,1,1,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1749,valid1756⟩
def node1758 : Tree := (.bad r232)
theorem valid1758 : node1758.valid ![0,1,1,1,2,4,0,0] ![5,1,1,1,7,4,3,2]=true := by decide +kernel
def node1759 : Tree := .branch 5 4 node1757 node1758
theorem valid1759 : node1759.valid ![0,1,1,1,2,0,0,0] ![5,1,1,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1757,valid1758⟩
def node1760 : Tree := (.bad r81)
theorem valid1760 : node1760.valid ![0,1,1,1,2,0,0,3] ![5,1,1,1,7,4,3,3]=true := by decide +kernel
def node1761 : Tree := .branch 7 3 node1759 node1760
theorem valid1761 : node1761.valid ![0,1,1,1,2,0,0,0] ![5,1,1,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1759,valid1760⟩
def node1762 : Tree := .branch 4 2 node1748 node1761
theorem valid1762 : node1762.valid ![0,1,1,1,1,0,0,0] ![5,1,1,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1748,valid1761⟩
def node1763 : Tree := (.bad r80)
theorem valid1763 : node1763.valid ![0,1,1,1,1,5,0,0] ![5,1,1,1,7,5,3,3]=true := by decide +kernel
def node1764 : Tree := .branch 5 5 node1762 node1763
theorem valid1764 : node1764.valid ![0,1,1,1,1,0,0,0] ![5,1,1,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1762,valid1763⟩
def node1765 : Tree := (.bad r75)
theorem valid1765 : node1765.valid ![0,1,1,1,1,0,4,0] ![5,1,1,1,7,5,4,3]=true := by decide +kernel
def node1766 : Tree := .branch 6 4 node1764 node1765
theorem valid1766 : node1766.valid ![0,1,1,1,1,0,0,0] ![5,1,1,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1764,valid1765⟩
def node1767 : Tree := .branch 4 1 node1745 node1766
theorem valid1767 : node1767.valid ![0,1,1,1,0,0,0,0] ![5,1,1,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1745,valid1766⟩
def node1768 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r239)))) (.bad r100)))))
theorem valid1768 : node1768.valid ![0,1,1,2,0,0,0,0] ![5,1,1,2,0,4,3,3]=true := by decide +kernel
def node1769 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r116)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r247))) (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid1769 : node1769.valid ![0,1,1,2,1,0,0,0] ![0,1,1,2,6,4,3,2]=true := by decide +kernel
def node1770 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r107)) (.bad r242))) (.bad r78)) (.bad r108)))) (.bad r106))))
theorem valid1770 : node1770.valid ![1,1,1,2,1,0,0,0] ![5,1,1,2,1,4,3,2]=true := by decide +kernel
def node1771 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r116)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r247))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115)))
theorem valid1771 : node1771.valid ![1,1,1,2,2,0,0,0] ![1,1,1,2,6,3,2,2]=true := by decide +kernel
def node1772 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243))))
theorem valid1772 : node1772.valid ![2,1,1,2,2,0,0,0] ![5,1,1,2,2,3,2,2]=true := by decide +kernel
def node1773 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r246))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120)) (.bad r4438))) (.bad r118)) (.bad r246)))) (.bad r117)) (.bad r115))
theorem valid1773 : node1773.valid ![2,1,1,2,3,0,0,0] ![5,1,1,2,6,3,2,2]=true := by decide +kernel
def node1774 : Tree := .branch 4 3 node1772 node1773
theorem valid1774 : node1774.valid ![2,1,1,2,2,0,0,0] ![5,1,1,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1772,valid1773⟩
def node1775 : Tree := .branch 0 2 node1771 node1774
theorem valid1775 : node1775.valid ![1,1,1,2,2,0,0,0] ![5,1,1,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1771,valid1774⟩
def node1776 : Tree := (.bad r114)
theorem valid1776 : node1776.valid ![1,1,1,2,2,4,0,0] ![5,1,1,2,6,4,2,2]=true := by decide +kernel
def node1777 : Tree := .branch 5 4 node1775 node1776
theorem valid1777 : node1777.valid ![1,1,1,2,2,0,0,0] ![5,1,1,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1775,valid1776⟩
def node1778 : Tree := (.bad r111)
theorem valid1778 : node1778.valid ![1,1,1,2,2,0,3,0] ![5,1,1,2,6,4,3,2]=true := by decide +kernel
def node1779 : Tree := .branch 6 3 node1777 node1778
theorem valid1779 : node1779.valid ![1,1,1,2,2,0,0,0] ![5,1,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1777,valid1778⟩
def node1780 : Tree := .branch 4 2 node1770 node1779
theorem valid1780 : node1780.valid ![1,1,1,2,1,0,0,0] ![5,1,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1770,valid1779⟩
def node1781 : Tree := .branch 0 1 node1769 node1780
theorem valid1781 : node1781.valid ![0,1,1,2,1,0,0,0] ![5,1,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1769,valid1780⟩
def node1782 : Tree := (.bad r105)
theorem valid1782 : node1782.valid ![0,1,1,2,1,0,0,3] ![5,1,1,2,6,4,3,3]=true := by decide +kernel
def node1783 : Tree := .branch 7 3 node1781 node1782
theorem valid1783 : node1783.valid ![0,1,1,2,1,0,0,0] ![5,1,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1781,valid1782⟩
def node1784 : Tree := .branch 4 1 node1768 node1783
theorem valid1784 : node1784.valid ![0,1,1,2,0,0,0,0] ![5,1,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1768,valid1783⟩
def node1785 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r133)) (.bad r252))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r143))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r256))) (.branch 5 1 (.branch 7 1 .skip (.bad r138)) (.bad r255))) (.bad r139))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid1785 : node1785.valid ![0,1,1,3,0,0,0,0] ![0,1,1,3,5,4,3,2]=true := by decide +kernel
def node1786 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249)))) (.bad r126))))
theorem valid1786 : node1786.valid ![1,1,1,3,0,0,0,0] ![5,1,1,3,0,4,3,2]=true := by decide +kernel
def node1787 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r133)) (.bad r252))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.bad r137))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r141))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r256))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r255))) (.bad r139))) (.bad r254)) (.bad r253)))
theorem valid1787 : node1787.valid ![1,1,1,3,1,0,0,0] ![1,1,1,3,5,3,2,2]=true := by decide +kernel
def node1788 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))))
theorem valid1788 : node1788.valid ![2,1,1,3,1,0,0,0] ![5,1,1,3,1,3,2,2]=true := by decide +kernel
def node1789 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r137))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r141)) (.bad r143)))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r256))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r255))) (.bad r139))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r256))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r4440))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r255))) (.bad r139)) (.bad r4439)))) (.bad r254)) (.bad r253))
theorem valid1789 : node1789.valid ![2,1,1,3,2,0,0,0] ![5,1,1,3,5,3,2,2]=true := by decide +kernel
def node1790 : Tree := .branch 4 2 node1788 node1789
theorem valid1790 : node1790.valid ![2,1,1,3,1,0,0,0] ![5,1,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1788,valid1789⟩
def node1791 : Tree := .branch 0 2 node1787 node1790
theorem valid1791 : node1791.valid ![1,1,1,3,1,0,0,0] ![5,1,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1787,valid1790⟩
def node1792 : Tree := (.bad r134)
theorem valid1792 : node1792.valid ![1,1,1,3,1,4,0,0] ![5,1,1,3,5,4,2,2]=true := by decide +kernel
def node1793 : Tree := .branch 5 4 node1791 node1792
theorem valid1793 : node1793.valid ![1,1,1,3,1,0,0,0] ![5,1,1,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1791,valid1792⟩
def node1794 : Tree := (.bad r251)
theorem valid1794 : node1794.valid ![1,1,1,3,1,0,3,0] ![5,1,1,3,5,4,3,2]=true := by decide +kernel
def node1795 : Tree := .branch 6 3 node1793 node1794
theorem valid1795 : node1795.valid ![1,1,1,3,1,0,0,0] ![5,1,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1793,valid1794⟩
def node1796 : Tree := .branch 4 1 node1786 node1795
theorem valid1796 : node1796.valid ![1,1,1,3,0,0,0,0] ![5,1,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1786,valid1795⟩
def node1797 : Tree := .branch 0 1 node1785 node1796
theorem valid1797 : node1797.valid ![0,1,1,3,0,0,0,0] ![5,1,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1785,valid1796⟩
def node1798 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r126)) (.bad r146))) (.bad r148))) (.bad r259))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263))) (.branch 7 1 (.branch 4 4 (.branch 5 2 .skip (.bad r137)) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r262))) (.bad r149)))
theorem valid1798 : node1798.valid ![0,1,1,4,0,0,0,0] ![0,1,1,4,4,3,3,2]=true := by decide +kernel
def node1799 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r125)) (.bad r146))) (.bad r148))) (.bad r259))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r264))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r263))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r262))) (.bad r149)))
theorem valid1799 : node1799.valid ![1,1,1,4,0,0,0,0] ![1,1,1,4,4,3,3,2]=true := by decide +kernel

end
end Profile61

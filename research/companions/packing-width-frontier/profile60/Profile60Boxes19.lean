import Profile60Boxes16
import Profile60Boxes17
import Profile60Boxes18
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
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
def node1710 : Tree := .branch 3 4 node1708 node1709
theorem valid1710 : node1710.valid ![2,4,3,3,0,0,0] ![5,4,3,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1708,valid1709⟩
def node1711 : Tree := .branch 0 2 node1707 node1710
theorem valid1711 : node1711.valid ![1,4,3,3,0,0,0] ![5,4,3,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1707,valid1710⟩
def node1712 : Tree := (.bad r1619)
theorem valid1712 : node1712.valid ![1,4,3,8,0,0,0] ![5,4,3,8,3,2,2]=true := by decide +kernel
def node1713 : Tree := .branch 3 8 node1711 node1712
theorem valid1713 : node1713.valid ![1,4,3,3,0,0,0] ![5,4,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1711,valid1712⟩
def node1714 : Tree := (.bad r1566)
theorem valid1714 : node1714.valid ![1,4,3,3,0,3,0] ![5,4,3,8,3,3,2]=true := by decide +kernel
def node1715 : Tree := .branch 5 3 node1713 node1714
theorem valid1715 : node1715.valid ![1,4,3,3,0,0,0] ![5,4,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1713,valid1714⟩
def node1716 : Tree := .branch 0 1 node1706 node1715
theorem valid1716 : node1716.valid ![0,4,3,3,0,0,0] ![5,4,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1706,valid1715⟩
def node1717 : Tree := (.bad r729)
theorem valid1717 : node1717.valid ![0,4,3,3,4,0,0] ![5,4,3,8,4,3,2]=true := by decide +kernel
def node1718 : Tree := .branch 4 4 node1716 node1717
theorem valid1718 : node1718.valid ![0,4,3,3,0,0,0] ![5,4,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1716,valid1717⟩
def node1719 : Tree := .branch 3 3 node1705 node1718
theorem valid1719 : node1719.valid ![0,4,3,2,0,0,0] ![5,4,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1705,valid1718⟩
def node1720 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r852))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r497))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r842))) (.branch 4 3 (.branch 6 1 .skip (.bad r621)) (.bad r741))) (.bad r841))) (.bad r620)) (.bad r853)))
theorem valid1720 : node1720.valid ![0,5,3,2,0,0,0] ![0,5,3,2,4,3,2]=true := by decide +kernel
def node1721 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r949))) (.bad r852))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r741)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r497)) (.bad r621))) (.bad r842))) (.bad r620)) (.bad r853)))
theorem valid1721 : node1721.valid ![0,6,3,2,0,0,0] ![0,6,3,2,3,3,2]=true := by decide +kernel
def node1722 : Tree := (.branch 5 3 (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r842))) (.branch 6 1 (.branch 4 3 .skip (.bad r741)) (.bad r1084))) (.bad r853)) (.bad r1085))) (.branch 4 3 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1084))) (.branch 5 1 (.branch 6 1 .skip (.bad r1086)) (.bad r1202))) (.bad r853)) (.bad r1085))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1085)) (.bad r1202)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1086)) (.bad r1333))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1429))) (.branch 4 1 (.branch 6 1 .skip (.bad r1333)) (.bad r1430))) (.bad r1428))) (.bad r1332))) (.bad r1203))) (.bad r1083))
theorem valid1722 : node1722.valid ![0,7,3,2,0,0,0] ![0,10,3,2,3,3,2]=true := by decide +kernel
def node1723 : Tree := .branch 1 7 node1721 node1722
theorem valid1723 : node1723.valid ![0,6,3,2,0,0,0] ![0,10,3,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1721,valid1722⟩
def node1724 : Tree := (.bad r959)
theorem valid1724 : node1724.valid ![0,6,3,2,4,0,0] ![0,10,3,2,4,3,2]=true := by decide +kernel
def node1725 : Tree := .branch 4 4 node1723 node1724
theorem valid1725 : node1725.valid ![0,6,3,2,0,0,0] ![0,10,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1723,valid1724⟩
def node1726 : Tree := .branch 1 6 node1720 node1725
theorem valid1726 : node1726.valid ![0,5,3,2,0,0,0] ![0,10,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1720,valid1725⟩
def node1727 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r852))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r741)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r497)) (.bad r621))) (.bad r842))) (.bad r620)) (.bad r853))) (.branch 0 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1618))) (.bad r852))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r741)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r497)) (.bad r621))) (.bad r842))) (.bad r620)) (.bad r853))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1618)) (.bad r852)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r841)) (.bad r3378))) (.bad r741))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r842)) (.bad r3379))) (.bad r2722))) (.bad r853))) (.bad r2721))))
theorem valid1727 : node1727.valid ![1,5,3,2,0,0,0] ![5,5,3,2,3,3,2]=true := by decide +kernel
def node1728 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r841)) (.bad r741)))) (.branch 5 1 (.branch 4 3 .skip (.bad r842)) (.bad r1757))) (.bad r853))) (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1086))) (.branch 4 2 (.branch 6 1 .skip (.bad r1084)) (.bad r1831))) (.bad r853)) (.bad r1085))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1428))) (.branch 5 2 (.branch 1 10 .skip (.bad r1430)) (.bad r1085))) (.bad r1202))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1333))) (.branch 1 9 (.branch 5 1 .skip (.bad r1084)) (.bad r1952))) (.bad r852)) (.bad r1086))) (.bad r1203)) (.bad r1901))))
theorem valid1728 : node1728.valid ![1,6,3,2,0,0,0] ![1,10,3,2,3,2,2]=true := by decide +kernel
def node1729 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r842))) (.branch 6 1 (.branch 4 3 .skip (.bad r741)) (.bad r1757))) (.bad r853)) (.bad r2338))) (.branch 4 3 (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r949)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1084))) (.branch 5 1 (.branch 6 1 .skip (.bad r1086)) (.bad r1831))) (.bad r853)) (.bad r1085))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1085)) (.bad r1202)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1086)) (.bad r2430))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1952))) (.branch 4 1 (.branch 6 1 .skip (.bad r1333)) (.bad r2475))) (.bad r1951))) (.bad r1901))) (.bad r2383)))
theorem valid1729 : node1729.valid ![2,6,3,2,0,0,0] ![2,9,3,2,3,2,2]=true := by decide +kernel
def node1730 : Tree := (.branch 1 9 (.branch 4 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1901))) (.branch 6 2 (.branch 1 8 .skip (.bad r2430)) (.bad r949))) (.bad r852))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.bad r852)) (.bad r3579))) (.bad r3493))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2383)) (.bad r3494))) (.branch 4 2 (.branch 1 8 .skip (.bad r2888)) (.bad r2339))) (.branch 4 2 (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1757)) (.bad r2775))) (.bad r853)) (.bad r2338))) .skip)
theorem valid1730 : node1730.valid ![3,6,3,2,0,0,0] ![5,9,3,2,3,2,2]=true := by decide +kernel
def node1731 : Tree := .branch 0 3 node1729 node1730
theorem valid1731 : node1731.valid ![2,6,3,2,0,0,0] ![5,9,3,2,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1729,valid1730⟩
def node1732 : Tree := .skip
theorem valid1732 : node1732.valid ![2,10,3,2,0,0,0] ![5,10,3,2,3,2,2]=true := by decide +kernel
def node1733 : Tree := .branch 1 10 node1731 node1732
theorem valid1733 : node1733.valid ![2,6,3,2,0,0,0] ![5,10,3,2,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1731,valid1732⟩
def node1734 : Tree := .branch 0 2 node1728 node1733
theorem valid1734 : node1734.valid ![1,6,3,2,0,0,0] ![5,10,3,2,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1728,valid1733⟩
def node1735 : Tree := (.bad r1756)
theorem valid1735 : node1735.valid ![1,6,3,2,0,3,0] ![5,10,3,2,3,3,2]=true := by decide +kernel
def node1736 : Tree := .branch 5 3 node1734 node1735
theorem valid1736 : node1736.valid ![1,6,3,2,0,0,0] ![5,10,3,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1734,valid1735⟩
def node1737 : Tree := .branch 1 6 node1727 node1736
theorem valid1737 : node1737.valid ![1,5,3,2,0,0,0] ![5,10,3,2,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1727,valid1736⟩
def node1738 : Tree := (.bad r1671)
theorem valid1738 : node1738.valid ![1,5,3,2,4,0,0] ![5,10,3,2,4,3,2]=true := by decide +kernel
def node1739 : Tree := .branch 4 4 node1737 node1738
theorem valid1739 : node1739.valid ![1,5,3,2,0,0,0] ![5,10,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1737,valid1738⟩
def node1740 : Tree := .branch 0 1 node1726 node1739
theorem valid1740 : node1740.valid ![0,5,3,2,0,0,0] ![5,10,3,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1726,valid1739⟩
def node1741 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r380))) (.branch 6 1 (.branch 4 3 .skip (.bad r501)) (.bad r844))) (.bad r623)) (.bad r742))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r502)) (.bad r730)))) (.branch 5 1 (.branch 4 2 .skip (.bad r503)) (.bad r744))) (.branch 4 2 (.branch 5 2 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r504))) (.branch 5 1 (.branch 6 1 .skip (.bad r732)) (.bad r625))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 (.branch 3 8 .skip (.row 4)) (.bad r505))) (.bad r626)) (.bad r855))) (.bad r731)) (.bad r854))) (.bad r624)) (.bad r845)))
theorem valid1741 : node1741.valid ![0,5,3,3,0,0,0] ![0,5,3,8,3,2,2]=true := by decide +kernel
def node1742 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r844))) (.branch 5 1 (.branch 6 1 .skip (.bad r743)) (.bad r960))) (.bad r623)) (.bad r742))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r854)) (.bad r966)))) (.branch 3 5 (.branch 4 1 .skip (.bad r963)) (.bad r965))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r855)) (.bad r744)) (.bad r964))) (.bad r845)) (.bad r962)))
theorem valid1742 : node1742.valid ![0,6,3,3,0,0,0] ![0,6,3,6,2,2,2]=true := by decide +kernel
def node1743 : Tree := (.branch 6 2 (.branch 1 8 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r960)))) (.branch 5 1 (.branch 4 2 .skip (.bad r743)) (.bad r1088))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r965))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r1090))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r966)) (.bad r963)) (.bad r964))) (.bad r962)) (.bad r1089))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1089)) (.bad r1208)))) (.branch 4 2 (.branch 3 4 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 5 .skip (.bad r1432))) (.bad r1336))) (.bad r1334))) (.branch 3 4 (.branch 4 1 .skip (.bad r1205)) (.bad r1207))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.branch 1 9 (.branch 3 5 .skip (.bad r1090)) (.bad r1335))) (.bad r1088)) (.bad r1206))) (.bad r1209)) (.bad r1204))) (.bad r1087))
theorem valid1743 : node1743.valid ![0,7,3,3,0,0,0] ![0,10,3,6,2,2,2]=true := by decide +kernel
def node1744 : Tree := .branch 1 7 node1742 node1743
theorem valid1744 : node1744.valid ![0,6,3,3,0,0,0] ![0,10,3,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1742,valid1743⟩
def node1745 : Tree := (.bad r967)
theorem valid1745 : node1745.valid ![0,6,3,7,0,0,0] ![0,10,3,7,2,2,2]=true := by decide +kernel
def node1746 : Tree := .branch 3 7 node1744 node1745
theorem valid1746 : node1746.valid ![0,6,3,3,0,0,0] ![0,10,3,7,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1744,valid1745⟩
def node1747 : Tree := (.bad r955)
theorem valid1747 : node1747.valid ![0,6,3,8,0,0,0] ![0,10,3,8,2,2,2]=true := by decide +kernel
def node1748 : Tree := .branch 3 8 node1746 node1747
theorem valid1748 : node1748.valid ![0,6,3,3,0,0,0] ![0,10,3,8,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1746,valid1747⟩
def node1749 : Tree := (.bad r961)
theorem valid1749 : node1749.valid ![0,6,3,3,3,0,0] ![0,10,3,8,3,2,2]=true := by decide +kernel
def node1750 : Tree := .branch 4 3 node1748 node1749
theorem valid1750 : node1750.valid ![0,6,3,3,0,0,0] ![0,10,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1748,valid1749⟩
def node1751 : Tree := .branch 1 6 node1741 node1750
theorem valid1751 : node1751.valid ![0,5,3,3,0,0,0] ![0,10,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1741,valid1750⟩
def node1752 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r743))) (.branch 4 2 (.branch 6 1 .skip (.bad r844)) (.bad r1672))) (.bad r623)) (.bad r742))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r854)) (.bad r1675)))) (.branch 4 1 (.branch 3 6 .skip (.bad r626)) (.bad r1674))) (.branch 6 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r730)) (.bad r625))) (.bad r855)) (.bad r744))) (.bad r624)) (.bad r845)) (.bad r1673)))
theorem valid1752 : node1752.valid ![1,5,3,3,0,0,0] ![1,5,3,6,3,2,2]=true := by decide +kernel
def node1753 : Tree := (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r500)) (.bad r622)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r844))) (.branch 5 1 (.branch 6 1 .skip (.bad r743)) (.bad r1672))) (.bad r623)) (.bad r742))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r854)) (.bad r1675)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1674)) (.bad r2301))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r855)) (.bad r744)) (.bad r2300))) (.bad r845)) (.bad r1673))) (.branch 6 2 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r1672)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r622)) (.bad r844)) (.bad r3381))) (.bad r743))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r2301))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r2725))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r1675)) (.bad r3384))) (.bad r1674)) (.bad r2300))) (.bad r1673)) (.bad r2724))) (.bad r2723))) (.bad r2299))
theorem valid1753 : node1753.valid ![2,5,3,3,0,0,0] ![5,5,3,6,3,2,2]=true := by decide +kernel
def node1754 : Tree := .branch 0 2 node1752 node1753
theorem valid1754 : node1754.valid ![1,5,3,3,0,0,0] ![5,5,3,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1752,valid1753⟩
def node1755 : Tree := (.branch 1 7 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r960)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r622)) (.bad r844))) (.bad r743))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r965))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r1760))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r966)) (.bad r963)) (.bad r964))) (.bad r962)) (.bad r1759))) (.branch 5 2 (.branch 3 6 (.branch 1 8 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1089)) (.bad r1834)))) (.branch 4 1 (.branch 3 5 .skip (.bad r965)) (.bad r1833))) (.branch 6 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r960)) (.bad r964))) (.bad r1090)) (.bad r1088))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 3 5 .skip (.bad r1432))) (.branch 3 4 (.branch 1 10 .skip (.bad r1431)) (.bad r1207))) (.branch 3 4 (.branch 6 1 .skip (.bad r1088)) (.bad r1903))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 1 9 (.branch 3 5 .skip (.bad r1208)) (.bad r1336))) (.bad r1205)) (.bad r1206))) (.bad r1902))) (.bad r1835)) (.bad r1832)))
theorem valid1755 : node1755.valid ![1,6,3,3,0,0,0] ![1,10,3,6,2,2,1]=true := by decide +kernel
def node1756 : Tree := (.branch 1 7 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r960)))) (.branch 5 1 (.branch 4 2 .skip (.bad r743)) (.bad r2340))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r965))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r1760))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r963)) (.bad r964)) (.bad r2341))) (.bad r962)) (.bad r1759))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 1 8 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1089)) (.bad r1834)))) (.branch 4 2 (.branch 3 4 .skip (.branch 4 1 (.branch 1 9 .skip (.branch 3 5 .skip (.bad r1953))) (.bad r2431))) (.bad r1902))) (.branch 3 4 (.branch 4 1 .skip (.bad r1833)) (.bad r2385))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.branch 1 8 (.branch 3 5 .skip (.bad r1090)) (.bad r1903))) (.bad r1088)) (.bad r2384))) (.bad r1835)) (.bad r1832)))
theorem valid1756 : node1756.valid ![2,6,3,3,0,0,0] ![2,9,3,6,2,2,1]=true := by decide +kernel
def node1757 : Tree := (.branch 5 2 (.branch 1 9 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 0 4 (.branch 4 1 .skip (.branch 3 5 (.branch 3 4 (.branch 1 8 .skip (.branch 4 2 .skip (.bad r1902))) (.branch 4 2 (.branch 1 8 .skip (.bad r2431)) (.bad r1759))) (.bad r2341))) (.branch 1 8 (.branch 4 1 .skip (.branch 3 5 (.branch 0 5 (.branch 4 2 .skip (.branch 1 7 (.branch 3 4 .skip (.bad r1759)) (.bad r2836))) (.branch 1 7 (.branch 4 2 .skip (.bad r4061)) .skip)) (.bad r2341))) .skip)) (.branch 4 1 (.branch 3 5 (.branch 3 4 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2385)) (.bad r3496))) (.bad r965)) (.bad r2777))) (.branch 6 1 (.branch 3 5 (.branch 4 2 (.branch 3 4 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2384)) (.bad r3495))) (.branch 1 7 (.branch 4 1 .skip (.bad r964)) (.bad r2837))) (.bad r960)) (.bad r1760)) (.bad r2340))) (.bad r2778)) .skip) (.bad r2776))
theorem valid1757 : node1757.valid ![3,6,3,3,0,0,0] ![5,9,3,6,2,2,1]=true := by decide +kernel
def node1758 : Tree := .branch 0 3 node1756 node1757
theorem valid1758 : node1758.valid ![2,6,3,3,0,0,0] ![5,9,3,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1756,valid1757⟩
def node1759 : Tree := .skip
theorem valid1759 : node1759.valid ![2,10,3,3,0,0,0] ![5,10,3,6,2,2,1]=true := by decide +kernel
def node1760 : Tree := .branch 1 10 node1758 node1759
theorem valid1760 : node1760.valid ![2,6,3,3,0,0,0] ![5,10,3,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1758,valid1759⟩
def node1761 : Tree := .branch 0 2 node1755 node1760
theorem valid1761 : node1761.valid ![1,6,3,3,0,0,0] ![5,10,3,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1755,valid1760⟩
def node1762 : Tree := (.bad r961)
theorem valid1762 : node1762.valid ![1,6,3,3,3,0,0] ![5,10,3,6,3,2,1]=true := by decide +kernel
def node1763 : Tree := .branch 4 3 node1761 node1762
theorem valid1763 : node1763.valid ![1,6,3,3,0,0,0] ![5,10,3,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1761,valid1762⟩
def node1764 : Tree := (.bad r1758)
theorem valid1764 : node1764.valid ![1,6,3,3,0,0,2] ![5,10,3,6,3,2,2]=true := by decide +kernel
def node1765 : Tree := .branch 6 2 node1763 node1764
theorem valid1765 : node1765.valid ![1,6,3,3,0,0,0] ![5,10,3,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1763,valid1764⟩
def node1766 : Tree := .branch 1 6 node1754 node1765
theorem valid1766 : node1766.valid ![1,5,3,3,0,0,0] ![5,10,3,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1754,valid1765⟩
def node1767 : Tree := (.bad r1676)
theorem valid1767 : node1767.valid ![1,5,3,7,0,0,0] ![5,10,3,7,3,2,2]=true := by decide +kernel
def node1768 : Tree := .branch 3 7 node1766 node1767
theorem valid1768 : node1768.valid ![1,5,3,3,0,0,0] ![5,10,3,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1766,valid1767⟩
def node1769 : Tree := (.bad r1619)
theorem valid1769 : node1769.valid ![1,5,3,8,0,0,0] ![5,10,3,8,3,2,2]=true := by decide +kernel
def node1770 : Tree := .branch 3 8 node1768 node1769
theorem valid1770 : node1770.valid ![1,5,3,3,0,0,0] ![5,10,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1768,valid1769⟩
def node1771 : Tree := .branch 0 1 node1751 node1770
theorem valid1771 : node1771.valid ![0,5,3,3,0,0,0] ![5,10,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1751,valid1770⟩
def node1772 : Tree := (.bad r729)
theorem valid1772 : node1772.valid ![0,5,3,3,4,0,0] ![5,10,3,8,4,2,2]=true := by decide +kernel
def node1773 : Tree := .branch 4 4 node1771 node1772
theorem valid1773 : node1773.valid ![0,5,3,3,0,0,0] ![5,10,3,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1771,valid1772⟩
def node1774 : Tree := (.bad r843)
theorem valid1774 : node1774.valid ![0,5,3,3,0,3,0] ![5,10,3,8,4,3,2]=true := by decide +kernel
def node1775 : Tree := .branch 5 3 node1773 node1774
theorem valid1775 : node1775.valid ![0,5,3,3,0,0,0] ![5,10,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1773,valid1774⟩
def node1776 : Tree := .branch 3 3 node1740 node1775
theorem valid1776 : node1776.valid ![0,5,3,2,0,0,0] ![5,10,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1740,valid1775⟩
def node1777 : Tree := .branch 1 5 node1719 node1776
theorem valid1777 : node1777.valid ![0,4,3,2,0,0,0] ![5,10,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1719,valid1776⟩
def node1778 : Tree := (.bad r496)
theorem valid1778 : node1778.valid ![0,4,3,2,0,4,0] ![5,10,3,8,4,4,2]=true := by decide +kernel
def node1779 : Tree := .branch 5 4 node1777 node1778
theorem valid1779 : node1779.valid ![0,4,3,2,0,0,0] ![5,10,3,8,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1777,valid1778⟩
def node1780 : Tree := (.bad r740)
theorem valid1780 : node1780.valid ![0,4,3,2,0,0,3] ![5,10,3,8,4,4,3]=true := by decide +kernel
def node1781 : Tree := .branch 6 3 node1779 node1780
theorem valid1781 : node1781.valid ![0,4,3,2,0,0,0] ![5,10,3,8,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1779,valid1780⟩
def node1782 : Tree := .branch 3 2 node1700 node1781
theorem valid1782 : node1782.valid ![0,4,3,1,0,0,0] ![5,10,3,8,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1700,valid1781⟩
def node1783 : Tree := (.bad r739)
theorem valid1783 : node1783.valid ![0,4,3,1,5,0,0] ![5,10,3,8,5,4,3]=true := by decide +kernel
def node1784 : Tree := .branch 4 5 node1782 node1783
theorem valid1784 : node1784.valid ![0,4,3,1,0,0,0] ![5,10,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1782,valid1783⟩
def node1785 : Tree := .branch 1 4 node1657 node1784
theorem valid1785 : node1785.valid ![0,3,3,1,0,0,0] ![5,10,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1657,valid1784⟩
def node1786 : Tree := (.bad r377)
theorem valid1786 : node1786.valid ![0,3,3,1,6,0,0] ![5,10,3,8,6,4,3]=true := by decide +kernel
def node1787 : Tree := .branch 4 6 node1785 node1786
theorem valid1787 : node1787.valid ![0,3,3,1,0,0,0] ![5,10,3,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1785,valid1786⟩
def node1788 : Tree := (.bad r139)
theorem valid1788 : node1788.valid ![0,3,3,1,0,0,4] ![5,10,3,8,6,4,4]=true := by decide +kernel
def node1789 : Tree := .branch 6 4 node1787 node1788
theorem valid1789 : node1789.valid ![0,3,3,1,0,0,0] ![5,10,3,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1787,valid1788⟩
def node1790 : Tree := .branch 3 1 node1626 node1789
theorem valid1790 : node1790.valid ![0,3,3,0,0,0,0] ![5,10,3,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1626,valid1789⟩
def node1791 : Tree := (.bad r612)
theorem valid1791 : node1791.valid ![0,3,3,0,0,5,0] ![5,10,3,8,6,5,4]=true := by decide +kernel
def node1792 : Tree := .branch 5 5 node1790 node1791
theorem valid1792 : node1792.valid ![0,3,3,0,0,0,0] ![5,10,3,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1790,valid1791⟩
def node1793 : Tree := .branch 1 3 node1565 node1792
theorem valid1793 : node1793.valid ![0,2,3,0,0,0,0] ![5,10,3,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1565,valid1792⟩
def node1794 : Tree := (.bad r491)
theorem valid1794 : node1794.valid ![0,2,3,9,0,0,0] ![5,10,3,9,6,5,4]=true := by decide +kernel
def node1795 : Tree := .branch 3 9 node1793 node1794
theorem valid1795 : node1795.valid ![0,2,3,0,0,0,0] ![5,10,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1793,valid1794⟩
def node1796 : Tree := .branch 1 2 node1520 node1795
theorem valid1796 : node1796.valid ![0,1,3,0,0,0,0] ![5,10,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1520,valid1795⟩
def node1797 : Tree := .branch 1 1 node1469 node1796
theorem valid1797 : node1797.valid ![0,0,3,0,0,0,0] ![5,10,3,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1469,valid1796⟩
def node1798 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))))
theorem valid1798 : node1798.valid ![0,0,4,0,0,0,0] ![5,0,4,0,0,4,3]=true := by decide +kernel
def node1799 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r173)) (.bad r206))) (.bad r205))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1799 : node1799.valid ![0,0,4,0,1,0,0] ![0,0,4,0,6,4,3]=true := by decide +kernel

end
end Profile60

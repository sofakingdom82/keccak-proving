import Profile61Boxes19
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows23
import Profile61Rows24
import Profile61Rows28
import Profile61Rows29
import Profile61Rows4
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1800 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r126)) (.bad r148))) (.bad r259))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r259))))
theorem valid1800 : node1800.valid ![2,1,1,4,0,0,0,0] ![5,1,1,4,0,3,3,2]=true := by decide +kernel
def node1801 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r157))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r263))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r262)))
theorem valid1801 : node1801.valid ![2,1,1,4,1,0,0,0] ![2,1,1,4,4,3,2,2]=true := by decide +kernel
def node1802 : Tree := (.branch 5 3 (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r150))) (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r261))) (.bad r132)) (.bad r151))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r264)))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r4443))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r4442))) (.bad r153)) (.bad r262))) (.bad r4441))
theorem valid1802 : node1802.valid ![3,1,1,4,1,0,0,0] ![5,1,1,4,4,3,2,2]=true := by decide +kernel
def node1803 : Tree := .branch 0 3 node1801 node1802
theorem valid1803 : node1803.valid ![2,1,1,4,1,0,0,0] ![5,1,1,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1801,valid1802⟩
def node1804 : Tree := (.bad r149)
theorem valid1804 : node1804.valid ![2,1,1,4,1,0,3,0] ![5,1,1,4,4,3,3,2]=true := by decide +kernel
def node1805 : Tree := .branch 6 3 node1803 node1804
theorem valid1805 : node1805.valid ![2,1,1,4,1,0,0,0] ![5,1,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1803,valid1804⟩
def node1806 : Tree := .branch 4 1 node1800 node1805
theorem valid1806 : node1806.valid ![2,1,1,4,0,0,0,0] ![5,1,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1800,valid1805⟩
def node1807 : Tree := .branch 0 2 node1799 node1806
theorem valid1807 : node1807.valid ![1,1,1,4,0,0,0,0] ![5,1,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1799,valid1806⟩
def node1808 : Tree := .branch 0 1 node1798 node1807
theorem valid1808 : node1808.valid ![0,1,1,4,0,0,0,0] ![5,1,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1798,valid1807⟩
def node1809 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r266))) (.bad r163)) (.bad r265))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r269))) (.branch 4 3 (.branch 6 1 .skip (.bad r171)) (.bad r703))) (.bad r169)) (.bad r268))) (.bad r168)) (.bad r166)))
theorem valid1809 : node1809.valid ![0,1,1,5,0,0,0,0] ![0,1,1,5,4,3,2,2]=true := by decide +kernel
def node1810 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 7 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r177))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r273)) (.bad r705))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r272))) (.bad r179)) (.bad r704))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r188))) (.branch 4 1 (.branch 5 1 .skip (.bad r276)) (.bad r707))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r706))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r283))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r709))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r284)) (.bad r195)) (.bad r280)) (.bad r281))) (.bad r279)) (.bad r708))) (.bad r278)) (.bad r275))) (.bad r274)) (.bad r271)) (.bad r270))
theorem valid1810 : node1810.valid ![0,1,1,6,0,0,0,0] ![0,1,1,10,4,3,2,2]=true := by decide +kernel
def node1811 : Tree := .branch 3 6 node1809 node1810
theorem valid1811 : node1811.valid ![0,1,1,5,0,0,0,0] ![0,1,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1809,valid1810⟩
def node1812 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r266))) (.bad r163)) (.bad r265))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r267))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r269))) (.branch 4 3 (.branch 7 1 .skip (.bad r170)) (.bad r703))) (.bad r169)) (.bad r268))) (.bad r168)) (.bad r166)))
theorem valid1812 : node1812.valid ![1,1,1,5,0,0,0,0] ![1,1,1,5,4,3,2,2]=true := by decide +kernel
def node1813 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r266))) (.bad r163)) (.bad r265))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r169)) (.bad r171)) (.bad r269))) (.bad r268))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r170))) (.bad r172)) (.bad r267))) (.bad r168)) (.bad r166)))
theorem valid1813 : node1813.valid ![2,1,1,5,0,0,0,0] ![2,1,1,5,3,3,2,2]=true := by decide +kernel
def node1814 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r266))) (.branch 5 2 (.branch 7 1 .skip (.bad r164)) (.bad r4444))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r703)))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r4446))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r4445)))
theorem valid1814 : node1814.valid ![3,1,1,5,0,0,0,0] ![5,1,1,5,3,3,2,2]=true := by decide +kernel
def node1815 : Tree := .branch 0 3 node1813 node1814
theorem valid1815 : node1815.valid ![2,1,1,5,0,0,0,0] ![5,1,1,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1813,valid1814⟩
def node1816 : Tree := (.bad r3624)
theorem valid1816 : node1816.valid ![2,1,1,5,4,0,0,0] ![5,1,1,5,4,3,2,2]=true := by decide +kernel
def node1817 : Tree := .branch 4 4 node1815 node1816
theorem valid1817 : node1817.valid ![2,1,1,5,0,0,0,0] ![5,1,1,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1815,valid1816⟩
def node1818 : Tree := .branch 0 2 node1812 node1817
theorem valid1818 : node1818.valid ![1,1,1,5,0,0,0,0] ![5,1,1,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1812,valid1817⟩
def node1819 : Tree := (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r175))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r705))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r272))) (.bad r179)) (.bad r704))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r277)))) (.branch 4 1 (.branch 5 1 .skip (.bad r276)) (.bad r707))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r706))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 9 .skip (.bad r282))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r283))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r709))) (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r280)) (.bad r281)) (.bad r2654))) (.bad r279)) (.bad r708))) (.bad r278)) (.bad r275)))
theorem valid1819 : node1819.valid ![1,1,1,6,0,0,0,0] ![1,1,1,10,3,2,2,1]=true := by decide +kernel
def node1820 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r705))) (.branch 4 2 (.branch 7 1 .skip (.bad r180)) (.bad r3625))) (.bad r179)) (.bad r704))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r4447))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r273))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r705))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r272)) (.bad r3625))) (.bad r179)) (.bad r704))))
theorem valid1820 : node1820.valid ![2,1,1,6,0,0,0,0] ![5,1,1,6,3,2,2,1]=true := by decide +kernel
def node1821 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r189))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r3627))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r277)) (.bad r276)) (.bad r706))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r283))) (.branch 3 9 (.branch 6 1 .skip (.bad r194)) (.bad r709))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r280)) (.bad r281)) (.bad r2654))) (.bad r708)) (.bad r3628))) (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r707))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r3627))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r277)) (.bad r276)) (.bad r706))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r283))) (.branch 3 9 (.branch 6 1 .skip (.bad r194)) (.bad r709))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r280)) (.bad r281)) (.bad r2654))) (.bad r708)) (.bad r3628)))) (.bad r278)) (.bad r275)) (.bad r3626))
theorem valid1821 : node1821.valid ![2,1,1,7,0,0,0,0] ![5,1,1,10,3,2,2,1]=true := by decide +kernel
def node1822 : Tree := .branch 3 7 node1820 node1821
theorem valid1822 : node1822.valid ![2,1,1,6,0,0,0,0] ![5,1,1,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1820,valid1821⟩
def node1823 : Tree := .branch 0 2 node1819 node1822
theorem valid1823 : node1823.valid ![1,1,1,6,0,0,0,0] ![5,1,1,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1819,valid1822⟩
def node1824 : Tree := (.bad r274)
theorem valid1824 : node1824.valid ![1,1,1,6,4,0,0,0] ![5,1,1,10,4,2,2,1]=true := by decide +kernel
def node1825 : Tree := .branch 4 4 node1823 node1824
theorem valid1825 : node1825.valid ![1,1,1,6,0,0,0,0] ![5,1,1,10,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1823,valid1824⟩
def node1826 : Tree := (.bad r271)
theorem valid1826 : node1826.valid ![1,1,1,6,0,3,0,0] ![5,1,1,10,4,3,2,1]=true := by decide +kernel
def node1827 : Tree := .branch 5 3 node1825 node1826
theorem valid1827 : node1827.valid ![1,1,1,6,0,0,0,0] ![5,1,1,10,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1825,valid1826⟩
def node1828 : Tree := (.bad r270)
theorem valid1828 : node1828.valid ![1,1,1,6,0,0,0,2] ![5,1,1,10,4,3,2,2]=true := by decide +kernel
def node1829 : Tree := .branch 7 2 node1827 node1828
theorem valid1829 : node1829.valid ![1,1,1,6,0,0,0,0] ![5,1,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1827,valid1828⟩
def node1830 : Tree := .branch 3 6 node1818 node1829
theorem valid1830 : node1830.valid ![1,1,1,5,0,0,0,0] ![5,1,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1818,valid1829⟩
def node1831 : Tree := .branch 0 1 node1811 node1830
theorem valid1831 : node1831.valid ![0,1,1,5,0,0,0,0] ![5,1,1,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1811,valid1830⟩
def node1832 : Tree := (.bad r162)
theorem valid1832 : node1832.valid ![0,1,1,5,0,0,3,0] ![5,1,1,10,4,3,3,2]=true := by decide +kernel
def node1833 : Tree := .branch 6 3 node1831 node1832
theorem valid1833 : node1833.valid ![0,1,1,5,0,0,0,0] ![5,1,1,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1831,valid1832⟩
def node1834 : Tree := .branch 3 5 node1808 node1833
theorem valid1834 : node1834.valid ![0,1,1,4,0,0,0,0] ![5,1,1,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1808,valid1833⟩
def node1835 : Tree := (.bad r702)
theorem valid1835 : node1835.valid ![0,1,1,4,5,0,0,0] ![5,1,1,10,5,3,3,2]=true := by decide +kernel
def node1836 : Tree := .branch 4 5 node1834 node1835
theorem valid1836 : node1836.valid ![0,1,1,4,0,0,0,0] ![5,1,1,10,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1834,valid1835⟩
def node1837 : Tree := (.bad r260)
theorem valid1837 : node1837.valid ![0,1,1,4,0,4,0,0] ![5,1,1,10,5,4,3,2]=true := by decide +kernel
def node1838 : Tree := .branch 5 4 node1836 node1837
theorem valid1838 : node1838.valid ![0,1,1,4,0,0,0,0] ![5,1,1,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1836,valid1837⟩
def node1839 : Tree := .branch 3 4 node1797 node1838
theorem valid1839 : node1839.valid ![0,1,1,3,0,0,0,0] ![5,1,1,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1797,valid1838⟩
def node1840 : Tree := (.bad r257)
theorem valid1840 : node1840.valid ![0,1,1,3,6,0,0,0] ![5,1,1,10,6,4,3,2]=true := by decide +kernel
def node1841 : Tree := .branch 4 6 node1839 node1840
theorem valid1841 : node1841.valid ![0,1,1,3,0,0,0,0] ![5,1,1,10,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1839,valid1840⟩
def node1842 : Tree := (.bad r248)
theorem valid1842 : node1842.valid ![0,1,1,3,0,0,0,3] ![5,1,1,10,6,4,3,3]=true := by decide +kernel
def node1843 : Tree := .branch 7 3 node1841 node1842
theorem valid1843 : node1843.valid ![0,1,1,3,0,0,0,0] ![5,1,1,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1841,valid1842⟩
def node1844 : Tree := .branch 3 3 node1784 node1843
theorem valid1844 : node1844.valid ![0,1,1,2,0,0,0,0] ![5,1,1,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1784,valid1843⟩
def node1845 : Tree := (.bad r123)
theorem valid1845 : node1845.valid ![0,1,1,2,7,0,0,0] ![5,1,1,10,7,4,3,3]=true := by decide +kernel
def node1846 : Tree := .branch 4 7 node1844 node1845
theorem valid1846 : node1846.valid ![0,1,1,2,0,0,0,0] ![5,1,1,10,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1844,valid1845⟩
def node1847 : Tree := (.bad r240)
theorem valid1847 : node1847.valid ![0,1,1,2,0,5,0,0] ![5,1,1,10,7,5,3,3]=true := by decide +kernel
def node1848 : Tree := .branch 5 5 node1846 node1847
theorem valid1848 : node1848.valid ![0,1,1,2,0,0,0,0] ![5,1,1,10,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1846,valid1847⟩
def node1849 : Tree := (.bad r237)
theorem valid1849 : node1849.valid ![0,1,1,2,0,0,4,0] ![5,1,1,10,7,5,4,3]=true := by decide +kernel
def node1850 : Tree := .branch 6 4 node1848 node1849
theorem valid1850 : node1850.valid ![0,1,1,2,0,0,0,0] ![5,1,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1848,valid1849⟩
def node1851 : Tree := .branch 3 2 node1767 node1850
theorem valid1851 : node1851.valid ![0,1,1,1,0,0,0,0] ![5,1,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1767,valid1850⟩
def node1852 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid1852 : node1852.valid ![0,2,1,1,0,0,0,0] ![0,2,1,1,0,5,4,3]=true := by decide +kernel
def node1853 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225)))
theorem valid1853 : node1853.valid ![1,2,1,1,0,0,0,0] ![5,2,1,1,0,5,4,3]=true := by decide +kernel
def node1854 : Tree := .branch 0 1 node1852 node1853
theorem valid1854 : node1854.valid ![0,2,1,1,0,0,0,0] ![5,2,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1852,valid1853⟩
def node1855 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r229))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235))) (.branch 7 1 (.branch 4 6 (.branch 5 2 .skip (.bad r54)) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r234))) (.bad r86))) (.bad r232)) (.bad r81)))
theorem valid1855 : node1855.valid ![0,2,1,1,1,0,0,0] ![0,2,1,1,6,4,3,3]=true := by decide +kernel
def node1856 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r229))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78)))) (.bad r24)) (.bad r228))))
theorem valid1856 : node1856.valid ![1,2,1,1,1,0,0,0] ![5,2,1,1,1,4,3,3]=true := by decide +kernel
def node1857 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r36)) (.bad r83))) (.bad r85))) (.bad r231))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r236))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r235))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r234))) (.bad r86)))
theorem valid1857 : node1857.valid ![1,2,1,1,2,0,0,0] ![1,2,1,1,6,3,3,2]=true := by decide +kernel
def node1858 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r85))) (.bad r231))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r231))))
theorem valid1858 : node1858.valid ![2,2,1,1,2,0,0,0] ![5,2,1,1,2,3,3,2]=true := by decide +kernel
def node1859 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r235))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r234)))
theorem valid1859 : node1859.valid ![2,2,1,1,3,0,0,0] ![2,2,1,1,6,3,2,2]=true := by decide +kernel
def node1860 : Tree := (.branch 5 3 (.branch 4 4 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r87))) (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r233))) (.bad r45)) (.bad r88))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r236)))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r4528))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r4527))) (.bad r90)) (.bad r234))) (.bad r4526))
theorem valid1860 : node1860.valid ![3,2,1,1,3,0,0,0] ![5,2,1,1,6,3,2,2]=true := by decide +kernel
def node1861 : Tree := .branch 0 3 node1859 node1860
theorem valid1861 : node1861.valid ![2,2,1,1,3,0,0,0] ![5,2,1,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1859,valid1860⟩
def node1862 : Tree := (.bad r86)
theorem valid1862 : node1862.valid ![2,2,1,1,3,0,3,0] ![5,2,1,1,6,3,3,2]=true := by decide +kernel
def node1863 : Tree := .branch 6 3 node1861 node1862
theorem valid1863 : node1863.valid ![2,2,1,1,3,0,0,0] ![5,2,1,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1861,valid1862⟩
def node1864 : Tree := .branch 4 3 node1858 node1863
theorem valid1864 : node1864.valid ![2,2,1,1,2,0,0,0] ![5,2,1,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1858,valid1863⟩
def node1865 : Tree := .branch 0 2 node1857 node1864
theorem valid1865 : node1865.valid ![1,2,1,1,2,0,0,0] ![5,2,1,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1857,valid1864⟩
def node1866 : Tree := (.bad r232)
theorem valid1866 : node1866.valid ![1,2,1,1,2,4,0,0] ![5,2,1,1,6,4,3,2]=true := by decide +kernel
def node1867 : Tree := .branch 5 4 node1865 node1866
theorem valid1867 : node1867.valid ![1,2,1,1,2,0,0,0] ![5,2,1,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1865,valid1866⟩
def node1868 : Tree := (.bad r81)
theorem valid1868 : node1868.valid ![1,2,1,1,2,0,0,3] ![5,2,1,1,6,4,3,3]=true := by decide +kernel
def node1869 : Tree := .branch 7 3 node1867 node1868
theorem valid1869 : node1869.valid ![1,2,1,1,2,0,0,0] ![5,2,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1867,valid1868⟩
def node1870 : Tree := .branch 4 2 node1856 node1869
theorem valid1870 : node1870.valid ![1,2,1,1,1,0,0,0] ![5,2,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1856,valid1869⟩
def node1871 : Tree := .branch 0 1 node1855 node1870
theorem valid1871 : node1871.valid ![0,2,1,1,1,0,0,0] ![5,2,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1855,valid1870⟩
def node1872 : Tree := (.bad r80)
theorem valid1872 : node1872.valid ![0,2,1,1,1,5,0,0] ![5,2,1,1,6,5,3,3]=true := by decide +kernel
def node1873 : Tree := .branch 5 5 node1871 node1872
theorem valid1873 : node1873.valid ![0,2,1,1,1,0,0,0] ![5,2,1,1,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1871,valid1872⟩
def node1874 : Tree := (.bad r75)
theorem valid1874 : node1874.valid ![0,2,1,1,1,0,4,0] ![5,2,1,1,6,5,4,3]=true := by decide +kernel
def node1875 : Tree := .branch 6 4 node1873 node1874
theorem valid1875 : node1875.valid ![0,2,1,1,1,0,0,0] ![5,2,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1873,valid1874⟩
def node1876 : Tree := .branch 4 1 node1854 node1875
theorem valid1876 : node1876.valid ![0,2,1,1,0,0,0,0] ![5,2,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1854,valid1875⟩
def node1877 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100)))
theorem valid1877 : node1877.valid ![0,2,1,2,0,0,0,0] ![0,2,1,2,0,4,3,3]=true := by decide +kernel
def node1878 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r69)) (.bad r102))) (.bad r104))) (.bad r239))) (.bad r100))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 4 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67)))) (.bad r98))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r70)) (.bad r104))) (.bad r239))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r239)))) (.bad r100))))
theorem valid1878 : node1878.valid ![1,2,1,2,0,0,0,0] ![5,2,1,2,0,4,3,3]=true := by decide +kernel
def node1879 : Tree := .branch 0 1 node1877 node1878
theorem valid1879 : node1879.valid ![0,2,1,2,0,0,0,0] ![5,2,1,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1877,valid1878⟩
def node1880 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r880))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid1880 : node1880.valid ![0,2,1,2,1,0,0,0] ![0,2,1,2,6,4,3,2]=true := by decide +kernel
def node1881 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))) (.bad r106)))
theorem valid1881 : node1881.valid ![1,2,1,2,1,0,0,0] ![1,2,1,2,1,4,3,2]=true := by decide +kernel
def node1882 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r107))) (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r242))) (.bad r78)) (.bad r108))))) (.bad r4529))) (.bad r106)))
theorem valid1882 : node1882.valid ![2,2,1,2,1,0,0,0] ![5,2,1,2,1,4,3,2]=true := by decide +kernel
def node1883 : Tree := .branch 0 2 node1881 node1882
theorem valid1883 : node1883.valid ![1,2,1,2,1,0,0,0] ![5,2,1,2,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1881,valid1882⟩
def node1884 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r245))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 4 5 (.branch 7 1 .skip (.bad r119)) (.bad r880))) (.bad r118)) (.bad r246))) (.bad r117)) (.bad r115)))
theorem valid1884 : node1884.valid ![1,2,1,2,2,0,0,0] ![1,2,1,2,6,3,2,2]=true := by decide +kernel
def node1885 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r244))) (.bad r112)) (.bad r243))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r118)) (.bad r120)) (.bad r247))) (.bad r246))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r89)) (.bad r119))) (.bad r121)) (.bad r245))) (.bad r117)) (.bad r115)))
theorem valid1885 : node1885.valid ![2,2,1,2,2,0,0,0] ![2,2,1,2,5,3,2,2]=true := by decide +kernel
def node1886 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r244))) (.branch 5 2 (.branch 7 1 .skip (.bad r113)) (.bad r4530))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r880)))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r4532))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r4531)))
theorem valid1886 : node1886.valid ![3,2,1,2,2,0,0,0] ![5,2,1,2,5,3,2,2]=true := by decide +kernel
def node1887 : Tree := .branch 0 3 node1885 node1886
theorem valid1887 : node1887.valid ![2,2,1,2,2,0,0,0] ![5,2,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1885,valid1886⟩
def node1888 : Tree := (.bad r3698)
theorem valid1888 : node1888.valid ![2,2,1,2,6,0,0,0] ![5,2,1,2,6,3,2,2]=true := by decide +kernel
def node1889 : Tree := .branch 4 6 node1887 node1888
theorem valid1889 : node1889.valid ![2,2,1,2,2,0,0,0] ![5,2,1,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1887,valid1888⟩

end
end Profile61

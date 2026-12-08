import Profile60Boxes19
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows16
import Profile60Rows18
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
def node1800 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r134)) (.bad r203)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r204))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r206))) (.bad r137)) (.bad r205))) (.bad r172))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r206))) (.bad r137)) (.bad r205))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r206))) (.branch 4 5 (.branch 6 1 .skip (.bad r173)) (.bad r2505))) (.bad r137)) (.bad r205)))) (.bad r172)))) (.bad r135)) (.bad r171)))
theorem valid1800 : node1800.valid ![1,0,4,0,1,0,0] ![5,0,4,0,6,4,3]=true := by decide +kernel
def node1801 : Tree := .branch 0 1 node1799 node1800
theorem valid1801 : node1801.valid ![0,0,4,0,1,0,0] ![5,0,4,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1799,valid1800⟩
def node1802 : Tree := .branch 4 1 node1798 node1801
theorem valid1802 : node1802.valid ![0,0,4,0,0,0,0] ![5,0,4,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1798,valid1801⟩
def node1803 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r141))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r179)) (.bad r210))) (.bad r178))) (.bad r209))) (.bad r176)) (.bad r208)))
theorem valid1803 : node1803.valid ![0,0,4,1,0,0,0] ![0,0,4,1,5,4,3]=true := by decide +kernel
def node1804 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r141))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r143))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r210))) (.bad r178))) (.bad r209))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r179)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r210))) (.bad r178))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r144))) (.branch 6 1 (.branch 4 5 .skip (.bad r179)) (.bad r210))) (.bad r178)) (.bad r2506)))) (.bad r209)))) (.bad r176)) (.bad r208)))
theorem valid1804 : node1804.valid ![1,0,4,1,0,0,0] ![5,0,4,1,5,4,3]=true := by decide +kernel
def node1805 : Tree := .branch 0 1 node1803 node1804
theorem valid1805 : node1805.valid ![0,0,4,1,0,0,0] ![5,0,4,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1803,valid1804⟩
def node1806 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r145))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r110)) (.bad r182))) (.bad r215))) (.bad r214))) (.bad r146)))
theorem valid1806 : node1806.valid ![0,0,4,2,0,0,0] ![0,0,4,2,4,3,3]=true := by decide +kernel
def node1807 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r145))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r147)) (.bad r215))) (.bad r214))) (.bad r146))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r180)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r182))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r183))) (.bad r147)) (.bad r214))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r215)))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r2509))) (.bad r214))) (.bad r2508))) (.bad r146))))
theorem valid1807 : node1807.valid ![1,0,4,2,0,0,0] ![5,0,4,2,4,3,3]=true := by decide +kernel
def node1808 : Tree := .branch 0 1 node1806 node1807
theorem valid1808 : node1808.valid ![0,0,4,2,0,0,0] ![5,0,4,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1806,valid1807⟩
def node1809 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r219)) (.bad r220))) (.bad r152)) (.bad r218))) (.bad r185)))
theorem valid1809 : node1809.valid ![0,0,4,3,0,0,0] ![0,0,4,3,4,3,2]=true := by decide +kernel
def node1810 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r219)) (.bad r220))) (.bad r152)) (.bad r218))) (.bad r185))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r152)) (.bad r186)) (.bad r219))) (.bad r218))) (.bad r185))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r217)))) (.bad r2510))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r218)) (.bad r220)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r186))) (.bad r219))) (.bad r185)) (.bad r2511)))) (.bad r2010)))
theorem valid1810 : node1810.valid ![1,0,4,3,0,0,0] ![5,0,4,3,4,3,2]=true := by decide +kernel
def node1811 : Tree := .branch 0 1 node1809 node1810
theorem valid1811 : node1811.valid ![0,0,4,3,0,0,0] ![5,0,4,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1809,valid1810⟩
def node1812 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r190))) (.bad r224))) (.bad r189)) (.bad r223))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r192))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r226))) (.branch 4 2 (.branch 5 2 (.branch 3 7 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r195))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 4 1 .skip (.bad r167))) (.bad r230)) (.bad r231))) (.bad r196)) (.bad r229))) (.bad r227)) (.bad r225)))
theorem valid1812 : node1812.valid ![0,0,4,4,0,0,0] ![0,0,4,9,3,2,2]=true := by decide +kernel
def node1813 : Tree := (.branch 3 5 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r190))) (.bad r224))) (.bad r189)) (.bad r223))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r192)) (.bad r194)))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r226))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r231))) (.branch 3 7 (.branch 6 1 .skip (.bad r197)) (.bad r1455))) (.bad r196)) (.bad r229))) (.bad r227)) (.bad r225)))
theorem valid1813 : node1813.valid ![1,0,4,4,0,0,0] ![1,0,4,8,3,2,2]=true := by decide +kernel
def node1814 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r224)) (.bad r2011))) (.bad r189)) (.bad r223))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r224))) (.branch 4 2 (.branch 6 1 .skip (.bad r222)) (.bad r2011))) (.bad r189)) (.bad r223))))
theorem valid1814 : node1814.valid ![2,0,4,4,0,0,0] ![5,0,4,4,3,2,2]=true := by decide +kernel
def node1815 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r194))) (.bad r2013))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r231))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r228)) (.bad r1455))) (.bad r229))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2013))) (.branch 6 1 (.branch 4 2 .skip (.bad r194)) (.bad r226))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r230))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r231))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r228)) (.bad r1455))) (.bad r229)))) (.bad r227)) (.bad r225)) (.bad r2012))
theorem valid1815 : node1815.valid ![2,0,4,5,0,0,0] ![5,0,4,8,3,2,2]=true := by decide +kernel
def node1816 : Tree := .branch 3 5 node1814 node1815
theorem valid1816 : node1816.valid ![2,0,4,4,0,0,0] ![5,0,4,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1814,valid1815⟩
def node1817 : Tree := .branch 0 2 node1813 node1816
theorem valid1817 : node1817.valid ![1,0,4,4,0,0,0] ![5,0,4,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1813,valid1816⟩
def node1818 : Tree := (.bad r1454)
theorem valid1818 : node1818.valid ![1,0,4,9,0,0,0] ![5,0,4,9,3,2,2]=true := by decide +kernel
def node1819 : Tree := .branch 3 9 node1817 node1818
theorem valid1819 : node1819.valid ![1,0,4,4,0,0,0] ![5,0,4,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1817,valid1818⟩
def node1820 : Tree := .branch 0 1 node1812 node1819
theorem valid1820 : node1820.valid ![0,0,4,4,0,0,0] ![5,0,4,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1812,valid1819⟩
def node1821 : Tree := (.bad r191)
theorem valid1821 : node1821.valid ![0,0,4,4,4,0,0] ![5,0,4,9,4,2,2]=true := by decide +kernel
def node1822 : Tree := .branch 4 4 node1820 node1821
theorem valid1822 : node1822.valid ![0,0,4,4,0,0,0] ![5,0,4,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1820,valid1821⟩
def node1823 : Tree := (.bad r221)
theorem valid1823 : node1823.valid ![0,0,4,4,0,3,0] ![5,0,4,9,4,3,2]=true := by decide +kernel
def node1824 : Tree := .branch 5 3 node1822 node1823
theorem valid1824 : node1824.valid ![0,0,4,4,0,0,0] ![5,0,4,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1822,valid1823⟩
def node1825 : Tree := .branch 3 4 node1811 node1824
theorem valid1825 : node1825.valid ![0,0,4,3,0,0,0] ![5,0,4,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1811,valid1824⟩
def node1826 : Tree := (.bad r184)
theorem valid1826 : node1826.valid ![0,0,4,3,0,0,3] ![5,0,4,9,4,3,3]=true := by decide +kernel
def node1827 : Tree := .branch 6 3 node1825 node1826
theorem valid1827 : node1827.valid ![0,0,4,3,0,0,0] ![5,0,4,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1825,valid1826⟩
def node1828 : Tree := .branch 3 3 node1808 node1827
theorem valid1828 : node1828.valid ![0,0,4,2,0,0,0] ![5,0,4,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1808,valid1827⟩
def node1829 : Tree := (.bad r216)
theorem valid1829 : node1829.valid ![0,0,4,2,5,0,0] ![5,0,4,9,5,3,3]=true := by decide +kernel
def node1830 : Tree := .branch 4 5 node1828 node1829
theorem valid1830 : node1830.valid ![0,0,4,2,0,0,0] ![5,0,4,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1828,valid1829⟩
def node1831 : Tree := (.bad r212)
theorem valid1831 : node1831.valid ![0,0,4,2,0,4,0] ![5,0,4,9,5,4,3]=true := by decide +kernel
def node1832 : Tree := .branch 5 4 node1830 node1831
theorem valid1832 : node1832.valid ![0,0,4,2,0,0,0] ![5,0,4,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1830,valid1831⟩
def node1833 : Tree := .branch 3 2 node1805 node1832
theorem valid1833 : node1833.valid ![0,0,4,1,0,0,0] ![5,0,4,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1805,valid1832⟩
def node1834 : Tree := (.bad r211)
theorem valid1834 : node1834.valid ![0,0,4,1,6,0,0] ![5,0,4,9,6,4,3]=true := by decide +kernel
def node1835 : Tree := .branch 4 6 node1833 node1834
theorem valid1835 : node1835.valid ![0,0,4,1,0,0,0] ![5,0,4,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1833,valid1834⟩
def node1836 : Tree := .branch 3 1 node1802 node1835
theorem valid1836 : node1836.valid ![0,0,4,0,0,0,0] ![5,0,4,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1802,valid1835⟩
def node1837 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169))))
theorem valid1837 : node1837.valid ![0,1,4,0,0,0,0] ![5,1,4,0,0,4,3]=true := by decide +kernel
def node1838 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r206)) (.bad r387))) (.bad r137)) (.bad r205))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1838 : node1838.valid ![0,1,4,0,1,0,0] ![0,1,4,0,6,4,3]=true := by decide +kernel
def node1839 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r203))))
theorem valid1839 : node1839.valid ![1,1,4,0,1,0,0] ![5,1,4,0,1,4,3]=true := by decide +kernel
def node1840 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r206)) (.bad r387))) (.bad r137)) (.bad r205))) (.bad r172))) (.branch 4 6 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r137)) (.bad r173)) (.bad r206))) (.bad r205))) (.bad r172))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r204)))) (.bad r2556))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r387)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r206))) (.bad r172)) (.bad r2557)))) (.bad r2068))) (.bad r135)) (.bad r171))
theorem valid1840 : node1840.valid ![1,1,4,0,2,0,0] ![5,1,4,0,6,4,3]=true := by decide +kernel
def node1841 : Tree := .branch 4 2 node1839 node1840
theorem valid1841 : node1841.valid ![1,1,4,0,1,0,0] ![5,1,4,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1839,valid1840⟩
def node1842 : Tree := .branch 0 1 node1838 node1841
theorem valid1842 : node1842.valid ![0,1,4,0,1,0,0] ![5,1,4,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1838,valid1841⟩
def node1843 : Tree := .branch 4 1 node1837 node1842
theorem valid1843 : node1843.valid ![0,1,4,0,0,0,0] ![5,1,4,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1837,valid1842⟩
def node1844 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r179))) (.bad r389))) (.bad r178)) (.bad r388))) (.bad r209))) (.bad r176)) (.bad r208)))
theorem valid1844 : node1844.valid ![0,1,4,1,0,0,0] ![0,1,4,1,5,4,3]=true := by decide +kernel
def node1845 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r102)) (.bad r207))) (.bad r175)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r179))) (.bad r389))) (.bad r178)) (.bad r388))) (.bad r209))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r389)) (.bad r2069))) (.bad r178)) (.bad r388))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r389))) (.branch 4 4 (.branch 6 1 .skip (.bad r210)) (.bad r2069))) (.bad r178)) (.bad r388)))) (.bad r209)))) (.bad r176)) (.bad r208)))
theorem valid1845 : node1845.valid ![1,1,4,1,0,0,0] ![5,1,4,1,5,4,3]=true := by decide +kernel
def node1846 : Tree := .branch 0 1 node1844 node1845
theorem valid1846 : node1846.valid ![0,1,4,1,0,0,0] ![5,1,4,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1844,valid1845⟩
def node1847 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r182))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r391))) (.bad r214))) (.bad r146)) (.bad r390)))
theorem valid1847 : node1847.valid ![0,1,4,2,0,0,0] ![0,1,4,2,4,3,3]=true := by decide +kernel
def node1848 : Tree := (.branch 6 3 (.branch 4 4 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r186))) (.bad r185)) (.bad r220))) (.bad r393))) (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r224)) (.bad r395))) (.bad r189)) (.bad r223))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 2 .skip (.bad r198))) (.branch 4 1 (.branch 3 7 .skip (.bad r230)) (.bad r397))) (.branch 6 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r194)) (.bad r228))) (.bad r231)) (.bad r226))) (.bad r227)) (.bad r225)) (.bad r396))) (.bad r221))) (.bad r394)) (.bad r184))
theorem valid1848 : node1848.valid ![0,1,4,3,0,0,0] ![0,1,4,7,4,3,3]=true := by decide +kernel
def node1849 : Tree := .branch 3 3 node1847 node1848
theorem valid1849 : node1849.valid ![0,1,4,2,0,0,0] ![0,1,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1847,valid1848⟩
def node1850 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r215)))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r391))) (.bad r214))) (.bad r146)) (.bad r390))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r180)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r181))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r215))) (.bad r2071))) (.bad r214)) (.bad r2070))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2071))) (.branch 6 1 (.branch 4 4 .skip (.bad r215)) (.bad r391))) (.bad r214)) (.bad r2070)))) (.bad r146)) (.bad r390))))
theorem valid1850 : node1850.valid ![1,1,4,2,0,0,0] ![5,1,4,2,4,3,3]=true := by decide +kernel
def node1851 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r218))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r186))) (.bad r219))) (.bad r185)) (.bad r393))) (.branch 4 3 (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r189)) (.bad r222)) (.bad r224))) (.bad r223))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 6 .skip (.bad r229))) (.branch 3 6 (.branch 4 1 .skip (.bad r397)) (.bad r1491))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r231)) (.bad r226)) (.bad r1490))) (.bad r225)) (.bad r396))) (.bad r221)) (.bad r1489)))
theorem valid1851 : node1851.valid ![1,1,4,3,0,0,0] ![1,1,4,7,3,3,2]=true := by decide +kernel
def node1852 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r218)) (.bad r220)))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r2073))) (.bad r393))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r218)) (.bad r220)))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r2073))) (.bad r393))))
theorem valid1852 : node1852.valid ![2,1,4,3,0,0,0] ![5,1,4,3,3,2,2]=true := by decide +kernel
def node1853 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r223))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r222))) (.bad r224))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r229)) (.bad r1455)))) (.branch 3 6 (.branch 4 1 .skip (.bad r397)) (.bad r1491))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r231)) (.bad r226)) (.bad r1490))) (.bad r396))) (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r395)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r222)) (.bad r2967))) (.bad r224))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.branch 3 6 (.branch 0 5 .skip (.bad r3623)) (.bad r229))) (.bad r1455))) (.branch 3 6 (.branch 4 1 .skip (.bad r397)) (.bad r1491))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.branch 3 7 (.branch 0 5 .skip (.bad r3624)) (.bad r231))) (.bad r226)) (.bad r1490))) (.bad r396)))) (.bad r1489)) (.bad r2074))
theorem valid1853 : node1853.valid ![2,1,4,4,0,0,0] ![5,1,4,7,3,2,2]=true := by decide +kernel
def node1854 : Tree := .branch 3 4 node1852 node1853
theorem valid1854 : node1854.valid ![2,1,4,3,0,0,0] ![5,1,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1852,valid1853⟩
def node1855 : Tree := (.bad r2072)
theorem valid1855 : node1855.valid ![2,1,4,3,0,3,0] ![5,1,4,7,3,3,2]=true := by decide +kernel
def node1856 : Tree := .branch 5 3 node1854 node1855
theorem valid1856 : node1856.valid ![2,1,4,3,0,0,0] ![5,1,4,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1854,valid1855⟩
def node1857 : Tree := .branch 0 2 node1851 node1856
theorem valid1857 : node1857.valid ![1,1,4,3,0,0,0] ![5,1,4,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1851,valid1856⟩
def node1858 : Tree := (.bad r394)
theorem valid1858 : node1858.valid ![1,1,4,3,4,0,0] ![5,1,4,7,4,3,2]=true := by decide +kernel
def node1859 : Tree := .branch 4 4 node1857 node1858
theorem valid1859 : node1859.valid ![1,1,4,3,0,0,0] ![5,1,4,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1857,valid1858⟩
def node1860 : Tree := (.bad r184)
theorem valid1860 : node1860.valid ![1,1,4,3,0,0,3] ![5,1,4,7,4,3,3]=true := by decide +kernel
def node1861 : Tree := .branch 6 3 node1859 node1860
theorem valid1861 : node1861.valid ![1,1,4,3,0,0,0] ![5,1,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1859,valid1860⟩
def node1862 : Tree := .branch 3 3 node1850 node1861
theorem valid1862 : node1862.valid ![1,1,4,2,0,0,0] ![5,1,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1850,valid1861⟩
def node1863 : Tree := .branch 0 1 node1849 node1862
theorem valid1863 : node1863.valid ![0,1,4,2,0,0,0] ![5,1,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1849,valid1862⟩
def node1864 : Tree := (.bad r216)
theorem valid1864 : node1864.valid ![0,1,4,2,5,0,0] ![5,1,4,7,5,3,3]=true := by decide +kernel
def node1865 : Tree := .branch 4 5 node1863 node1864
theorem valid1865 : node1865.valid ![0,1,4,2,0,0,0] ![5,1,4,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1863,valid1864⟩
def node1866 : Tree := (.bad r212)
theorem valid1866 : node1866.valid ![0,1,4,2,0,4,0] ![5,1,4,7,5,4,3]=true := by decide +kernel
def node1867 : Tree := .branch 5 4 node1865 node1866
theorem valid1867 : node1867.valid ![0,1,4,2,0,0,0] ![5,1,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1865,valid1866⟩
def node1868 : Tree := .branch 3 2 node1846 node1867
theorem valid1868 : node1868.valid ![0,1,4,1,0,0,0] ![5,1,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1846,valid1867⟩
def node1869 : Tree := (.bad r211)
theorem valid1869 : node1869.valid ![0,1,4,1,6,0,0] ![5,1,4,7,6,4,3]=true := by decide +kernel
def node1870 : Tree := .branch 4 6 node1868 node1869
theorem valid1870 : node1870.valid ![0,1,4,1,0,0,0] ![5,1,4,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1868,valid1869⟩
def node1871 : Tree := .branch 3 1 node1843 node1870
theorem valid1871 : node1871.valid ![0,1,4,0,0,0,0] ![5,1,4,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1843,valid1870⟩
def node1872 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r170))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r507))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r172)) (.bad r387))) (.bad r508))) (.bad r171))) (.bad r506)))
theorem valid1872 : node1872.valid ![0,2,4,0,0,0,0] ![0,2,4,0,5,4,3]=true := by decide +kernel
def node1873 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169))))
theorem valid1873 : node1873.valid ![1,2,4,0,0,0,0] ![5,2,4,0,0,4,3]=true := by decide +kernel
def node1874 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r507))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r205))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r206))) (.bad r172)) (.bad r508))) (.bad r171))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r203)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r507))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r387)))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r2123))) (.bad r508))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r387)))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r2123))) (.bad r508)))) (.bad r171)) (.bad r2122)))) (.bad r506))
theorem valid1874 : node1874.valid ![1,2,4,0,1,0,0] ![5,2,4,0,5,4,3]=true := by decide +kernel
def node1875 : Tree := .branch 4 1 node1873 node1874
theorem valid1875 : node1875.valid ![1,2,4,0,0,0,0] ![5,2,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1873,valid1874⟩
def node1876 : Tree := .branch 0 1 node1872 node1875
theorem valid1876 : node1876.valid ![0,2,4,0,0,0,0] ![5,2,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1872,valid1875⟩
def node1877 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r389)) (.bad r512))) (.bad r178)) (.bad r388))) (.bad r209))) (.bad r176)) (.bad r208)))
theorem valid1877 : node1877.valid ![0,2,4,1,0,0,0] ![0,2,4,1,5,4,3]=true := by decide +kernel
def node1878 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r178)) (.bad r210)) (.bad r389))) (.bad r388))) (.bad r209))) (.bad r176)) (.bad r208)))
theorem valid1878 : node1878.valid ![1,2,4,1,0,0,0] ![1,2,4,1,4,4,3]=true := by decide +kernel
def node1879 : Tree := (.branch 5 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r510)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2125))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r388))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r210))) (.bad r389))) (.bad r209)) (.bad r2126))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r511))) (.bad r2125))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r388)) (.bad r512)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r210)) (.bad r3033))) (.bad r389))) (.bad r209)) (.bad r2126)))) (.bad r208))) (.bad r2124))
theorem valid1879 : node1879.valid ![2,2,4,1,0,0,0] ![5,2,4,1,4,4,3]=true := by decide +kernel
def node1880 : Tree := .branch 0 2 node1878 node1879
theorem valid1880 : node1880.valid ![1,2,4,1,0,0,0] ![5,2,4,1,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1878,valid1879⟩
def node1881 : Tree := (.bad r1525)
theorem valid1881 : node1881.valid ![1,2,4,1,5,0,0] ![5,2,4,1,5,4,3]=true := by decide +kernel
def node1882 : Tree := .branch 4 5 node1880 node1881
theorem valid1882 : node1882.valid ![1,2,4,1,0,0,0] ![5,2,4,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1880,valid1881⟩
def node1883 : Tree := .branch 0 1 node1877 node1882
theorem valid1883 : node1883.valid ![0,2,4,1,0,0,0] ![5,2,4,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1877,valid1882⟩
def node1884 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r181))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r215))) (.bad r515))) (.bad r214)) (.bad r514))) (.bad r390))) (.branch 5 3 (.branch 4 4 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r218)) (.bad r220)))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r517))) (.bad r393))) (.branch 6 2 (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r188))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r224))) (.branch 4 2 (.branch 6 1 .skip (.bad r222)) (.bad r395))) (.bad r223))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 7 .skip (.branch 6 1 .skip (.bad r230))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 6 1 (.branch 3 6 .skip (.branch 3 7 (.branch 5 1 .skip (.bad r228)) (.bad r505))) (.bad r397))) (.bad r396)) (.bad r519))) (.bad r518))) (.bad r394)) (.bad r516)))
theorem valid1884 : node1884.valid ![0,2,4,2,0,0,0] ![0,2,4,7,4,3,2]=true := by decide +kernel
def node1885 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r515)) (.bad r1526))) (.bad r214)) (.bad r514))) (.bad r390))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r180)) (.bad r2127)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r183))) (.branch 4 3 (.branch 6 1 .skip (.bad r391)) (.bad r1526))) (.bad r214)) (.bad r514))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3036))) (.bad r515))) (.branch 4 3 (.branch 6 1 .skip (.bad r391)) (.bad r1526))) (.bad r214)) (.bad r514)))) (.bad r390))))
theorem valid1885 : node1885.valid ![1,2,4,2,0,0,0] ![5,2,4,2,4,3,2]=true := by decide +kernel
def node1886 : Tree := (.branch 3 4 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r217))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r220))) (.bad r1528))) (.bad r393)) (.bad r1527))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r395)))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r1529))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 7 .skip (.branch 6 1 .skip (.bad r230))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r505)) (.bad r397)) (.bad r1490))) (.bad r396)) (.bad r519))) (.bad r1489)) (.bad r518)))
theorem valid1886 : node1886.valid ![1,2,4,3,0,0,0] ![1,2,4,7,3,2,2]=true := by decide +kernel
def node1887 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r220))) (.bad r1528))) (.bad r393)) (.bad r1527))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1528))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r220)) (.bad r3037))) (.bad r517))) (.bad r393)) (.bad r1527))))
theorem valid1887 : node1887.valid ![2,2,4,3,0,0,0] ![5,2,4,3,3,2,2]=true := by decide +kernel
def node1888 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r395)))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r1529))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r1491))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r505)) (.bad r397)) (.bad r1490))) (.bad r396)) (.bad r519))) (.branch 3 5 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r223)) (.bad r3039))) (.bad r395))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r224)) (.bad r3040))) (.bad r1529))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 6 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 7 .skip (.bad r3722))) (.bad r1491))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r505)) (.bad r2968))) (.bad r397)) (.bad r1490))) (.bad r396)) (.bad r519)))) (.bad r1489)) (.bad r518))
theorem valid1888 : node1888.valid ![2,2,4,4,0,0,0] ![5,2,4,7,3,2,2]=true := by decide +kernel
def node1889 : Tree := .branch 3 4 node1887 node1888
theorem valid1889 : node1889.valid ![2,2,4,3,0,0,0] ![5,2,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1887,valid1888⟩

end
end Profile60

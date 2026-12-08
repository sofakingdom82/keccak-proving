import Profile61Boxes29
import Profile61Boxes30
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2790 : Tree := (.bad r1945)
theorem valid2790 : node2790.valid ![0,7,2,0,6,0,0,0] ![0,10,2,0,6,3,2,2]=true := by decide +kernel
def node2791 : Tree := .branch 4 6 node2789 node2790
theorem valid2791 : node2791.valid ![0,7,2,0,2,0,0,0] ![0,10,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2789,valid2790⟩
def node2792 : Tree := .branch 1 7 node2786 node2791
theorem valid2792 : node2792.valid ![0,6,2,0,2,0,0,0] ![0,10,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2786,valid2791⟩
def node2793 : Tree := (.bad r1533)
theorem valid2793 : node2793.valid ![0,6,2,0,2,0,3,0] ![0,10,2,0,6,3,3,2]=true := by decide +kernel
def node2794 : Tree := .branch 6 3 node2792 node2793
theorem valid2794 : node2794.valid ![0,6,2,0,2,0,0,0] ![0,10,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2792,valid2793⟩
def node2795 : Tree := .branch 4 2 node2785 node2794
theorem valid2795 : node2795.valid ![0,6,2,0,1,0,0,0] ![0,10,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2785,valid2794⟩
def node2796 : Tree := (.bad r1730)
theorem valid2796 : node2796.valid ![0,6,2,0,1,4,0,0] ![0,10,2,0,6,4,3,2]=true := by decide +kernel
def node2797 : Tree := .branch 5 4 node2795 node2796
theorem valid2797 : node2797.valid ![0,6,2,0,1,0,0,0] ![0,10,2,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2795,valid2796⟩
def node2798 : Tree := (.bad r1729)
theorem valid2798 : node2798.valid ![0,6,2,0,1,0,0,3] ![0,10,2,0,6,4,3,3]=true := by decide +kernel
def node2799 : Tree := .branch 7 3 node2797 node2798
theorem valid2799 : node2799.valid ![0,6,2,0,1,0,0,0] ![0,10,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2797,valid2798⟩
def node2800 : Tree := .branch 1 6 node2782 node2799
theorem valid2800 : node2800.valid ![0,5,2,0,1,0,0,0] ![0,10,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2782,valid2799⟩
def node2801 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1532)) (.bad r2947))) (.bad r291)) (.bad r1531))) (.bad r24)) (.bad r1315))) (.branch 7 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r1316)) (.bad r2947))) (.bad r291)) (.bad r1531))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r5851))) (.bad r1532))) (.branch 5 3 (.branch 7 1 .skip (.bad r1316)) (.bad r2947))) (.bad r291)) (.bad r1531)))) (.bad r1315))) (.bad r4039)))
theorem valid2801 : node2801.valid ![1,5,2,0,1,0,0,0] ![5,5,2,0,1,4,3,3]=true := by decide +kernel
def node2802 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r2949))) (.bad r1318)) (.bad r2948))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r2950))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1321))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r2853))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1097)) (.bad r1320)) (.bad r1536))) (.bad r1096)) (.bad r2852))) (.bad r1319)) (.bad r1535)))
theorem valid2802 : node2802.valid ![1,5,2,0,2,0,0,0] ![1,5,2,0,6,3,2,2]=true := by decide +kernel
def node2803 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r2949))) (.bad r1318)) (.bad r2948))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2949))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r294)) (.bad r5852))) (.bad r1534))) (.bad r1318)) (.bad r2948))))
theorem valid2803 : node2803.valid ![2,5,2,0,2,0,0,0] ![5,5,2,0,2,3,2,2]=true := by decide +kernel
def node2804 : Tree := (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r2950))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1321))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r2853))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1097)) (.bad r1320)) (.bad r1536))) (.bad r1096)) (.bad r2852)))
theorem valid2804 : node2804.valid ![2,5,2,0,3,0,0,0] ![2,5,2,0,6,2,2,1]=true := by decide +kernel
def node2805 : Tree := (.branch 4 6 (.branch 7 1 (.branch 0 4 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1320))) (.branch 5 1 (.branch 6 1 .skip (.bad r2853)) (.bad r1536))) (.bad r1096)) (.bad r2852))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r2852)) (.bad r1536)))) (.branch 5 1 (.branch 4 5 .skip (.bad r2853)) (.bad r5856))) (.branch 5 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r1536))) (.bad r7010))) (.bad r7009))) (.bad r5854))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r296)) (.bad r1097)) (.bad r5855))) (.bad r1321)) (.bad r2950))) (.bad r4781))
theorem valid2805 : node2805.valid ![3,5,2,0,3,0,0,0] ![5,5,2,0,6,2,2,1]=true := by decide +kernel
def node2806 : Tree := .branch 0 3 node2804 node2805
theorem valid2806 : node2806.valid ![2,5,2,0,3,0,0,0] ![5,5,2,0,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2804,valid2805⟩
def node2807 : Tree := (.bad r1319)
theorem valid2807 : node2807.valid ![2,5,2,0,3,3,0,0] ![5,5,2,0,6,3,2,1]=true := by decide +kernel
def node2808 : Tree := .branch 5 3 node2806 node2807
theorem valid2808 : node2808.valid ![2,5,2,0,3,0,0,0] ![5,5,2,0,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2806,valid2807⟩
def node2809 : Tree := (.bad r1535)
theorem valid2809 : node2809.valid ![2,5,2,0,3,0,0,2] ![5,5,2,0,6,3,2,2]=true := by decide +kernel
def node2810 : Tree := .branch 7 2 node2808 node2809
theorem valid2810 : node2810.valid ![2,5,2,0,3,0,0,0] ![5,5,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2808,valid2809⟩
def node2811 : Tree := .branch 4 3 node2803 node2810
theorem valid2811 : node2811.valid ![2,5,2,0,2,0,0,0] ![5,5,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2803,valid2810⟩
def node2812 : Tree := .branch 0 2 node2802 node2811
theorem valid2812 : node2812.valid ![1,5,2,0,2,0,0,0] ![5,5,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2802,valid2811⟩
def node2813 : Tree := (.bad r1094)
theorem valid2813 : node2813.valid ![1,5,2,0,2,4,0,0] ![5,5,2,0,6,4,2,2]=true := by decide +kernel
def node2814 : Tree := .branch 5 4 node2812 node2813
theorem valid2814 : node2814.valid ![1,5,2,0,2,0,0,0] ![5,5,2,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2812,valid2813⟩
def node2815 : Tree := (.bad r214)
theorem valid2815 : node2815.valid ![1,5,2,0,2,0,0,3] ![5,5,2,0,6,4,2,3]=true := by decide +kernel
def node2816 : Tree := .branch 7 3 node2814 node2815
theorem valid2816 : node2816.valid ![1,5,2,0,2,0,0,0] ![5,5,2,0,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2814,valid2815⟩
def node2817 : Tree := (.bad r1533)
theorem valid2817 : node2817.valid ![1,5,2,0,2,0,3,0] ![5,5,2,0,6,4,3,3]=true := by decide +kernel
def node2818 : Tree := .branch 6 3 node2816 node2817
theorem valid2818 : node2818.valid ![1,5,2,0,2,0,0,0] ![5,5,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2816,valid2817⟩
def node2819 : Tree := .branch 4 2 node2801 node2818
theorem valid2819 : node2819.valid ![1,5,2,0,1,0,0,0] ![5,5,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2801,valid2818⟩
def node2820 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r1316)) (.bad r1532))) (.bad r1531))) (.bad r1315))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r216))) (.branch 5 2 (.branch 7 1 .skip (.bad r1534)) (.bad r1731))) (.bad r1318)) (.bad r2948))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r1536)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1321)) (.bad r1733))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1095)) (.bad r1320))) (.bad r1704)) (.bad r2950))) (.bad r1319)) (.bad r1535)) (.bad r1732))) (.bad r1533)))
theorem valid2820 : node2820.valid ![1,6,2,0,1,0,0,0] ![1,6,2,0,5,3,3,2]=true := by decide +kernel
def node2821 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1943))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1531)) (.bad r1918)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r1316))) (.bad r1532))) (.bad r1315)) (.bad r1944))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r2104)) (.bad r1943)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1531)) (.bad r1918)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2531))) (.bad r3433))) (.bad r2358))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1532)) (.bad r2359))) (.bad r3342))) (.bad r1944))) (.bad r3341)))
theorem valid2821 : node2821.valid ![1,7,2,0,1,0,0,0] ![1,10,2,0,1,3,3,2]=true := by decide +kernel
def node2822 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1534))) (.branch 6 1 (.branch 7 1 .skip (.bad r1920)) (.bad r1731))) (.bad r1318)) (.bad r1919))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r1536)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1733)) (.bad r3220))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1704)) (.bad r1921)) (.bad r3219))) (.bad r1535)) (.bad r1732)))
theorem valid2822 : node2822.valid ![1,7,2,0,2,0,0,0] ![1,7,2,0,5,2,2,2]=true := by decide +kernel
def node2823 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2532))) (.branch 6 2 (.branch 1 10 .skip (.bad r2534)) (.bad r1919))) (.bad r1731))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2361))) (.branch 1 9 (.branch 6 1 .skip (.bad r1534)) (.bad r3435))) (.bad r1317)) (.bad r1920))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 9 .skip (.bad r2363))) (.branch 4 4 (.branch 1 10 .skip (.bad r2535)) (.bad r2134))) (.branch 4 4 (.branch 7 1 .skip (.bad r1921)) (.bad r2135))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1733)) (.bad r2132)) (.bad r3344))) (.bad r1732)) (.bad r2133))) (.bad r3343))
theorem valid2823 : node2823.valid ![1,8,2,0,2,0,0,0] ![1,10,2,0,5,2,2,2]=true := by decide +kernel
def node2824 : Tree := .branch 1 8 node2822 node2823
theorem valid2824 : node2824.valid ![1,7,2,0,2,0,0,0] ![1,10,2,0,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2822,valid2823⟩
def node2825 : Tree := (.bad r1533)
theorem valid2825 : node2825.valid ![1,7,2,0,2,0,3,0] ![1,10,2,0,5,2,3,2]=true := by decide +kernel
def node2826 : Tree := .branch 6 3 node2824 node2825
theorem valid2826 : node2826.valid ![1,7,2,0,2,0,0,0] ![1,10,2,0,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2824,valid2825⟩
def node2827 : Tree := (.bad r3218)
theorem valid2827 : node2827.valid ![1,7,2,0,2,3,0,0] ![1,10,2,0,5,3,3,2]=true := by decide +kernel
def node2828 : Tree := .branch 5 3 node2826 node2827
theorem valid2828 : node2828.valid ![1,7,2,0,2,0,0,0] ![1,10,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2826,valid2827⟩
def node2829 : Tree := .branch 4 2 node2821 node2828
theorem valid2829 : node2829.valid ![1,7,2,0,1,0,0,0] ![1,10,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2821,valid2828⟩
def node2830 : Tree := .branch 1 7 node2820 node2829
theorem valid2830 : node2830.valid ![1,6,2,0,1,0,0,0] ![1,10,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2820,valid2829⟩
def node2831 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1316))) (.branch 6 1 (.branch 7 1 .skip (.bad r1532)) (.bad r2947))) (.bad r291)) (.bad r1531))) (.bad r1315))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 8 .skip (.bad r3341))) (.bad r1943))) (.bad r3098))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2358))) (.branch 6 2 (.branch 1 9 .skip (.bad r3433)) (.bad r1531))) (.bad r1918))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3342))) (.branch 1 8 (.branch 6 1 .skip (.bad r1316)) (.bad r4243))) (.bad r290)) (.bad r1532))) (.bad r1315)) (.bad r1944))))
theorem valid2831 : node2831.valid ![2,6,2,0,1,0,0,0] ![2,9,2,0,1,3,3,2]=true := by decide +kernel
def node2832 : Tree := (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1943)) (.bad r6067))) (.branch 0 4 (.branch 1 7 (.branch 7 1 .skip (.bad r211)) (.bad r4966)) (.bad r6068)))) (.bad r3098)))
theorem valid2832 : node2832.valid ![3,6,2,0,1,0,0,0] ![5,8,2,0,1,0,3,2]=true := by decide +kernel
def node2833 : Tree := (.branch 6 3 (.branch 0 4 (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1316))) (.branch 6 1 (.branch 7 1 .skip (.bad r1532)) (.bad r2947))) (.bad r291)) (.bad r1531))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1531)) (.bad r1918)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1532)) (.bad r4967))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r4243))) (.branch 5 2 (.branch 7 1 .skip (.bad r3342)) (.bad r5063))) (.bad r4242))) (.bad r1944))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1531)) (.bad r2947)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1532)) (.bad r6070))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1532))) (.branch 5 2 (.branch 7 1 .skip (.bad r4967)) (.bad r6239))) (.bad r6237))) (.branch 1 7 (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r2947))) (.bad r7095))) (.bad r7094)) .skip)) (.bad r6069)) .skip)) (.bad r1315))
theorem valid2833 : node2833.valid ![3,6,2,0,1,1,0,0] ![5,8,2,0,1,3,3,2]=true := by decide +kernel
def node2834 : Tree := .branch 5 1 node2832 node2833
theorem valid2834 : node2834.valid ![3,6,2,0,1,0,0,0] ![5,8,2,0,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2832,valid2833⟩
def node2835 : Tree := .skip
theorem valid2835 : node2835.valid ![3,9,2,0,1,0,0,0] ![5,9,2,0,1,3,3,2]=true := by decide +kernel
def node2836 : Tree := .branch 1 9 node2834 node2835
theorem valid2836 : node2836.valid ![3,6,2,0,1,0,0,0] ![5,9,2,0,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2834,valid2835⟩
def node2837 : Tree := .branch 0 3 node2831 node2836
theorem valid2837 : node2837.valid ![2,6,2,0,1,0,0,0] ![5,9,2,0,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2831,valid2836⟩
def node2838 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2949))) (.branch 5 2 (.branch 7 1 .skip (.bad r1534)) (.bad r1731))) (.bad r1318)) (.bad r2948))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r1536)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1321)) (.bad r1733))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1095)) (.bad r1320))) (.bad r1704)) (.bad r2950))) (.bad r1319)) (.bad r1535)) (.bad r1732)))
theorem valid2838 : node2838.valid ![2,6,2,0,2,0,0,0] ![2,6,2,0,5,3,2,2]=true := by decide +kernel
def node2839 : Tree := (.branch 5 3 (.branch 4 3 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1534))) (.branch 6 1 (.branch 7 1 .skip (.bad r1920)) (.bad r1731))) (.bad r1318)) (.bad r1919))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1919)) (.bad r1731)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1920)) (.bad r4244))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r3435))) (.branch 5 1 (.branch 7 1 .skip (.bad r2361)) (.bad r4322))) (.bad r3434))) (.bad r3343))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 4 5 .skip (.bad r2363))) (.bad r3220))) (.branch 4 4 (.branch 7 1 .skip (.bad r1921)) (.bad r4167))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 8 (.branch 4 5 .skip (.bad r1536)) (.bad r3344))) (.bad r1733)) (.bad r3219))) (.bad r1535)) (.bad r1732)) (.bad r4166))) (.bad r3218))
theorem valid2839 : node2839.valid ![2,7,2,0,2,0,0,0] ![2,9,2,0,5,3,2,2]=true := by decide +kernel
def node2840 : Tree := .branch 1 7 node2838 node2839
theorem valid2840 : node2840.valid ![2,6,2,0,2,0,0,0] ![2,9,2,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2838,valid2839⟩
def node2841 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1534))) (.branch 6 1 (.branch 7 1 .skip (.bad r2949)) (.bad r1731))) (.bad r1318)) (.bad r2948))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1919)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1317)) (.bad r1534))) (.bad r1920))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1920))) (.branch 7 1 (.branch 5 2 .skip (.bad r1731)) (.bad r4244))) (.bad r5064))) (.bad r4968)))
theorem valid2841 : node2841.valid ![3,6,2,0,2,0,0,0] ![3,8,2,0,2,2,2,2]=true := by decide +kernel
def node2842 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2948)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1317)) (.bad r1534))) (.bad r2949))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1731))) (.bad r6242))) (.bad r6241))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2948)) (.bad r1731)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2949)) (.bad r7096))) .skip)) (.bad r6071)) .skip)
theorem valid2842 : node2842.valid ![4,6,2,0,2,0,0,0] ![5,8,2,0,2,2,2,2]=true := by decide +kernel
def node2843 : Tree := .branch 0 4 node2841 node2842
theorem valid2843 : node2843.valid ![3,6,2,0,2,0,0,0] ![5,8,2,0,2,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2841,valid2842⟩
def node2844 : Tree := (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r1536)))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 5 .skip (.bad r4245))) (.bad r4969))) (.bad r4166))) (.branch 1 8 (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6074))) (.bad r6072)) .skip)) (.branch 4 4 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1733)) (.bad r4864))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 (.branch 4 5 .skip (.bad r1704)) (.bad r4167)) (.bad r6073))) (.bad r2950)) (.bad r4863))) (.bad r1535)) (.bad r1732))
theorem valid2844 : node2844.valid ![3,6,2,0,3,0,0,0] ![5,8,2,0,5,2,2,2]=true := by decide +kernel
def node2845 : Tree := .branch 4 3 node2843 node2844
theorem valid2845 : node2845.valid ![3,6,2,0,2,0,0,0] ![5,8,2,0,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2843,valid2844⟩
def node2846 : Tree := (.bad r4862)
theorem valid2846 : node2846.valid ![3,6,2,0,2,3,0,0] ![5,8,2,0,5,3,2,2]=true := by decide +kernel
def node2847 : Tree := .branch 5 3 node2845 node2846
theorem valid2847 : node2847.valid ![3,6,2,0,2,0,0,0] ![5,8,2,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2845,valid2846⟩
def node2848 : Tree := .skip
theorem valid2848 : node2848.valid ![3,9,2,0,2,0,0,0] ![5,9,2,0,5,3,2,2]=true := by decide +kernel
def node2849 : Tree := .branch 1 9 node2847 node2848
theorem valid2849 : node2849.valid ![3,6,2,0,2,0,0,0] ![5,9,2,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2847,valid2848⟩
def node2850 : Tree := .branch 0 3 node2840 node2849
theorem valid2850 : node2850.valid ![2,6,2,0,2,0,0,0] ![5,9,2,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2840,valid2849⟩
def node2851 : Tree := (.bad r1533)
theorem valid2851 : node2851.valid ![2,6,2,0,2,0,3,0] ![5,9,2,0,5,3,3,2]=true := by decide +kernel
def node2852 : Tree := .branch 6 3 node2850 node2851
theorem valid2852 : node2852.valid ![2,6,2,0,2,0,0,0] ![5,9,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2850,valid2851⟩
def node2853 : Tree := .branch 4 2 node2837 node2852
theorem valid2853 : node2853.valid ![2,6,2,0,1,0,0,0] ![5,9,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2837,valid2852⟩
def node2854 : Tree := .skip
theorem valid2854 : node2854.valid ![2,10,2,0,1,0,0,0] ![5,10,2,0,5,3,3,2]=true := by decide +kernel
def node2855 : Tree := .branch 1 10 node2853 node2854
theorem valid2855 : node2855.valid ![2,6,2,0,1,0,0,0] ![5,10,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2853,valid2854⟩
def node2856 : Tree := .branch 0 2 node2830 node2855
theorem valid2856 : node2856.valid ![1,6,2,0,1,0,0,0] ![5,10,2,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2830,valid2855⟩
def node2857 : Tree := (.bad r3099)
theorem valid2857 : node2857.valid ![1,6,2,0,6,0,0,0] ![5,10,2,0,6,3,3,2]=true := by decide +kernel
def node2858 : Tree := .branch 4 6 node2856 node2857
theorem valid2858 : node2858.valid ![1,6,2,0,1,0,0,0] ![5,10,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2856,valid2857⟩
def node2859 : Tree := (.bad r1730)
theorem valid2859 : node2859.valid ![1,6,2,0,1,4,0,0] ![5,10,2,0,6,4,3,2]=true := by decide +kernel
def node2860 : Tree := .branch 5 4 node2858 node2859
theorem valid2860 : node2860.valid ![1,6,2,0,1,0,0,0] ![5,10,2,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2858,valid2859⟩
def node2861 : Tree := (.bad r1729)
theorem valid2861 : node2861.valid ![1,6,2,0,1,0,0,3] ![5,10,2,0,6,4,3,3]=true := by decide +kernel
def node2862 : Tree := .branch 7 3 node2860 node2861
theorem valid2862 : node2862.valid ![1,6,2,0,1,0,0,0] ![5,10,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2860,valid2861⟩
def node2863 : Tree := .branch 1 6 node2819 node2862
theorem valid2863 : node2863.valid ![1,5,2,0,1,0,0,0] ![5,10,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2819,valid2862⟩
def node2864 : Tree := .branch 0 1 node2800 node2863
theorem valid2864 : node2864.valid ![0,5,2,0,1,0,0,0] ![5,10,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2800,valid2863⟩
def node2865 : Tree := (.bad r292)
theorem valid2865 : node2865.valid ![0,5,2,0,1,5,0,0] ![5,10,2,0,6,5,3,3]=true := by decide +kernel
def node2866 : Tree := .branch 5 5 node2864 node2865
theorem valid2866 : node2866.valid ![0,5,2,0,1,0,0,0] ![5,10,2,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2864,valid2865⟩
def node2867 : Tree := (.bad r289)
theorem valid2867 : node2867.valid ![0,5,2,0,1,0,4,0] ![5,10,2,0,6,5,4,3]=true := by decide +kernel
def node2868 : Tree := .branch 6 4 node2866 node2867
theorem valid2868 : node2868.valid ![0,5,2,0,1,0,0,0] ![5,10,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2866,valid2867⟩
def node2869 : Tree := .branch 4 1 node2779 node2868
theorem valid2869 : node2869.valid ![0,5,2,0,0,0,0,0] ![5,10,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2779,valid2868⟩
def node2870 : Tree := .branch 1 5 node2740 node2869
theorem valid2870 : node2870.valid ![0,4,2,0,0,0,0,0] ![5,10,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2740,valid2869⟩
def node2871 : Tree := .branch 1 4 node2713 node2870
theorem valid2871 : node2871.valid ![0,3,2,0,0,0,0,0] ![5,10,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2713,valid2870⟩
def node2872 : Tree := (.bad r1098)
theorem valid2872 : node2872.valid ![0,3,2,0,7,0,0,0] ![5,10,2,0,7,5,4,3]=true := by decide +kernel
def node2873 : Tree := .branch 4 7 node2871 node2872
theorem valid2873 : node2873.valid ![0,3,2,0,0,0,0,0] ![5,10,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2871,valid2872⟩
def node2874 : Tree := .branch 1 3 node2682 node2873
theorem valid2874 : node2874.valid ![0,2,2,0,0,0,0,0] ![5,10,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2682,valid2873⟩
def node2875 : Tree := .branch 1 2 node2651 node2874
theorem valid2875 : node2875.valid ![0,1,2,0,0,0,0,0] ![5,10,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2651,valid2874⟩
def node2876 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid2876 : node2876.valid ![0,1,2,1,0,0,0,0] ![0,1,2,1,0,5,4,3]=true := by decide +kernel
def node2877 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 4 (.branch 7 1 .skip (.bad r72)) (.bad r302))) (.bad r71)) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225)))
theorem valid2877 : node2877.valid ![1,1,2,1,0,0,0,0] ![5,1,2,1,0,5,4,3]=true := by decide +kernel
def node2878 : Tree := .branch 0 1 node2876 node2877
theorem valid2878 : node2878.valid ![0,1,2,1,0,0,0,0] ![5,1,2,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2876,valid2877⟩
def node2879 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r307))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r236))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r311))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r310))) (.bad r234))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid2879 : node2879.valid ![0,1,2,1,1,0,0,0] ![0,1,2,1,6,4,3,2]=true := by decide +kernel

end
end Profile61

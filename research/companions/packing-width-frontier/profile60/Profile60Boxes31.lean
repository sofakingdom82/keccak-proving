import Profile60Boxes30
import Profile60Rows1
import Profile60Rows10
import Profile60Rows14
import Profile60Rows16
import Profile60Rows17
import Profile60Rows19
import Profile60Rows2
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
def node2790 : Tree := (.branch 4 2 (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 3 1 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 2 .skip (.bad r3903))) (.bad r2210))) (.branch 3 1 (.branch 6 1 .skip (.bad r666)) (.bad r2659))) (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r669)) (.bad r3184))) (.bad r1589)) (.bad r2209))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 2 12 .skip (.bad r1592)) (.bad r3185))) (.branch 2 12 (.branch 5 1 .skip (.bad r670)) (.bad r2212))) (.branch 2 12 (.branch 4 1 (.branch 5 1 .skip (.bad r673)) (.bad r1591)) (.bad r2661))) (.bad r2211)) (.bad r2660))) (.bad r2658))
theorem valid2790 : node2790.valid ![3,3,10,0,0,0,0] ![5,3,13,2,2,1,1]=true := by decide +kernel
def node2791 : Tree := .branch 0 3 node2789 node2790
theorem valid2791 : node2791.valid ![2,3,10,0,0,0,0] ![5,3,13,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2789,valid2790⟩
def node2792 : Tree := (.bad r1590)
theorem valid2792 : node2792.valid ![2,3,10,3,0,0,0] ![5,3,13,3,2,1,1]=true := by decide +kernel
def node2793 : Tree := .branch 3 3 node2791 node2792
theorem valid2793 : node2793.valid ![2,3,10,0,0,0,0] ![5,3,13,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2791,valid2792⟩
def node2794 : Tree := (.bad r1588)
theorem valid2794 : node2794.valid ![2,3,10,0,0,2,0] ![5,3,13,3,2,2,1]=true := by decide +kernel
def node2795 : Tree := .branch 5 2 node2793 node2794
theorem valid2795 : node2795.valid ![2,3,10,0,0,0,0] ![5,3,13,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2793,valid2794⟩
def node2796 : Tree := .branch 2 10 node2788 node2795
theorem valid2796 : node2796.valid ![2,3,9,0,0,0,0] ![5,3,13,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2788,valid2795⟩
def node2797 : Tree := (.bad r2205)
theorem valid2797 : node2797.valid ![2,3,9,0,0,0,2] ![5,3,13,3,2,2,2]=true := by decide +kernel
def node2798 : Tree := .branch 6 2 node2796 node2797
theorem valid2798 : node2798.valid ![2,3,9,0,0,0,0] ![5,3,13,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2796,valid2797⟩
def node2799 : Tree := .branch 0 2 node2787 node2798
theorem valid2799 : node2799.valid ![1,3,9,0,0,0,0] ![5,3,13,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2787,valid2798⟩
def node2800 : Tree := (.bad r1593)
theorem valid2800 : node2800.valid ![1,3,14,0,0,0,0] ![5,3,14,3,2,2,2]=true := by decide +kernel
def node2801 : Tree := .branch 2 14 node2799 node2800
theorem valid2801 : node2801.valid ![1,3,9,0,0,0,0] ![5,3,14,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2799,valid2800⟩
def node2802 : Tree := (.bad r1585)
theorem valid2802 : node2802.valid ![1,3,9,0,3,0,0] ![5,3,14,3,3,2,2]=true := by decide +kernel
def node2803 : Tree := .branch 4 3 node2801 node2802
theorem valid2803 : node2803.valid ![1,3,9,0,0,0,0] ![5,3,14,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2801,valid2802⟩
def node2804 : Tree := .branch 0 1 node2784 node2803
theorem valid2804 : node2804.valid ![0,3,9,0,0,0,0] ![5,3,14,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2784,valid2803⟩
def node2805 : Tree := (.bad r665)
theorem valid2805 : node2805.valid ![0,3,9,4,0,0,0] ![5,3,14,4,3,2,2]=true := by decide +kernel
def node2806 : Tree := .branch 3 4 node2804 node2805
theorem valid2806 : node2806.valid ![0,3,9,0,0,0,0] ![5,3,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2804,valid2805⟩
def node2807 : Tree := .branch 2 9 node2781 node2806
theorem valid2807 : node2807.valid ![0,3,8,0,0,0,0] ![5,3,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2781,valid2806⟩
def node2808 : Tree := (.bad r660)
theorem valid2808 : node2808.valid ![0,3,8,5,0,0,0] ![5,3,14,5,3,2,2]=true := by decide +kernel
def node2809 : Tree := .branch 3 5 node2807 node2808
theorem valid2809 : node2809.valid ![0,3,8,0,0,0,0] ![5,3,14,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2807,valid2808⟩
def node2810 : Tree := (.bad r430)
theorem valid2810 : node2810.valid ![0,3,8,0,4,0,0] ![5,3,14,5,4,2,2]=true := by decide +kernel
def node2811 : Tree := .branch 4 4 node2809 node2810
theorem valid2811 : node2811.valid ![0,3,8,0,0,0,0] ![5,3,14,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2809,valid2810⟩
def node2812 : Tree := (.bad r545)
theorem valid2812 : node2812.valid ![0,3,8,0,0,3,0] ![5,3,14,5,4,3,2]=true := by decide +kernel
def node2813 : Tree := .branch 5 3 node2811 node2812
theorem valid2813 : node2813.valid ![0,3,8,0,0,0,0] ![5,3,14,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2811,valid2812⟩
def node2814 : Tree := .branch 2 8 node2774 node2813
theorem valid2814 : node2814.valid ![0,3,7,0,0,0,0] ![5,3,14,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2774,valid2813⟩
def node2815 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r761))) (.bad r652))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r541)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r423))) (.bad r647))) (.bad r422)) (.bad r653))) (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r543))) (.branch 4 2 (.branch 6 1 .skip (.bad r649)) (.bad r767))) (.bad r425)) (.bad r542))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r654)) (.bad r770)))) (.branch 4 1 (.branch 3 4 .skip (.bad r428)) (.bad r769))) (.branch 6 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r537)) (.bad r427))) (.bad r655)) (.bad r544))) (.bad r426)) (.bad r650)) (.bad r768))) (.bad r648)))
theorem valid2815 : node2815.valid ![0,4,7,0,0,0,0] ![0,4,7,4,3,3,2]=true := by decide +kernel
def node2816 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r761))) (.bad r652))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r541)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r423))) (.bad r647))) (.bad r422)) (.bad r653))) (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r649))) (.branch 5 1 (.branch 6 1 .skip (.bad r543)) (.bad r767))) (.bad r425)) (.bad r542))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r654)) (.bad r770)))) (.branch 3 3 (.branch 4 1 .skip (.bad r769)) (.bad r1629))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r655)) (.bad r544)) (.bad r1628))) (.bad r650)) (.bad r768))) (.bad r648)) (.bad r1627)))
theorem valid2816 : node2816.valid ![1,4,7,0,0,0,0] ![1,4,7,4,3,3,2]=true := by decide +kernel
def node2817 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r647))) (.branch 6 1 (.branch 4 3 .skip (.bad r541)) (.bad r2265))) (.bad r653)) (.bad r2266))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3968))) (.bad r2267))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r541)) (.bad r3177))) (.bad r2265))) (.bad r653)) (.bad r2266))))
theorem valid2817 : node2817.valid ![2,4,7,0,0,0,0] ![5,4,7,0,3,2,2]=true := by decide +kernel
def node2818 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r767)))) (.branch 5 1 (.branch 4 2 .skip (.bad r543)) (.bad r2269))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1629))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r2271))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r770)) (.bad r769)) (.bad r1628))) (.bad r768)) (.bad r2270))) (.branch 3 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r3179))) (.branch 5 2 (.branch 0 5 .skip (.bad r3969)) (.bad r542))) (.bad r767))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r543)) (.bad r3180))) (.bad r2269))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 .skip (.bad r3294))) (.branch 3 3 (.branch 0 5 .skip (.bad r3971)) (.bad r1629))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r2271))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r769)) (.bad r1628)) (.bad r2695))) (.bad r768)) (.bad r2270)))) (.bad r1627)) (.bad r2268))
theorem valid2818 : node2818.valid ![2,4,7,1,0,0,0] ![5,4,7,4,3,2,2]=true := by decide +kernel
def node2819 : Tree := .branch 3 1 node2817 node2818
theorem valid2819 : node2819.valid ![2,4,7,0,0,0,0] ![5,4,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2817,valid2818⟩
def node2820 : Tree := (.bad r2264)
theorem valid2820 : node2820.valid ![2,4,7,0,0,3,0] ![5,4,7,4,3,3,2]=true := by decide +kernel
def node2821 : Tree := .branch 5 3 node2819 node2820
theorem valid2821 : node2821.valid ![2,4,7,0,0,0,0] ![5,4,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2819,valid2820⟩
def node2822 : Tree := .branch 0 2 node2816 node2821
theorem valid2822 : node2822.valid ![1,4,7,0,0,0,0] ![5,4,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2816,valid2821⟩
def node2823 : Tree := .branch 0 1 node2815 node2822
theorem valid2823 : node2823.valid ![0,4,7,0,0,0,0] ![5,4,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2815,valid2822⟩
def node2824 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r773))) (.branch 6 1 (.branch 4 3 .skip (.bad r541)) (.bad r546))) (.bad r653)) (.bad r772))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r431)))) (.branch 5 1 (.branch 4 2 .skip (.bad r543)) (.bad r774))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r659))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r776))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r658)) (.bad r777))) (.bad r432)) (.bad r775))) (.bad r657)) (.bad r547)))
theorem valid2824 : node2824.valid ![0,4,8,0,0,0,0] ![0,4,8,4,3,2,2]=true := by decide +kernel
def node2825 : Tree := (.branch 4 3 (.branch 3 4 (.branch 2 10 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r661)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r318)) (.bad r546))) (.bad r436))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r782))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r783))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r664)) (.bad r663)) (.bad r780))) (.bad r662)) (.bad r781))) (.branch 5 2 (.branch 3 3 (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r667)) (.bad r669)))) (.branch 3 1 (.branch 4 1 .skip (.bad r785)) (.bad r787))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r668)) (.bad r666)) (.bad r786))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 12 .skip (.bad r674))) (.branch 2 12 (.branch 6 1 .skip (.bad r332)) (.bad r791))) (.branch 2 12 (.branch 5 1 (.branch 6 1 .skip (.bad r557)) (.bad r670)) (.bad r792))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 13 .skip (.bad r677)) (.bad r672)) (.bad r673)) (.bad r789))) (.bad r671)) (.bad r790))) (.bad r788)) (.bad r784))) (.bad r665)) (.bad r779))
theorem valid2825 : node2825.valid ![0,4,9,0,0,0,0] ![0,4,13,4,3,2,1]=true := by decide +kernel
def node2826 : Tree := (.bad r778)
theorem valid2826 : node2826.valid ![0,4,9,0,0,0,2] ![0,4,13,4,3,2,2]=true := by decide +kernel
def node2827 : Tree := .branch 6 2 node2825 node2826
theorem valid2827 : node2827.valid ![0,4,9,0,0,0,0] ![0,4,13,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2825,valid2826⟩
def node2828 : Tree := .branch 2 9 node2824 node2827
theorem valid2828 : node2828.valid ![0,4,8,0,0,0,0] ![0,4,13,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2824,valid2827⟩
def node2829 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r773))) (.branch 4 2 (.branch 6 1 .skip (.bad r546)) (.bad r1630))) (.bad r653)) (.bad r772))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r775)) (.bad r777)))) (.branch 4 1 (.branch 3 3 .skip (.bad r659)) (.bad r1632))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r431)) (.bad r658))) (.bad r776)) (.bad r774))) (.bad r657)) (.bad r547)) (.bad r1631)))
theorem valid2829 : node2829.valid ![1,4,8,0,0,0,0] ![1,4,8,3,3,2,2]=true := by decide +kernel
def node2830 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r772)) (.bad r1630)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r652)) (.bad r546))) (.bad r773))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r775)) (.bad r777)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1632)) (.bad r2275))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r776)) (.bad r774)) (.bad r2274))) (.bad r1631))) (.branch 3 1 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r3973)) (.bad r772))) (.bad r1630))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r3182))) (.branch 5 1 (.branch 0 5 .skip (.bad r3974)) (.bad r546))) (.bad r652)) (.bad r773))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 3 .skip (.bad r3977))) (.bad r2275))) (.branch 3 2 (.branch 6 1 .skip (.bad r774)) (.bad r2697))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r777)) (.bad r3295))) (.bad r1632)) (.bad r2274))) (.bad r1631)) (.bad r2696)))) (.bad r2273)) (.bad r2272))
theorem valid2830 : node2830.valid ![2,4,8,0,0,0,0] ![5,4,8,3,3,2,2]=true := by decide +kernel
def node2831 : Tree := .branch 0 2 node2829 node2830
theorem valid2831 : node2831.valid ![1,4,8,0,0,0,0] ![5,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2829,valid2830⟩
def node2832 : Tree := (.branch 2 10 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r661)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r1634))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r782))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r783))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r663)) (.bad r780)) (.bad r1635))) (.bad r662)) (.bad r781))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r787))) (.branch 3 1 (.branch 6 1 .skip (.bad r666)) (.bad r1637))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r669)) (.bad r785)) (.bad r786))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 12 .skip (.bad r791))) (.branch 2 12 (.branch 5 1 .skip (.bad r670)) (.bad r792))) (.branch 2 12 (.branch 4 1 (.branch 5 1 .skip (.bad r673)) (.bad r789)) (.bad r1639))) (.bad r790)) (.bad r1638))) (.bad r788)) (.bad r784)) (.bad r1636)))
theorem valid2832 : node2832.valid ![1,4,9,0,0,0,0] ![1,4,13,3,2,2,1]=true := by decide +kernel
def node2833 : Tree := (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r781)) (.bad r1635)))) (.branch 4 1 (.branch 3 2 .skip (.bad r782)) (.bad r2277))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r661)) (.bad r780))) (.bad r783)) (.bad r1634))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.branch 3 1 .skip (.branch 2 12 (.branch 3 2 .skip (.bad r790)) (.bad r1639)))) (.branch 2 11 (.branch 3 1 .skip (.bad r787)) (.bad r1638))) (.branch 2 11 (.branch 3 1 (.branch 6 1 .skip (.bad r666)) (.bad r1637)) (.bad r2280))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.bad r792)) (.bad r785)) (.bad r786)) (.bad r2279))) (.bad r1636)))
theorem valid2833 : node2833.valid ![2,4,9,0,0,0,0] ![2,4,12,2,2,1,1]=true := by decide +kernel
def node2834 : Tree := (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 2 (.branch 3 1 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r3296))) (.branch 4 2 (.branch 0 5 .skip (.bad r3978)) (.bad r781))) (.bad r1635))) (.branch 3 1 (.branch 4 1 .skip (.bad r2277)) (.bad r2699))) (.branch 4 1 (.branch 6 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r783)) (.bad r3297))) (.bad r1634)) (.bad r2698))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 2 11 .skip (.bad r1638)) (.bad r3298))) (.branch 2 11 (.branch 6 1 (.branch 0 5 .skip (.bad r3979)) (.bad r666)) (.bad r2280))) (.branch 2 11 (.branch 5 1 (.branch 6 1 .skip (.bad r785)) (.bad r786)) (.bad r2701))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.branch 0 4 (.branch 2 12 .skip (.bad r1639)) (.bad r3299))) (.bad r787)) (.bad r1637)) (.bad r2279))) (.bad r1636)) (.bad r2700)))
theorem valid2834 : node2834.valid ![3,4,9,0,0,0,0] ![5,4,12,2,2,1,1]=true := by decide +kernel
def node2835 : Tree := .branch 0 3 node2833 node2834
theorem valid2835 : node2835.valid ![2,4,9,0,0,0,0] ![5,4,12,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2833,valid2834⟩
def node2836 : Tree := (.bad r2281)
theorem valid2836 : node2836.valid ![2,4,13,0,0,0,0] ![5,4,13,2,2,1,1]=true := by decide +kernel
def node2837 : Tree := .branch 2 13 node2835 node2836
theorem valid2837 : node2837.valid ![2,4,9,0,0,0,0] ![5,4,13,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2835,valid2836⟩
def node2838 : Tree := (.bad r2278)
theorem valid2838 : node2838.valid ![2,4,9,3,0,0,0] ![5,4,13,3,2,1,1]=true := by decide +kernel
def node2839 : Tree := .branch 3 3 node2837 node2838
theorem valid2839 : node2839.valid ![2,4,9,0,0,0,0] ![5,4,13,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2837,valid2838⟩
def node2840 : Tree := (.bad r2276)
theorem valid2840 : node2840.valid ![2,4,9,0,0,2,0] ![5,4,13,3,2,2,1]=true := by decide +kernel
def node2841 : Tree := .branch 5 2 node2839 node2840
theorem valid2841 : node2841.valid ![2,4,9,0,0,0,0] ![5,4,13,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2839,valid2840⟩
def node2842 : Tree := .branch 0 2 node2832 node2841
theorem valid2842 : node2842.valid ![1,4,9,0,0,0,0] ![5,4,13,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2832,valid2841⟩
def node2843 : Tree := (.bad r779)
theorem valid2843 : node2843.valid ![1,4,9,0,3,0,0] ![5,4,13,3,3,2,1]=true := by decide +kernel
def node2844 : Tree := .branch 4 3 node2842 node2843
theorem valid2844 : node2844.valid ![1,4,9,0,0,0,0] ![5,4,13,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2842,valid2843⟩
def node2845 : Tree := (.bad r778)
theorem valid2845 : node2845.valid ![1,4,9,0,0,0,2] ![5,4,13,3,3,2,2]=true := by decide +kernel
def node2846 : Tree := .branch 6 2 node2844 node2845
theorem valid2846 : node2846.valid ![1,4,9,0,0,0,0] ![5,4,13,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2844,valid2845⟩
def node2847 : Tree := .branch 2 9 node2831 node2846
theorem valid2847 : node2847.valid ![1,4,8,0,0,0,0] ![5,4,13,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2831,valid2846⟩
def node2848 : Tree := (.bad r1633)
theorem valid2848 : node2848.valid ![1,4,8,4,0,0,0] ![5,4,13,4,3,2,2]=true := by decide +kernel
def node2849 : Tree := .branch 3 4 node2847 node2848
theorem valid2849 : node2849.valid ![1,4,8,0,0,0,0] ![5,4,13,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2847,valid2848⟩
def node2850 : Tree := .branch 0 1 node2828 node2849
theorem valid2850 : node2850.valid ![0,4,8,0,0,0,0] ![5,4,13,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2828,valid2849⟩
def node2851 : Tree := (.bad r545)
theorem valid2851 : node2851.valid ![0,4,8,0,0,3,0] ![5,4,13,4,3,3,2]=true := by decide +kernel
def node2852 : Tree := .branch 5 3 node2850 node2851
theorem valid2852 : node2852.valid ![0,4,8,0,0,0,0] ![5,4,13,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2850,valid2851⟩
def node2853 : Tree := .branch 2 8 node2823 node2852
theorem valid2853 : node2853.valid ![0,4,7,0,0,0,0] ![5,4,13,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2823,valid2852⟩
def node2854 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r541)))) (.branch 5 1 (.branch 4 3 .skip (.bad r647)) (.bad r879))) (.bad r653))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r767)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r424)) (.bad r649))) (.bad r543))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r884))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r885))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r770)) (.bad r769)) (.bad r882))) (.bad r768)) (.bad r883))) (.bad r881)) (.bad r880)))
theorem valid2854 : node2854.valid ![0,5,7,0,0,0,0] ![0,5,7,4,3,2,2]=true := by decide +kernel
def node2855 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r546))) (.branch 5 1 (.branch 6 1 .skip (.bad r773)) (.bad r886))) (.bad r653)) (.bad r772))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r775)) (.bad r777)))) (.branch 3 2 (.branch 4 1 .skip (.bad r889)) (.bad r891))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r776)) (.bad r774)) (.bad r890))) (.bad r547)) (.bad r888)))
theorem valid2855 : node2855.valid ![0,5,8,0,0,0,0] ![0,5,8,3,2,2,2]=true := by decide +kernel
def node2856 : Tree := (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 2 10 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r781)) (.bad r896)))) (.branch 4 1 (.branch 3 2 .skip (.bad r782)) (.bad r895))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r661)) (.bad r780))) (.bad r783)) (.bad r893))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.branch 3 1 .skip (.branch 2 12 (.branch 3 2 .skip (.bad r790)) (.bad r903)))) (.branch 2 11 (.branch 3 1 .skip (.bad r787)) (.bad r901))) (.branch 2 11 (.branch 3 1 (.branch 6 1 .skip (.bad r666)) (.bad r899)) (.bad r902))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.bad r792)) (.bad r785)) (.bad r786)) (.bad r900))) (.bad r898))) (.bad r897)) (.bad r778)) (.bad r894))
theorem valid2856 : node2856.valid ![0,5,9,0,0,0,0] ![0,5,12,3,2,2,2]=true := by decide +kernel
def node2857 : Tree := .branch 2 9 node2855 node2856
theorem valid2857 : node2857.valid ![0,5,8,0,0,0,0] ![0,5,12,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2855,valid2856⟩
def node2858 : Tree := (.bad r892)
theorem valid2858 : node2858.valid ![0,5,8,4,0,0,0] ![0,5,12,4,2,2,2]=true := by decide +kernel
def node2859 : Tree := .branch 3 4 node2857 node2858
theorem valid2859 : node2859.valid ![0,5,8,0,0,0,0] ![0,5,12,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2857,valid2858⟩
def node2860 : Tree := (.bad r887)
theorem valid2860 : node2860.valid ![0,5,8,0,3,0,0] ![0,5,12,4,3,2,2]=true := by decide +kernel
def node2861 : Tree := .branch 4 3 node2859 node2860
theorem valid2861 : node2861.valid ![0,5,8,0,0,0,0] ![0,5,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2859,valid2860⟩
def node2862 : Tree := .branch 2 8 node2854 node2861
theorem valid2862 : node2862.valid ![0,5,7,0,0,0,0] ![0,5,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2854,valid2861⟩
def node2863 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 6 1 .skip (.bad r879)) (.bad r1009))) (.bad r653)) (.bad r1007))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r883)) (.bad r1013)))) (.branch 4 1 (.branch 3 3 .skip (.bad r884)) (.bad r1012))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r767)) (.bad r882))) (.bad r885)) (.bad r1010))) (.bad r881)) (.bad r880)) (.bad r1011)))
theorem valid2863 : node2863.valid ![0,6,7,0,0,0,0] ![0,6,7,3,3,2,2]=true := by decide +kernel
def node2864 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1007)) (.bad r1009)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r652)) (.bad r879))) (.bad r1008))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1123))) (.branch 3 2 (.branch 6 1 .skip (.bad r1010)) (.bad r1124))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r1013)) (.bad r1012)) (.bad r1121))) (.bad r1011)) (.bad r1122))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1122)) (.bad r1251)))) (.branch 4 2 (.branch 3 1 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 2 .skip (.bad r1451))) (.bad r1361))) (.bad r1359))) (.branch 3 1 (.branch 4 1 .skip (.bad r1248)) (.bad r1250))) (.branch 4 1 (.branch 6 1 (.branch 3 1 .skip (.branch 1 9 (.branch 3 2 .skip (.bad r1124)) (.bad r1360))) (.bad r1246)) (.bad r1249))) (.bad r1252)) (.bad r1247))) (.bad r1120)) (.bad r1119))
theorem valid2864 : node2864.valid ![0,7,7,0,0,0,0] ![0,10,7,3,3,2,2]=true := by decide +kernel
def node2865 : Tree := .branch 1 7 node2863 node2864
theorem valid2865 : node2865.valid ![0,6,7,0,0,0,0] ![0,10,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2863,valid2864⟩
def node2866 : Tree := (.branch 2 9 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r772)) (.bad r886)))) (.branch 5 1 (.branch 4 2 .skip (.bad r773)) (.bad r1016))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r891))) (.branch 3 2 (.branch 6 1 .skip (.bad r774)) (.bad r1018))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r889)) (.bad r890)) (.bad r1019))) (.bad r888)) (.bad r1017))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r1022))) (.branch 3 1 (.branch 6 1 .skip (.bad r893)) (.bad r1023))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r896)) (.bad r895)) (.bad r1020))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 11 .skip (.bad r902))) (.branch 2 11 (.branch 5 1 .skip (.bad r786)) (.bad r1026))) (.branch 2 11 (.branch 4 1 (.branch 5 1 .skip (.bad r899)) (.bad r900)) (.bad r1027))) (.bad r1025)) (.bad r1024))) (.bad r897)) (.bad r894)) (.bad r1021)))
theorem valid2866 : node2866.valid ![0,6,8,0,0,0,0] ![0,6,12,3,2,2,1]=true := by decide +kernel
def node2867 : Tree := (.branch 1 8 (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1017)) (.bad r1019)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1126)) (.bad r1128))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r1018)) (.bad r1016)) (.bad r1127))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 10 .skip (.bad r1024))) (.branch 2 10 (.branch 6 1 .skip (.bad r893)) (.bad r1132))) (.branch 2 10 (.branch 5 1 (.branch 6 1 .skip (.bad r895)) (.bad r1020)) (.bad r1133))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.bad r1027)) (.bad r1022)) (.bad r1023)) (.bad r1130))) (.bad r1021)) (.bad r1131))) (.branch 3 2 (.branch 4 2 (.branch 2 11 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 2 10 .skip (.bad r1365))) (.branch 1 9 (.branch 2 9 .skip (.bad r1257)) (.bad r1362))) (.branch 1 9 (.branch 2 9 (.branch 6 1 .skip (.bad r1016)) (.bad r1258)) (.bad r1363))) (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.bad r1452)) (.bad r1126)) (.bad r1127)) (.bad r1259))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 (.branch 2 9 .skip (.branch 1 9 (.branch 2 10 .skip (.bad r1260)) (.bad r1364))) (.bad r1453)) (.bad r1128)) (.bad r1254)) (.bad r1255))) (.bad r1261)) (.bad r1253)) (.bad r1256)))
theorem valid2867 : node2867.valid ![0,7,8,0,0,0,0] ![0,10,11,2,2,1,1]=true := by decide +kernel
def node2868 : Tree := (.bad r1134)
theorem valid2868 : node2868.valid ![0,7,12,0,0,0,0] ![0,10,12,2,2,1,1]=true := by decide +kernel
def node2869 : Tree := .branch 2 12 node2867 node2868
theorem valid2869 : node2869.valid ![0,7,8,0,0,0,0] ![0,10,12,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2867,valid2868⟩
def node2870 : Tree := (.bad r1129)
theorem valid2870 : node2870.valid ![0,7,8,3,0,0,0] ![0,10,12,3,2,1,1]=true := by decide +kernel
def node2871 : Tree := .branch 3 3 node2869 node2870
theorem valid2871 : node2871.valid ![0,7,8,0,0,0,0] ![0,10,12,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2869,valid2870⟩
def node2872 : Tree := (.bad r1125)
theorem valid2872 : node2872.valid ![0,7,8,0,0,2,0] ![0,10,12,3,2,2,1]=true := by decide +kernel
def node2873 : Tree := .branch 5 2 node2871 node2872
theorem valid2873 : node2873.valid ![0,7,8,0,0,0,0] ![0,10,12,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2871,valid2872⟩
def node2874 : Tree := .branch 1 7 node2866 node2873
theorem valid2874 : node2874.valid ![0,6,8,0,0,0,0] ![0,10,12,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2866,valid2873⟩
def node2875 : Tree := (.bad r887)
theorem valid2875 : node2875.valid ![0,6,8,0,3,0,0] ![0,10,12,3,3,2,1]=true := by decide +kernel
def node2876 : Tree := .branch 4 3 node2874 node2875
theorem valid2876 : node2876.valid ![0,6,8,0,0,0,0] ![0,10,12,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2874,valid2875⟩
def node2877 : Tree := (.bad r1015)
theorem valid2877 : node2877.valid ![0,6,8,0,0,0,2] ![0,10,12,3,3,2,2]=true := by decide +kernel
def node2878 : Tree := .branch 6 2 node2876 node2877
theorem valid2878 : node2878.valid ![0,6,8,0,0,0,0] ![0,10,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2876,valid2877⟩
def node2879 : Tree := .branch 2 8 node2865 node2878
theorem valid2879 : node2879.valid ![0,6,7,0,0,0,0] ![0,10,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2865,valid2878⟩

end
end Profile60

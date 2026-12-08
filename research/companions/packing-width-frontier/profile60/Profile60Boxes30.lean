import Profile60Boxes29
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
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
def node2700 : Tree := .branch 3 5 node2698 node2699
theorem valid2700 : node2700.valid ![0,6,6,0,0,0,0] ![0,10,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2698,valid2699⟩
def node2701 : Tree := (.bad r998)
theorem valid2701 : node2701.valid ![0,6,6,0,4,0,0] ![0,10,6,5,4,2,2]=true := by decide +kernel
def node2702 : Tree := .branch 4 4 node2700 node2701
theorem valid2702 : node2702.valid ![0,6,6,0,0,0,0] ![0,10,6,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2700,valid2701⟩
def node2703 : Tree := (.bad r995)
theorem valid2703 : node2703.valid ![0,6,6,0,0,3,0] ![0,10,6,5,4,3,2]=true := by decide +kernel
def node2704 : Tree := .branch 5 3 node2702 node2703
theorem valid2704 : node2704.valid ![0,6,6,0,0,0,0] ![0,10,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2702,valid2703⟩
def node2705 : Tree := .branch 1 6 node2693 node2704
theorem valid2705 : node2705.valid ![0,5,6,0,0,0,0] ![0,10,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2693,valid2704⟩
def node2706 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r761))) (.bad r1695))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r871)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r533)) (.bad r755))) (.bad r647))) (.bad r754)) (.bad r1696))) (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r649))) (.branch 5 1 (.branch 6 1 .skip (.bad r873)) (.bad r1698))) (.bad r757)) (.bad r872))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r875)) (.bad r877)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1701)) (.bad r1703))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r876)) (.bad r874)) (.bad r1702))) (.bad r650)) (.bad r1700))) (.bad r648)) (.bad r1699)))
theorem valid2706 : node2706.valid ![1,5,6,0,0,0,0] ![1,5,6,4,3,3,2]=true := by decide +kernel
def node2707 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r1695)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r871)))) (.branch 5 1 (.branch 4 3 .skip (.bad r647)) (.bad r2313))) (.bad r1696))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r1695)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2739))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r871)) (.bad r3406))) (.bad r2313))) (.bad r1696)) (.bad r2738))))
theorem valid2707 : node2707.valid ![2,5,6,0,0,0,0] ![5,5,6,0,3,2,2]=true := by decide +kernel
def node2708 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r872)) (.bad r1698)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r756)) (.bad r649))) (.bad r873))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1703))) (.branch 3 3 (.branch 6 1 .skip (.bad r874)) (.bad r2316))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r877)) (.bad r1701)) (.bad r1702))) (.bad r1700)) (.bad r2315))) (.branch 3 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r872)) (.bad r3407))) (.bad r1698))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r873)) (.bad r3408))) (.bad r2740))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 4 .skip (.bad r4027))) (.bad r1703))) (.branch 3 3 (.branch 6 1 .skip (.bad r874)) (.bad r2316))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r877)) (.bad r3409))) (.bad r1701)) (.bad r1702))) (.bad r1700)) (.bad r2315)))) (.bad r1699)) (.bad r2314))
theorem valid2708 : node2708.valid ![2,5,6,1,0,0,0] ![5,5,6,4,3,2,2]=true := by decide +kernel
def node2709 : Tree := .branch 3 1 node2707 node2708
theorem valid2709 : node2709.valid ![2,5,6,0,0,0,0] ![5,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2707,valid2708⟩
def node2710 : Tree := (.bad r2312)
theorem valid2710 : node2710.valid ![2,5,6,0,0,3,0] ![5,5,6,4,3,3,2]=true := by decide +kernel
def node2711 : Tree := .branch 5 3 node2709 node2710
theorem valid2711 : node2711.valid ![2,5,6,0,0,0,0] ![5,5,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2709,valid2710⟩
def node2712 : Tree := .branch 0 2 node2706 node2711
theorem valid2712 : node2712.valid ![1,5,6,0,0,0,0] ![5,5,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2706,valid2711⟩
def node2713 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r647))) (.branch 6 1 (.branch 4 3 .skip (.bad r871)) (.bad r997))) (.bad r996)) (.bad r1776))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r872)) (.bad r1000)))) (.branch 5 1 (.branch 4 2 .skip (.bad r873)) (.bad r1778))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1005))) (.branch 3 3 (.branch 6 1 .skip (.bad r874)) (.bad r1780))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1003)) (.bad r1004)) (.bad r1781))) (.bad r1002)) (.bad r1779))) (.bad r1001)) (.bad r999)))
theorem valid2713 : node2713.valid ![1,6,6,0,0,0,0] ![1,6,6,4,3,2,2]=true := by decide +kernel
def node2714 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r997))) (.branch 5 1 (.branch 6 1 .skip (.bad r1114)) (.bad r1852))) (.bad r996)) (.bad r1113))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1116)) (.bad r1118)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1855)) (.bad r1857))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r1117)) (.bad r1115)) (.bad r1856))) (.bad r999)) (.bad r1854)))
theorem valid2714 : node2714.valid ![1,7,6,0,0,0,0] ![1,7,6,3,2,2,2]=true := by decide +kernel
def node2715 : Tree := (.branch 6 2 (.branch 3 1 (.branch 6 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1113)) (.bad r1237)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1447))) (.bad r1961))) (.bad r1355))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1114)) (.bad r1356))) (.bad r1913))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 1 9 .skip (.bad r1358))) (.branch 1 9 (.branch 3 2 .skip (.bad r1243)) (.bad r1962))) (.branch 3 2 (.branch 6 1 (.branch 1 10 .skip (.bad r1449)) (.bad r1115)) (.bad r1244))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r1240)) (.bad r1241)) (.bad r1914))) (.bad r1239)) (.bad r1242))) (.bad r1236))
theorem valid2715 : node2715.valid ![1,8,6,0,0,0,0] ![1,10,6,3,2,2,2]=true := by decide +kernel
def node2716 : Tree := .branch 1 8 node2714 node2715
theorem valid2716 : node2716.valid ![1,7,6,0,0,0,0] ![1,10,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2714,valid2715⟩
def node2717 : Tree := (.bad r1858)
theorem valid2717 : node2717.valid ![1,7,6,4,0,0,0] ![1,10,6,4,2,2,2]=true := by decide +kernel
def node2718 : Tree := .branch 3 4 node2716 node2717
theorem valid2718 : node2718.valid ![1,7,6,0,0,0,0] ![1,10,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2716,valid2717⟩
def node2719 : Tree := (.bad r1853)
theorem valid2719 : node2719.valid ![1,7,6,0,3,0,0] ![1,10,6,4,3,2,2]=true := by decide +kernel
def node2720 : Tree := .branch 4 3 node2718 node2719
theorem valid2720 : node2720.valid ![1,7,6,0,0,0,0] ![1,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2718,valid2719⟩
def node2721 : Tree := .branch 1 7 node2713 node2720
theorem valid2721 : node2721.valid ![1,6,6,0,0,0,0] ![1,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2713,valid2720⟩
def node2722 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1777))) (.branch 4 2 (.branch 6 1 .skip (.bad r997)) (.bad r2354))) (.bad r996)) (.bad r1776))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1355))) (.branch 5 2 (.branch 1 9 .skip (.bad r1961)) (.bad r1113))) (.bad r1852))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r1913))) (.branch 1 8 (.branch 5 1 .skip (.bad r997)) (.bad r2441))) (.bad r994)) (.bad r1114))) (.bad r1853)) (.bad r2394)))
theorem valid2722 : node2722.valid ![2,6,6,0,0,0,0] ![2,9,6,0,3,2,2]=true := by decide +kernel
def node2723 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r997))) (.branch 5 1 (.branch 6 1 .skip (.bad r1777)) (.bad r2354))) (.bad r996)) (.bad r1776))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1113)) (.bad r1852)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1114)) (.bad r2848))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2441))) (.branch 4 1 (.branch 6 1 .skip (.bad r1913)) (.bad r2897))) (.bad r2440))) (.bad r2394)))
theorem valid2723 : node2723.valid ![3,6,6,0,0,0,0] ![3,8,6,0,2,2,2]=true := by decide +kernel
def node2724 : Tree := (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1776)) (.bad r2354)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r994)) (.bad r997))) (.bad r1777))) (.branch 5 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r1114))) (.branch 6 1 (.branch 4 2 .skip (.bad r1852)) (.bad r2848))) (.bad r3590))) (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1776)) (.bad r2354)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1777)) (.bad r4070))) .skip)) (.bad r3509)) .skip)
theorem valid2724 : node2724.valid ![4,6,6,0,0,0,0] ![5,8,6,0,2,2,2]=true := by decide +kernel
def node2725 : Tree := .branch 0 4 node2723 node2724
theorem valid2725 : node2725.valid ![3,6,6,0,0,0,0] ![5,8,6,0,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2723,valid2724⟩
def node2726 : Tree := (.bad r2790)
theorem valid2726 : node2726.valid ![3,6,6,0,3,0,0] ![5,8,6,0,3,2,2]=true := by decide +kernel
def node2727 : Tree := .branch 4 3 node2725 node2726
theorem valid2727 : node2727.valid ![3,6,6,0,0,0,0] ![5,8,6,0,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2725,valid2726⟩
def node2728 : Tree := .skip
theorem valid2728 : node2728.valid ![3,9,6,0,0,0,0] ![5,9,6,0,3,2,2]=true := by decide +kernel
def node2729 : Tree := .branch 1 9 node2727 node2728
theorem valid2729 : node2729.valid ![3,6,6,0,0,0,0] ![5,9,6,0,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2727,valid2728⟩
def node2730 : Tree := .branch 0 3 node2722 node2729
theorem valid2730 : node2730.valid ![2,6,6,0,0,0,0] ![5,9,6,0,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2722,valid2729⟩
def node2731 : Tree := (.branch 1 7 (.branch 3 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r873))) (.branch 6 1 (.branch 4 2 .skip (.bad r1000)) (.bad r1778))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1005))) (.branch 3 3 (.branch 6 1 .skip (.bad r874)) (.bad r1780))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1003)) (.bad r1004)) (.bad r1781))) (.bad r1779))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 1 8 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1116)) (.bad r1118)))) (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1242)) (.bad r1914))) (.bad r2442))) (.branch 3 2 (.branch 4 1 (.branch 1 9 .skip (.bad r1962)) (.bad r1855)) (.bad r1857))) (.branch 4 1 (.branch 6 1 (.branch 1 9 (.branch 3 2 .skip (.branch 1 8 (.branch 3 3 .skip (.bad r1117)) (.bad r1244))) (.bad r2484)) (.bad r1115)) (.bad r1856))) (.bad r1858)))
theorem valid2731 : node2731.valid ![2,6,6,1,0,0,0] ![2,9,6,4,2,1,1]=true := by decide +kernel
def node2732 : Tree := (.branch 1 9 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1779)) (.bad r1781)))) (.branch 4 2 (.branch 3 2 .skip (.branch 1 8 (.branch 3 3 .skip (.branch 4 1 .skip (.bad r1118))) (.branch 3 3 (.branch 4 1 .skip (.bad r1914)) (.bad r2442)))) (.bad r2849))) (.branch 1 8 (.branch 4 2 (.branch 3 2 .skip (.branch 0 5 (.branch 4 1 .skip (.branch 1 7 (.branch 3 3 .skip (.bad r1781)) (.bad r3592))) (.branch 1 7 (.branch 4 1 .skip (.bad r4071)) .skip))) (.bad r3510)) .skip)) (.branch 3 2 (.branch 4 1 (.branch 1 8 .skip (.bad r2898)) (.bad r2356)) (.bad r2792))) (.branch 4 1 (.branch 6 1 (.branch 3 3 (.branch 3 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2850)) (.bad r3511))) (.bad r1780)) (.bad r1778)) (.bad r2791))) (.bad r2793)) .skip)
theorem valid2732 : node2732.valid ![3,6,6,1,0,0,0] ![5,9,6,4,2,1,1]=true := by decide +kernel
def node2733 : Tree := .branch 0 3 node2731 node2732
theorem valid2733 : node2733.valid ![2,6,6,1,0,0,0] ![5,9,6,4,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2731,valid2732⟩
def node2734 : Tree := (.bad r1001)
theorem valid2734 : node2734.valid ![2,6,6,1,3,0,0] ![5,9,6,4,3,1,1]=true := by decide +kernel
def node2735 : Tree := .branch 4 3 node2733 node2734
theorem valid2735 : node2735.valid ![2,6,6,1,0,0,0] ![5,9,6,4,3,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2733,valid2734⟩
def node2736 : Tree := (.bad r999)
theorem valid2736 : node2736.valid ![2,6,6,1,0,0,2] ![5,9,6,4,3,1,2]=true := by decide +kernel
def node2737 : Tree := .branch 6 2 node2735 node2736
theorem valid2737 : node2737.valid ![2,6,6,1,0,0,0] ![5,9,6,4,3,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2735,valid2736⟩
def node2738 : Tree := (.bad r2355)
theorem valid2738 : node2738.valid ![2,6,6,1,0,2,0] ![5,9,6,4,3,2,2]=true := by decide +kernel
def node2739 : Tree := .branch 5 2 node2737 node2738
theorem valid2739 : node2739.valid ![2,6,6,1,0,0,0] ![5,9,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2737,valid2738⟩
def node2740 : Tree := .branch 3 1 node2730 node2739
theorem valid2740 : node2740.valid ![2,6,6,0,0,0,0] ![5,9,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2730,valid2739⟩
def node2741 : Tree := .skip
theorem valid2741 : node2741.valid ![2,10,6,0,0,0,0] ![5,10,6,4,3,2,2]=true := by decide +kernel
def node2742 : Tree := .branch 1 10 node2740 node2741
theorem valid2742 : node2742.valid ![2,6,6,0,0,0,0] ![5,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2740,valid2741⟩
def node2743 : Tree := .branch 0 2 node2721 node2742
theorem valid2743 : node2743.valid ![1,6,6,0,0,0,0] ![5,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2721,valid2742⟩
def node2744 : Tree := (.bad r995)
theorem valid2744 : node2744.valid ![1,6,6,0,0,3,0] ![5,10,6,4,3,3,2]=true := by decide +kernel
def node2745 : Tree := .branch 5 3 node2743 node2744
theorem valid2745 : node2745.valid ![1,6,6,0,0,0,0] ![5,10,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2743,valid2744⟩
def node2746 : Tree := .branch 1 6 node2712 node2745
theorem valid2746 : node2746.valid ![1,5,6,0,0,0,0] ![5,10,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2712,valid2745⟩
def node2747 : Tree := (.bad r1704)
theorem valid2747 : node2747.valid ![1,5,6,5,0,0,0] ![5,10,6,5,3,3,2]=true := by decide +kernel
def node2748 : Tree := .branch 3 5 node2746 node2747
theorem valid2748 : node2748.valid ![1,5,6,0,0,0,0] ![5,10,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2746,valid2747⟩
def node2749 : Tree := (.bad r1697)
theorem valid2749 : node2749.valid ![1,5,6,0,4,0,0] ![5,10,6,5,4,3,2]=true := by decide +kernel
def node2750 : Tree := .branch 4 4 node2748 node2749
theorem valid2750 : node2750.valid ![1,5,6,0,0,0,0] ![5,10,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2748,valid2749⟩
def node2751 : Tree := .branch 0 1 node2705 node2750
theorem valid2751 : node2751.valid ![0,5,6,0,0,0,0] ![5,10,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2705,valid2750⟩
def node2752 : Tree := (.bad r864)
theorem valid2752 : node2752.valid ![0,5,6,0,0,0,3] ![5,10,6,5,4,3,3]=true := by decide +kernel
def node2753 : Tree := .branch 6 3 node2751 node2752
theorem valid2753 : node2753.valid ![0,5,6,0,0,0,0] ![5,10,6,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2751,valid2752⟩
def node2754 : Tree := .branch 1 5 node2690 node2753
theorem valid2754 : node2754.valid ![0,4,6,0,0,0,0] ![5,10,6,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2690,valid2753⟩
def node2755 : Tree := (.bad r765)
theorem valid2755 : node2755.valid ![0,4,6,6,0,0,0] ![5,10,6,6,4,3,3]=true := by decide +kernel
def node2756 : Tree := .branch 3 6 node2754 node2755
theorem valid2756 : node2756.valid ![0,4,6,0,0,0,0] ![5,10,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2754,valid2755⟩
def node2757 : Tree := .branch 1 4 node2671 node2756
theorem valid2757 : node2757.valid ![0,3,6,0,0,0,0] ![5,10,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2671,valid2756⟩
def node2758 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r652))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r647))) (.branch 4 3 (.branch 6 1 .skip (.bad r423)) (.bad r541))) (.bad r646))) (.bad r422)) (.bad r653))) (.branch 5 3 (.branch 4 4 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r294))) (.branch 6 1 (.branch 4 3 .skip (.bad r295)) (.bad r649))) (.bad r425)) (.bad r542))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r537)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r544))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r655))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r302)) (.bad r539)) (.bad r427))) (.bad r538)) (.bad r654))) (.bad r426)) (.bad r650))) (.bad r536)) (.bad r648)))
theorem valid2758 : node2758.valid ![0,3,7,0,0,0,0] ![0,3,7,5,4,3,2]=true := by decide +kernel
def node2759 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r652))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r647))) (.branch 4 3 (.branch 6 1 .skip (.bad r423)) (.bad r541))) (.bad r646))) (.bad r422)) (.bad r653))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1540))) (.bad r652))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r541)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r423))) (.bad r647))) (.bad r422)) (.bad r653))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1540)) (.bad r652)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r646)) (.bad r3175))) (.bad r541))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r647)) (.bad r3176))) (.bad r2654))) (.bad r653))) (.bad r2653))) (.bad r2190)))
theorem valid2759 : node2759.valid ![1,3,7,0,0,0,0] ![5,3,7,0,4,3,2]=true := by decide +kernel
def node2760 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r543))) (.branch 6 1 (.branch 4 3 .skip (.bad r295)) (.bad r649))) (.bad r425)) (.bad r542))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r537)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r544))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r655))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r539)) (.bad r427)) (.bad r1582))) (.bad r538)) (.bad r654))) (.bad r426)) (.bad r650)))
theorem valid2760 : node2760.valid ![1,3,7,1,0,0,0] ![1,3,7,5,3,2,2]=true := by decide +kernel
def node2761 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r649))) (.branch 5 1 (.branch 6 1 .skip (.bad r543)) (.bad r2191))) (.bad r425)) (.bad r542))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r654)) (.bad r1582)))) (.branch 3 3 (.branch 4 1 .skip (.bad r2194)) (.bad r2196))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r655)) (.bad r544)) (.bad r2195))) (.bad r650)) (.bad r2193)))
theorem valid2761 : node2761.valid ![2,3,7,1,0,0,0] ![2,3,7,4,2,2,2]=true := by decide +kernel
def node2762 : Tree := (.branch 6 2 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r2191)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r424)) (.bad r649)) (.bad r3178))) (.bad r543))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 4 (.branch 3 3 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r3073))) (.branch 4 2 (.branch 0 5 .skip (.bad r3898)) (.bad r654))) (.bad r1582))) (.branch 3 3 (.branch 4 1 .skip (.bad r2194)) (.bad r2196))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r655)) (.bad r3074))) (.bad r544)) (.bad r2195))) (.bad r2193))) (.bad r2655))
theorem valid2762 : node2762.valid ![3,3,7,1,0,0,0] ![5,3,7,4,2,2,2]=true := by decide +kernel
def node2763 : Tree := .branch 0 3 node2761 node2762
theorem valid2763 : node2763.valid ![2,3,7,1,0,0,0] ![5,3,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2761,valid2762⟩
def node2764 : Tree := (.bad r2197)
theorem valid2764 : node2764.valid ![2,3,7,5,0,0,0] ![5,3,7,5,2,2,2]=true := by decide +kernel
def node2765 : Tree := .branch 3 5 node2763 node2764
theorem valid2765 : node2765.valid ![2,3,7,1,0,0,0] ![5,3,7,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2763,valid2764⟩
def node2766 : Tree := (.bad r2192)
theorem valid2766 : node2766.valid ![2,3,7,1,3,0,0] ![5,3,7,5,3,2,2]=true := by decide +kernel
def node2767 : Tree := .branch 4 3 node2765 node2766
theorem valid2767 : node2767.valid ![2,3,7,1,0,0,0] ![5,3,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2765,valid2766⟩
def node2768 : Tree := .branch 0 2 node2760 node2767
theorem valid2768 : node2768.valid ![1,3,7,1,0,0,0] ![5,3,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2760,valid2767⟩
def node2769 : Tree := (.bad r536)
theorem valid2769 : node2769.valid ![1,3,7,1,4,0,0] ![5,3,7,5,4,2,2]=true := by decide +kernel
def node2770 : Tree := .branch 4 4 node2768 node2769
theorem valid2770 : node2770.valid ![1,3,7,1,0,0,0] ![5,3,7,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2768,valid2769⟩
def node2771 : Tree := (.bad r648)
theorem valid2771 : node2771.valid ![1,3,7,1,0,3,0] ![5,3,7,5,4,3,2]=true := by decide +kernel
def node2772 : Tree := .branch 5 3 node2770 node2771
theorem valid2772 : node2772.valid ![1,3,7,1,0,0,0] ![5,3,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2770,valid2771⟩
def node2773 : Tree := .branch 3 1 node2759 node2772
theorem valid2773 : node2773.valid ![1,3,7,0,0,0,0] ![5,3,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2759,valid2772⟩
def node2774 : Tree := .branch 0 1 node2758 node2773
theorem valid2774 : node2774.valid ![0,3,7,0,0,0,0] ![5,3,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2758,valid2773⟩
def node2775 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r541)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r546))) (.bad r653))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r431)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r309)) (.bad r312))) (.bad r543))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r548)))) (.branch 3 3 (.branch 4 1 .skip (.bad r433)) (.bad r659))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r315)) (.bad r544)) (.bad r658))) (.bad r432))) (.bad r657)) (.bad r547)))
theorem valid2775 : node2775.valid ![0,3,8,0,0,0,0] ![0,3,8,4,3,2,2]=true := by decide +kernel
def node2776 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r541)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r546))) (.bad r653))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r431)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r309)) (.bad r312))) (.bad r543))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r659))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r1584))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r548)) (.bad r433)) (.bad r658))) (.bad r432)) (.bad r1583))) (.bad r657)) (.bad r547)))
theorem valid2776 : node2776.valid ![1,3,8,0,0,0,0] ![1,3,8,4,3,2,2]=true := by decide +kernel
def node2777 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2199))) (.branch 4 2 (.branch 6 1 .skip (.bad r546)) (.bad r2200))) (.bad r653)) (.bad r2198))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r429)) (.bad r3181))) (.bad r652))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r3075))) (.bad r2199))) (.branch 4 2 (.branch 6 1 .skip (.bad r546)) (.bad r2200))) (.bad r653)) (.bad r2198))))
theorem valid2777 : node2777.valid ![2,3,8,0,0,0,0] ![5,3,8,0,3,2,2]=true := by decide +kernel
def node2778 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r543))) (.branch 6 1 (.branch 4 2 .skip (.bad r431)) (.bad r2201))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r659))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r1584))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r658)) (.bad r2204))) (.bad r1583))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.branch 3 2 (.branch 0 5 .skip (.bad r3899)) (.bad r1583))) (.bad r2204))) (.branch 4 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r659)) (.bad r3077))) (.bad r2203))) (.branch 6 1 (.branch 3 3 (.branch 4 2 (.branch 3 2 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r3076))) (.branch 4 1 (.branch 0 5 .skip (.bad r3900)) (.bad r658))) (.bad r431)) (.bad r1584)) (.bad r2201))) (.bad r2656))) (.bad r657)) (.bad r547)) (.bad r2202))
theorem valid2778 : node2778.valid ![2,3,8,1,0,0,0] ![5,3,8,4,3,2,2]=true := by decide +kernel
def node2779 : Tree := .branch 3 1 node2777 node2778
theorem valid2779 : node2779.valid ![2,3,8,0,0,0,0] ![5,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2777,valid2778⟩
def node2780 : Tree := .branch 0 2 node2776 node2779
theorem valid2780 : node2780.valid ![1,3,8,0,0,0,0] ![5,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2776,valid2779⟩
def node2781 : Tree := .branch 0 1 node2775 node2780
theorem valid2781 : node2781.valid ![0,3,8,0,0,0,0] ![5,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2775,valid2780⟩
def node2782 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r436))) (.branch 4 2 (.branch 6 1 .skip (.bad r546)) (.bad r661))) (.bad r319)) (.bad r435))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r549)) (.bad r664)))) (.branch 4 1 (.branch 3 3 .skip (.bad r322)) (.bad r663))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r431)) (.bad r321))) (.bad r550)) (.bad r438))) (.bad r320)) (.bad r547)) (.bad r662)))
theorem valid2782 : node2782.valid ![0,3,9,0,0,0,0] ![0,3,9,3,3,2,2]=true := by decide +kernel
def node2783 : Tree := (.branch 6 2 (.branch 4 3 (.branch 2 11 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r666))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r554))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r668))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r553)) (.bad r669))) (.bad r327)) (.bad r667))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 12 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r672))) (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r673))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r558)) (.bad r557)) (.bad r670))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 13 .skip (.bad r564))) (.branch 2 13 (.branch 5 1 .skip (.bad r453)) (.bad r676))) (.branch 2 13 (.branch 4 1 (.branch 5 1 .skip (.bad r561)) (.bad r562)) (.bad r677))) (.bad r675)) (.bad r674))) (.bad r559)) (.bad r556)) (.bad r671))) (.bad r552)) (.bad r440))
theorem valid2783 : node2783.valid ![0,3,10,0,0,0,0] ![0,3,14,3,3,2,2]=true := by decide +kernel
def node2784 : Tree := .branch 2 10 node2782 node2783
theorem valid2784 : node2784.valid ![0,3,9,0,0,0,0] ![0,3,14,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2782,valid2783⟩
def node2785 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r546))) (.branch 5 1 (.branch 6 1 .skip (.bad r436)) (.bad r661))) (.bad r319)) (.bad r435))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r549)) (.bad r664)))) (.branch 3 2 (.branch 4 1 .skip (.bad r663)) (.bad r1587))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r550)) (.bad r438)) (.bad r1586))) (.bad r547)) (.bad r662)))
theorem valid2785 : node2785.valid ![1,3,9,0,0,0,0] ![1,3,9,3,2,2,2]=true := by decide +kernel
def node2786 : Tree := (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r667)) (.bad r669)))) (.branch 4 1 (.branch 3 2 .skip (.bad r554)) (.bad r1589))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r325)) (.bad r553))) (.bad r668)) (.bad r666))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 12 .skip (.branch 3 1 .skip (.branch 2 13 (.branch 3 2 .skip (.bad r675)) (.bad r677)))) (.branch 2 12 (.branch 3 1 .skip (.bad r672)) (.bad r674))) (.branch 2 12 (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r673)) (.bad r1592))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 13 .skip (.bad r676)) (.bad r557)) (.bad r670)) (.bad r1591))) (.bad r671))) (.bad r1590)) (.bad r440)) (.bad r1588))
theorem valid2786 : node2786.valid ![1,3,10,0,0,0,0] ![1,3,13,3,2,2,2]=true := by decide +kernel
def node2787 : Tree := .branch 2 10 node2785 node2786
theorem valid2787 : node2787.valid ![1,3,9,0,0,0,0] ![1,3,13,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2785,valid2786⟩
def node2788 : Tree := (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r661)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r2206))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1587))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r2208))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r664)) (.bad r663)) (.bad r1586))) (.bad r662)) (.bad r2207))) (.branch 3 1 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r3078))) (.branch 5 2 (.branch 0 5 .skip (.bad r3901)) (.bad r435))) (.bad r661))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r436)) (.bad r3079))) (.bad r2206))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 0 4 .skip (.bad r3183))) (.branch 3 2 (.branch 0 5 .skip (.bad r3902)) (.bad r1587))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r2208))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r663)) (.bad r1586)) (.bad r2657))) (.bad r662)) (.bad r2207))))
theorem valid2788 : node2788.valid ![2,3,9,0,0,0,0] ![5,3,9,3,2,2,1]=true := by decide +kernel
def node2789 : Tree := (.branch 2 11 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r667)) (.bad r669)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1589)) (.bad r2210))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r668)) (.bad r666)) (.bad r2209))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 12 .skip (.bad r674))) (.branch 2 12 (.branch 6 1 .skip (.bad r332)) (.bad r1592))) (.branch 2 12 (.branch 5 1 (.branch 6 1 .skip (.bad r557)) (.bad r670)) (.bad r2212))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 13 .skip (.bad r677)) (.bad r672)) (.bad r673)) (.bad r1591))) (.bad r671)) (.bad r2211)))
theorem valid2789 : node2789.valid ![2,3,10,0,0,0,0] ![2,3,13,2,2,1,1]=true := by decide +kernel

end
end Profile60

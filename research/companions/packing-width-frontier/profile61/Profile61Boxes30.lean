import Profile61Boxes29
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows20
import Profile61Rows22
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows32
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows38
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2700 : Tree := .branch 5 3 node2698 node2699
theorem valid2700 : node2700.valid ![2,3,2,0,3,0,0,0] ![5,3,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2698,valid2699⟩
def node2701 : Tree := .branch 4 3 node2693 node2700
theorem valid2701 : node2701.valid ![2,3,2,0,2,0,0,0] ![5,3,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2693,valid2700⟩
def node2702 : Tree := .branch 0 2 node2692 node2701
theorem valid2702 : node2702.valid ![1,3,2,0,2,0,0,0] ![5,3,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2692,valid2701⟩
def node2703 : Tree := (.bad r1094)
theorem valid2703 : node2703.valid ![1,3,2,0,2,4,0,0] ![5,3,2,0,6,4,3,2]=true := by decide +kernel
def node2704 : Tree := .branch 5 4 node2702 node2703
theorem valid2704 : node2704.valid ![1,3,2,0,2,0,0,0] ![5,3,2,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2702,valid2703⟩
def node2705 : Tree := (.bad r214)
theorem valid2705 : node2705.valid ![1,3,2,0,2,0,0,3] ![5,3,2,0,6,4,3,3]=true := by decide +kernel
def node2706 : Tree := .branch 7 3 node2704 node2705
theorem valid2706 : node2706.valid ![1,3,2,0,2,0,0,0] ![5,3,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2704,valid2705⟩
def node2707 : Tree := .branch 4 2 node2691 node2706
theorem valid2707 : node2707.valid ![1,3,2,0,1,0,0,0] ![5,3,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2691,valid2706⟩
def node2708 : Tree := .branch 0 1 node2690 node2707
theorem valid2708 : node2708.valid ![0,3,2,0,1,0,0,0] ![5,3,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2690,valid2707⟩
def node2709 : Tree := (.bad r292)
theorem valid2709 : node2709.valid ![0,3,2,0,1,5,0,0] ![5,3,2,0,6,5,3,3]=true := by decide +kernel
def node2710 : Tree := .branch 5 5 node2708 node2709
theorem valid2710 : node2710.valid ![0,3,2,0,1,0,0,0] ![5,3,2,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2708,valid2709⟩
def node2711 : Tree := (.bad r289)
theorem valid2711 : node2711.valid ![0,3,2,0,1,0,4,0] ![5,3,2,0,6,5,4,3]=true := by decide +kernel
def node2712 : Tree := .branch 6 4 node2710 node2711
theorem valid2712 : node2712.valid ![0,3,2,0,1,0,0,0] ![5,3,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2710,valid2711⟩
def node2713 : Tree := .branch 4 1 node2687 node2712
theorem valid2713 : node2713.valid ![0,3,2,0,0,0,0,0] ![5,3,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2687,valid2712⟩
def node2714 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4)))) (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r1314))) (.bad r209)) (.bad r1313))) (.bad r10)) (.bad r287))) (.bad r207)))
theorem valid2714 : node2714.valid ![0,4,2,0,0,0,0,0] ![0,4,2,0,0,5,4,3]=true := by decide +kernel
def node2715 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 3 (.branch 6 3 .skip (.branch 6 4 (.branch 7 2 .skip (.bad r3)) (.bad r4))) (.bad r286))))
theorem valid2715 : node2715.valid ![1,4,2,0,0,0,0,0] ![5,4,2,0,0,0,4,3]=true := by decide +kernel
def node2716 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r1314))) (.bad r209)) (.bad r1313))) (.bad r10)) (.bad r287))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1314)) (.bad r3922))) (.bad r209)) (.bad r1313))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r1314))) (.branch 5 4 (.branch 7 1 .skip (.bad r288)) (.bad r3922))) (.bad r209)) (.bad r1313)))) (.bad r10)) (.bad r287)))) (.bad r207))
theorem valid2716 : node2716.valid ![1,4,2,0,0,1,0,0] ![5,4,2,0,0,5,4,3]=true := by decide +kernel
def node2717 : Tree := .branch 5 1 node2715 node2716
theorem valid2717 : node2717.valid ![1,4,2,0,0,0,0,0] ![5,4,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2715,valid2716⟩
def node2718 : Tree := .branch 0 1 node2714 node2717
theorem valid2718 : node2718.valid ![0,4,2,0,0,0,0,0] ![5,4,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2714,valid2717⟩
def node2719 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1316))) (.bad r291))) (.bad r24)) (.bad r1315)))
theorem valid2719 : node2719.valid ![0,4,2,0,1,0,0,0] ![0,4,2,0,1,4,3,3]=true := by decide +kernel
def node2720 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1317))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r215))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r1318))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r896)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1097)) (.bad r1321))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r1320))) (.bad r219)) (.bad r1096))) (.bad r217)) (.bad r1319))) (.bad r1094)) (.bad r214))
theorem valid2720 : node2720.valid ![0,4,2,0,2,0,0,0] ![0,4,2,0,6,4,3,3]=true := by decide +kernel
def node2721 : Tree := .branch 4 2 node2719 node2720
theorem valid2721 : node2721.valid ![0,4,2,0,1,0,0,0] ![0,4,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2719,valid2720⟩
def node2722 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1316))) (.bad r291))) (.bad r24)) (.bad r1315))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r3924))) (.bad r291)) (.bad r3923))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r3924))) (.branch 7 1 (.branch 5 4 .skip (.bad r213)) (.bad r1316))) (.bad r291)) (.bad r3923)))) (.bad r24)) (.bad r1315))))
theorem valid2722 : node2722.valid ![1,4,2,0,1,0,0,0] ![5,4,2,0,1,4,3,3]=true := by decide +kernel
def node2723 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1317))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r1318))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r2853))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r896)) (.bad r1097)) (.bad r1320))) (.bad r219)) (.bad r1096)) (.bad r2852))) (.bad r217)) (.bad r1319)))
theorem valid2723 : node2723.valid ![1,4,2,0,2,0,0,0] ![1,4,2,0,6,3,3,2]=true := by decide +kernel
def node2724 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1317))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r3926))) (.bad r1318))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r3926))) (.bad r1318))))
theorem valid2724 : node2724.valid ![2,4,2,0,2,0,0,0] ![5,4,2,0,2,3,2,2]=true := by decide +kernel
def node2725 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r2853))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r896)) (.bad r1097)) (.bad r1320))) (.bad r1096)) (.bad r2852))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218)) (.bad r5634))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1321))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r2853))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 0 4 (.branch 4 6 .skip (.bad r896)) (.bad r5635))) (.bad r1097)) (.bad r1320))) (.bad r1096)) (.bad r2852)))) (.bad r1319)) (.bad r3927))
theorem valid2725 : node2725.valid ![2,4,2,0,3,0,0,0] ![5,4,2,0,6,3,2,2]=true := by decide +kernel
def node2726 : Tree := .branch 4 3 node2724 node2725
theorem valid2726 : node2726.valid ![2,4,2,0,2,0,0,0] ![5,4,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2724,valid2725⟩
def node2727 : Tree := (.bad r3925)
theorem valid2727 : node2727.valid ![2,4,2,0,2,0,3,0] ![5,4,2,0,6,3,3,2]=true := by decide +kernel
def node2728 : Tree := .branch 6 3 node2726 node2727
theorem valid2728 : node2728.valid ![2,4,2,0,2,0,0,0] ![5,4,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2726,valid2727⟩
def node2729 : Tree := .branch 0 2 node2723 node2728
theorem valid2729 : node2729.valid ![1,4,2,0,2,0,0,0] ![5,4,2,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2723,valid2728⟩
def node2730 : Tree := (.bad r1094)
theorem valid2730 : node2730.valid ![1,4,2,0,2,4,0,0] ![5,4,2,0,6,4,3,2]=true := by decide +kernel
def node2731 : Tree := .branch 5 4 node2729 node2730
theorem valid2731 : node2731.valid ![1,4,2,0,2,0,0,0] ![5,4,2,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2729,valid2730⟩
def node2732 : Tree := (.bad r214)
theorem valid2732 : node2732.valid ![1,4,2,0,2,0,0,3] ![5,4,2,0,6,4,3,3]=true := by decide +kernel
def node2733 : Tree := .branch 7 3 node2731 node2732
theorem valid2733 : node2733.valid ![1,4,2,0,2,0,0,0] ![5,4,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2731,valid2732⟩
def node2734 : Tree := .branch 4 2 node2722 node2733
theorem valid2734 : node2734.valid ![1,4,2,0,1,0,0,0] ![5,4,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2722,valid2733⟩
def node2735 : Tree := .branch 0 1 node2721 node2734
theorem valid2735 : node2735.valid ![0,4,2,0,1,0,0,0] ![5,4,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2721,valid2734⟩
def node2736 : Tree := (.bad r292)
theorem valid2736 : node2736.valid ![0,4,2,0,1,5,0,0] ![5,4,2,0,6,5,3,3]=true := by decide +kernel
def node2737 : Tree := .branch 5 5 node2735 node2736
theorem valid2737 : node2737.valid ![0,4,2,0,1,0,0,0] ![5,4,2,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2735,valid2736⟩
def node2738 : Tree := (.bad r289)
theorem valid2738 : node2738.valid ![0,4,2,0,1,0,4,0] ![5,4,2,0,6,5,4,3]=true := by decide +kernel
def node2739 : Tree := .branch 6 4 node2737 node2738
theorem valid2739 : node2739.valid ![0,4,2,0,1,0,0,0] ![5,4,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2737,valid2738⟩
def node2740 : Tree := .branch 4 1 node2718 node2739
theorem valid2740 : node2740.valid ![0,4,2,0,0,0,0,0] ![5,4,2,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2718,valid2739⟩
def node2741 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r1528))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1314)) (.bad r1530))) (.bad r209)) (.bad r1313))) (.bad r287))) (.bad r207)) (.bad r1529)))
theorem valid2741 : node2741.valid ![0,5,2,0,0,0,0,0] ![0,5,2,0,0,5,4,3]=true := by decide +kernel
def node2742 : Tree := (.branch 1 7 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r1528))) (.branch 6 1 (.branch 1 10 .skip (.branch 7 3 .skip (.bad r2527))) (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 (.branch 6 4 .skip (.branch 1 8 .skip (.bad r2101))) (.bad r1727))) (.bad r1528))) (.bad r286))))
theorem valid2742 : node2742.valid ![0,6,2,0,0,0,0,0] ![0,10,2,0,0,0,4,3]=true := by decide +kernel
def node2743 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r1314))) (.branch 5 4 (.branch 7 1 .skip (.bad r288)) (.bad r1530))) (.bad r209)) (.bad r1313))) (.bad r287)))
theorem valid2743 : node2743.valid ![0,6,2,0,0,1,0,0] ![0,6,2,0,0,5,3,2]=true := by decide +kernel
def node2744 : Tree := (.branch 6 3 (.branch 5 5 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1942))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r288))) (.branch 6 1 (.branch 7 1 .skip (.bad r1314)) (.bad r1530))) (.bad r209)) (.bad r1313)))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1728)) (.bad r2102)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r2529))) (.bad r2355))) (.bad r2353))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 (.branch 5 4 .skip (.bad r1314)) (.bad r2354))) (.bad r1942))) (.bad r2103)))) (.bad r1917)) (.bad r1941))
theorem valid2744 : node2744.valid ![0,7,2,0,0,1,0,0] ![0,10,2,0,0,5,3,2]=true := by decide +kernel
def node2745 : Tree := .branch 1 7 node2743 node2744
theorem valid2745 : node2745.valid ![0,6,2,0,0,1,0,0] ![0,10,2,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2743,valid2744⟩
def node2746 : Tree := (.bad r207)
theorem valid2746 : node2746.valid ![0,6,2,0,0,1,4,0] ![0,10,2,0,0,5,4,2]=true := by decide +kernel
def node2747 : Tree := .branch 6 4 node2745 node2746
theorem valid2747 : node2747.valid ![0,6,2,0,0,1,0,0] ![0,10,2,0,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2745,valid2746⟩
def node2748 : Tree := (.bad r1529)
theorem valid2748 : node2748.valid ![0,6,2,0,0,1,0,3] ![0,10,2,0,0,5,4,3]=true := by decide +kernel
def node2749 : Tree := .branch 7 3 node2747 node2748
theorem valid2749 : node2749.valid ![0,6,2,0,0,1,0,0] ![0,10,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2747,valid2748⟩
def node2750 : Tree := .branch 5 1 node2742 node2749
theorem valid2750 : node2750.valid ![0,6,2,0,0,0,0,0] ![0,10,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2742,valid2749⟩
def node2751 : Tree := .branch 1 6 node2741 node2750
theorem valid2751 : node2751.valid ![0,5,2,0,0,0,0,0] ![0,10,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2741,valid2750⟩
def node2752 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r1528))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r1314))) (.bad r1313))) (.bad r287))) (.bad r207)) (.bad r1529)))
theorem valid2752 : node2752.valid ![1,5,2,0,0,0,0,0] ![1,5,2,0,0,4,4,3]=true := by decide +kernel
def node2753 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r1528))) (.bad r4037))))
theorem valid2753 : node2753.valid ![2,5,2,0,0,0,0,0] ![5,5,2,0,0,0,4,3]=true := by decide +kernel
def node2754 : Tree := (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r1314))) (.bad r1313))) (.bad r287))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r9)) (.bad r4038)))) (.branch 6 3 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r288))) (.branch 6 1 (.branch 7 1 .skip (.bad r1314)) (.bad r1530))) (.bad r209)) (.bad r1313))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r1314))) (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 6 1 (.branch 5 4 .skip (.bad r1314)) (.bad r7006)))) (.bad r5849))) (.bad r287))))
theorem valid2754 : node2754.valid ![2,5,2,0,0,1,0,0] ![5,5,2,0,0,4,3,2]=true := by decide +kernel
def node2755 : Tree := (.bad r207)
theorem valid2755 : node2755.valid ![2,5,2,0,0,1,4,0] ![5,5,2,0,0,4,4,2]=true := by decide +kernel
def node2756 : Tree := .branch 6 4 node2754 node2755
theorem valid2756 : node2756.valid ![2,5,2,0,0,1,0,0] ![5,5,2,0,0,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2754,valid2755⟩
def node2757 : Tree := (.bad r1529)
theorem valid2757 : node2757.valid ![2,5,2,0,0,1,0,3] ![5,5,2,0,0,4,4,3]=true := by decide +kernel
def node2758 : Tree := .branch 7 3 node2756 node2757
theorem valid2758 : node2758.valid ![2,5,2,0,0,1,0,0] ![5,5,2,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2756,valid2757⟩
def node2759 : Tree := .branch 5 1 node2753 node2758
theorem valid2759 : node2759.valid ![2,5,2,0,0,0,0,0] ![5,5,2,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2753,valid2758⟩
def node2760 : Tree := .branch 0 2 node2752 node2759
theorem valid2760 : node2760.valid ![1,5,2,0,0,0,0,0] ![5,5,2,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2752,valid2759⟩
def node2761 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r1528))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3096))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r1314))) (.bad r287)) (.bad r3097))) (.bad r1529)))
theorem valid2761 : node2761.valid ![1,6,2,0,0,0,0,0] ![1,6,2,0,0,4,3,3]=true := by decide +kernel
def node2762 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 8 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.branch 6 1 (.branch 1 10 .skip (.branch 7 3 .skip (.bad r2527))) (.branch 7 3 (.branch 1 10 .skip (.bad r2528)) (.bad r286)))) (.bad r1528))) (.bad r1727))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1728))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 6 1 (.branch 5 4 .skip (.bad r1314)) (.bad r1942))) (.bad r3097))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1728)) (.bad r2102)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r2529))) (.bad r3340))) (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 (.branch 5 4 .skip (.bad r1530)) (.bad r2355))) (.bad r1942))) (.bad r2103)) (.bad r3339)))) (.bad r1529)) (.bad r1941)))
theorem valid2762 : node2762.valid ![1,7,2,0,0,0,0,0] ![1,10,2,0,0,4,3,3]=true := by decide +kernel
def node2763 : Tree := .branch 1 7 node2761 node2762
theorem valid2763 : node2763.valid ![1,6,2,0,0,0,0,0] ![1,10,2,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2761,valid2762⟩
def node2764 : Tree := (.branch 0 3 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3431)) (.bad r286))) (.bad r1528))) (.bad r1727))) (.branch 1 9 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r286))) (.bad r1528))) (.bad r1727))) .skip))
theorem valid2764 : node2764.valid ![2,6,2,0,0,0,0,0] ![5,9,2,0,0,0,3,3]=true := by decide +kernel
def node2765 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3096))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r1314))) (.bad r287)) (.bad r3097))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1728)) (.bad r3096)))) (.branch 7 2 (.branch 7 1 (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1313)) (.bad r1530)))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 4 .skip (.bad r3432))) (.bad r4241))) (.bad r3339))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 8 (.branch 5 4 .skip (.bad r1314)) (.bad r3340))) (.bad r1942))) (.bad r3097))) (.bad r1941)))
theorem valid2765 : node2765.valid ![2,6,2,0,0,1,0,0] ![2,9,2,0,0,4,3,2]=true := by decide +kernel
def node2766 : Tree := (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1941)) (.bad r6063))) (.bad r3096))) (.bad r1728))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 4 (.branch 5 3 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3339))) (.branch 6 2 (.branch 1 8 .skip (.bad r4241)) (.bad r1313))) (.bad r1530))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 5 (.branch 5 4 .skip (.bad r1530)) (.bad r7093))) (.bad r6065))) .skip)) (.branch 5 4 (.branch 6 2 (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1942)) (.bad r6064))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r288)) (.bad r4965)) (.bad r6066))) (.bad r208)) (.bad r1314))) (.bad r287)) (.bad r3097))) .skip)
theorem valid2766 : node2766.valid ![3,6,2,0,0,1,0,0] ![5,9,2,0,0,4,3,2]=true := by decide +kernel
def node2767 : Tree := .branch 0 3 node2765 node2766
theorem valid2767 : node2767.valid ![2,6,2,0,0,1,0,0] ![5,9,2,0,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2765,valid2766⟩
def node2768 : Tree := (.bad r1529)
theorem valid2768 : node2768.valid ![2,6,2,0,0,1,0,3] ![5,9,2,0,0,4,3,3]=true := by decide +kernel
def node2769 : Tree := .branch 7 3 node2767 node2768
theorem valid2769 : node2769.valid ![2,6,2,0,0,1,0,0] ![5,9,2,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2767,valid2768⟩
def node2770 : Tree := .branch 5 1 node2764 node2769
theorem valid2770 : node2770.valid ![2,6,2,0,0,0,0,0] ![5,9,2,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2764,valid2769⟩
def node2771 : Tree := .skip
theorem valid2771 : node2771.valid ![2,10,2,0,0,0,0,0] ![5,10,2,0,0,4,3,3]=true := by decide +kernel
def node2772 : Tree := .branch 1 10 node2770 node2771
theorem valid2772 : node2772.valid ![2,6,2,0,0,0,0,0] ![5,10,2,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2770,valid2771⟩
def node2773 : Tree := .branch 0 2 node2763 node2772
theorem valid2773 : node2773.valid ![1,6,2,0,0,0,0,0] ![5,10,2,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2763,valid2772⟩
def node2774 : Tree := (.bad r3095)
theorem valid2774 : node2774.valid ![1,6,2,0,0,0,4,0] ![5,10,2,0,0,4,4,3]=true := by decide +kernel
def node2775 : Tree := .branch 6 4 node2773 node2774
theorem valid2775 : node2775.valid ![1,6,2,0,0,0,0,0] ![5,10,2,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2773,valid2774⟩
def node2776 : Tree := .branch 1 6 node2760 node2775
theorem valid2776 : node2776.valid ![1,5,2,0,0,0,0,0] ![5,10,2,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2760,valid2775⟩
def node2777 : Tree := (.bad r2946)
theorem valid2777 : node2777.valid ![1,5,2,0,0,5,0,0] ![5,10,2,0,0,5,4,3]=true := by decide +kernel
def node2778 : Tree := .branch 5 5 node2776 node2777
theorem valid2778 : node2778.valid ![1,5,2,0,0,0,0,0] ![5,10,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2776,valid2777⟩
def node2779 : Tree := .branch 0 1 node2751 node2778
theorem valid2779 : node2779.valid ![0,5,2,0,0,0,0,0] ![5,10,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2751,valid2778⟩
def node2780 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r1532))) (.bad r291)) (.bad r1531))) (.bad r24)) (.bad r1315)))
theorem valid2780 : node2780.valid ![0,5,2,0,1,0,0,0] ![0,5,2,0,1,4,3,3]=true := by decide +kernel
def node2781 : Tree := (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1317))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r1534))) (.bad r1318))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r1536))) (.branch 4 5 (.branch 5 1 .skip (.bad r1097)) (.bad r1321))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r1320))) (.bad r1096))) (.bad r1319)) (.bad r1535))) (.bad r1094)) (.bad r214)) (.bad r1533))
theorem valid2781 : node2781.valid ![0,5,2,0,2,0,0,0] ![0,5,2,0,6,4,3,3]=true := by decide +kernel
def node2782 : Tree := .branch 4 2 node2780 node2781
theorem valid2782 : node2782.valid ![0,5,2,0,1,0,0,0] ![0,5,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2780,valid2781⟩
def node2783 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r1316)) (.bad r1532))) (.bad r1531))) (.bad r1315)))
theorem valid2783 : node2783.valid ![0,6,2,0,1,0,0,0] ![0,6,2,0,1,3,3,2]=true := by decide +kernel
def node2784 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1943))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1531)) (.bad r1918)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r1316))) (.bad r1532))) (.bad r1315)) (.bad r1944))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 9 .skip (.bad r2356))) (.bad r1943))) (.bad r2104))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2358))) (.branch 6 2 (.branch 1 10 .skip (.bad r2530)) (.bad r1531))) (.bad r1918))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2357))) (.branch 1 9 (.branch 6 1 .skip (.bad r1316)) (.bad r2359))) (.bad r290)) (.bad r1532))) (.bad r1315)) (.bad r1944))))
theorem valid2784 : node2784.valid ![0,7,2,0,1,0,0,0] ![0,10,2,0,1,3,3,2]=true := by decide +kernel
def node2785 : Tree := .branch 1 7 node2783 node2784
theorem valid2785 : node2785.valid ![0,6,2,0,1,0,0,0] ![0,10,2,0,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2783,valid2784⟩
def node2786 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1731))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r1534))) (.bad r1318))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1095))) (.bad r1733))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1321))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r1704))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1097)) (.bad r1320)) (.bad r1536))) (.bad r1703))) (.bad r1319)) (.bad r1535)) (.bad r1732)))
theorem valid2786 : node2786.valid ![0,6,2,0,2,0,0,0] ![0,6,2,0,6,3,2,2]=true := by decide +kernel
def node2787 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1920))) (.branch 5 2 (.branch 7 1 .skip (.bad r1534)) (.bad r1731))) (.bad r1318)) (.bad r1919))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1703)) (.bad r1536)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1321)) (.bad r1733))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1095)) (.bad r1320))) (.bad r1704)) (.bad r1921))) (.bad r1319)) (.bad r1535)) (.bad r1732)))
theorem valid2787 : node2787.valid ![0,7,2,0,2,0,0,0] ![0,7,2,0,5,3,2,2]=true := by decide +kernel
def node2788 : Tree := (.branch 5 3 (.branch 4 3 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r1317)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1534))) (.branch 6 1 (.branch 7 1 .skip (.bad r1920)) (.bad r1731))) (.bad r1318)) (.bad r1919))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1919)) (.bad r1731)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1920)) (.bad r2361))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2533))) (.branch 5 1 (.branch 7 1 .skip (.bad r2361)) (.bad r2534))) (.bad r2532))) (.bad r2360))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 5 .skip (.bad r2363))) (.bad r2134))) (.branch 4 4 (.branch 7 1 .skip (.bad r1921)) (.bad r2135))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1536)) (.bad r2362))) (.bad r1733)) (.bad r2132))) (.bad r1535)) (.bad r1732)) (.bad r2133))) (.bad r2131))
theorem valid2788 : node2788.valid ![0,8,2,0,2,0,0,0] ![0,10,2,0,5,3,2,2]=true := by decide +kernel
def node2789 : Tree := .branch 1 8 node2787 node2788
theorem valid2789 : node2789.valid ![0,7,2,0,2,0,0,0] ![0,10,2,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2787,valid2788⟩

end
end Profile61

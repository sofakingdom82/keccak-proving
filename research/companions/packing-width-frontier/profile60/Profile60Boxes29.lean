import Profile60Boxes28
import Profile60Rows1
import Profile60Rows10
import Profile60Rows14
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
def node2610 : Tree := (.branch 2 11 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r318)) (.bad r442))) (.bad r436))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r443)) (.bad r445)))) (.branch 3 2 (.branch 4 1 .skip (.bad r328)) (.bad r554))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r444)) (.bad r438)) (.bad r553))) (.bad r327))) (.branch 5 2 (.branch 3 3 (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r448)) (.bad r558)))) (.branch 4 1 (.branch 3 2 .skip (.bad r449)) (.bad r557))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r325)) (.bad r447))) (.bad r450)) (.bad r332))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 2 13 .skip (.bad r457))) (.branch 2 13 (.branch 3 1 .skip (.bad r454)) (.bad r563))) (.branch 2 13 (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r561)) (.bad r564))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 14 .skip (.bad r459)) (.bad r452)) (.bad r453)) (.bad r562))) (.bad r560))) (.bad r559)) (.bad r556)))
theorem valid2610 : node2610.valid ![0,2,10,0,0,0,0] ![0,2,14,3,2,2,1]=true := by decide +kernel
def node2611 : Tree := (.bad r555)
theorem valid2611 : node2611.valid ![0,2,10,4,0,0,0] ![0,2,14,4,2,2,1]=true := by decide +kernel
def node2612 : Tree := .branch 3 4 node2610 node2611
theorem valid2612 : node2612.valid ![0,2,10,0,0,0,0] ![0,2,14,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2610,valid2611⟩
def node2613 : Tree := (.bad r552)
theorem valid2613 : node2613.valid ![0,2,10,0,3,0,0] ![0,2,14,4,3,2,1]=true := by decide +kernel
def node2614 : Tree := .branch 4 3 node2612 node2613
theorem valid2614 : node2614.valid ![0,2,10,0,0,0,0] ![0,2,14,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2612,valid2613⟩
def node2615 : Tree := (.bad r440)
theorem valid2615 : node2615.valid ![0,2,10,0,0,0,2] ![0,2,14,4,3,2,2]=true := by decide +kernel
def node2616 : Tree := .branch 6 2 node2614 node2615
theorem valid2616 : node2616.valid ![0,2,10,0,0,0,0] ![0,2,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2614,valid2615⟩
def node2617 : Tree := .branch 2 10 node2609 node2616
theorem valid2617 : node2617.valid ![0,2,9,0,0,0,0] ![0,2,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2609,valid2616⟩
def node2618 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r436))) (.branch 6 1 (.branch 4 3 .skip (.bad r437)) (.bad r546))) (.bad r319)) (.bad r435))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r431)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r438))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r438)) (.bad r550))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r321)) (.bad r1543))) (.bad r432)) (.bad r549))) (.bad r320)) (.bad r547)))
theorem valid2618 : node2618.valid ![1,2,9,0,0,0,0] ![1,2,9,4,3,2,2]=true := by decide +kernel
def node2619 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r436))) (.branch 4 2 (.branch 6 1 .skip (.bad r546)) (.bad r2138))) (.bad r319)) (.bad r435))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r549)) (.bad r1543)))) (.branch 4 1 (.branch 3 3 .skip (.bad r322)) (.bad r2140))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r431)) (.bad r321))) (.bad r550)) (.bad r438))) (.bad r320)) (.bad r547)) (.bad r2139)))
theorem valid2619 : node2619.valid ![2,2,9,0,0,0,0] ![2,2,9,3,3,2,2]=true := by decide +kernel
def node2620 : Tree := (.branch 4 3 (.branch 3 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r546))) (.branch 5 1 (.branch 6 1 .skip (.bad r436)) (.bad r2138))) (.bad r319)) (.bad r435))) (.branch 5 2 (.branch 6 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r2138))) (.bad r3079))) (.bad r2994)) (.bad r3078))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 3 (.branch 3 2 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r2995))) (.branch 4 2 (.branch 0 5 .skip (.bad r3824)) (.bad r549))) (.bad r1543))) (.branch 3 2 (.branch 4 1 .skip (.bad r2140)) (.bad r2608))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r550)) (.bad r2996))) (.bad r438)) (.bad r2607))) (.bad r547)) (.bad r2139))) (.bad r2606))
theorem valid2620 : node2620.valid ![3,2,9,0,0,0,0] ![5,2,9,3,3,2,2]=true := by decide +kernel
def node2621 : Tree := .branch 0 3 node2619 node2620
theorem valid2621 : node2621.valid ![2,2,9,0,0,0,0] ![5,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2619,valid2620⟩
def node2622 : Tree := (.bad r2141)
theorem valid2622 : node2622.valid ![2,2,9,4,0,0,0] ![5,2,9,4,3,2,2]=true := by decide +kernel
def node2623 : Tree := .branch 3 4 node2621 node2622
theorem valid2623 : node2623.valid ![2,2,9,0,0,0,0] ![5,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2621,valid2622⟩
def node2624 : Tree := .branch 0 2 node2618 node2623
theorem valid2624 : node2624.valid ![1,2,9,0,0,0,0] ![5,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2618,valid2623⟩
def node2625 : Tree := (.branch 2 11 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r318)) (.bad r442))) (.bad r436))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r554))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r1545))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r445)) (.bad r328)) (.bad r553))) (.bad r327)) (.bad r1544))) (.branch 5 2 (.branch 3 3 (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r448)) (.bad r558)))) (.branch 3 1 (.branch 4 1 .skip (.bad r557)) (.bad r1547))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r450)) (.bad r332)) (.bad r1546))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 13 .skip (.bad r563))) (.branch 2 13 (.branch 6 1 .skip (.bad r332)) (.bad r564))) (.branch 2 13 (.branch 5 1 (.branch 6 1 .skip (.bad r452)) (.bad r453)) (.bad r1549))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 14 .skip (.bad r565)) (.bad r454)) (.bad r561)) (.bad r562))) (.bad r560)) (.bad r1548))) (.bad r559)) (.bad r556)))
theorem valid2625 : node2625.valid ![1,2,10,0,0,0,0] ![1,2,14,3,2,2,1]=true := by decide +kernel
def node2626 : Tree := (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r2142))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r554))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r1545))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r553)) (.bad r2143))) (.bad r327)) (.bad r1544))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1544)) (.bad r2143)))) (.branch 4 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r554)) (.bad r2998))) (.bad r2610))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 0 4 (.branch 3 1 (.branch 4 2 .skip (.bad r325)) (.bad r553)) (.bad r2997))) (.bad r1545)) (.bad r2142))) (.bad r2611)) (.bad r2609)))
theorem valid2626 : node2626.valid ![2,2,10,0,0,0,0] ![5,2,10,3,2,2,1]=true := by decide +kernel
def node2627 : Tree := (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 0 3 (.branch 2 12 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r1547))) (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r2145))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r558)) (.bad r557)) (.bad r1546))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 13 .skip (.bad r564))) (.branch 2 13 (.branch 5 1 .skip (.bad r453)) (.bad r1549))) (.branch 2 13 (.branch 4 1 (.branch 5 1 .skip (.bad r561)) (.bad r562)) (.bad r2147))) (.bad r1548)) (.bad r2146))) (.branch 2 14 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 2 13 (.branch 3 2 .skip (.branch 0 4 (.branch 2 12 .skip (.bad r1548)) (.bad r3080))) (.bad r2147))) (.branch 2 12 (.branch 3 1 .skip (.bad r1547)) (.bad r2146))) (.branch 2 12 (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r2145)) (.bad r2613))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 13 .skip (.bad r1549)) (.bad r557)) (.bad r1546)) (.bad r2612))) (.bad r2614))) (.bad r559)) (.bad r556)) (.bad r2144))
theorem valid2627 : node2627.valid ![2,2,11,0,0,0,0] ![5,2,14,3,2,2,1]=true := by decide +kernel
def node2628 : Tree := .branch 2 11 node2626 node2627
theorem valid2628 : node2628.valid ![2,2,10,0,0,0,0] ![5,2,14,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2626,valid2627⟩
def node2629 : Tree := .branch 0 2 node2625 node2628
theorem valid2629 : node2629.valid ![1,2,10,0,0,0,0] ![5,2,14,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2625,valid2628⟩
def node2630 : Tree := (.bad r555)
theorem valid2630 : node2630.valid ![1,2,10,4,0,0,0] ![5,2,14,4,2,2,1]=true := by decide +kernel
def node2631 : Tree := .branch 3 4 node2629 node2630
theorem valid2631 : node2631.valid ![1,2,10,0,0,0,0] ![5,2,14,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2629,valid2630⟩
def node2632 : Tree := (.bad r552)
theorem valid2632 : node2632.valid ![1,2,10,0,3,0,0] ![5,2,14,4,3,2,1]=true := by decide +kernel
def node2633 : Tree := .branch 4 3 node2631 node2632
theorem valid2633 : node2633.valid ![1,2,10,0,0,0,0] ![5,2,14,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2631,valid2632⟩
def node2634 : Tree := (.bad r440)
theorem valid2634 : node2634.valid ![1,2,10,0,0,0,2] ![5,2,14,4,3,2,2]=true := by decide +kernel
def node2635 : Tree := .branch 6 2 node2633 node2634
theorem valid2635 : node2635.valid ![1,2,10,0,0,0,0] ![5,2,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2633,valid2634⟩
def node2636 : Tree := .branch 2 10 node2624 node2635
theorem valid2636 : node2636.valid ![1,2,9,0,0,0,0] ![5,2,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2624,valid2635⟩
def node2637 : Tree := .branch 0 1 node2617 node2636
theorem valid2637 : node2637.valid ![0,2,9,0,0,0,0] ![5,2,14,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2617,valid2636⟩
def node2638 : Tree := (.bad r551)
theorem valid2638 : node2638.valid ![0,2,9,5,0,0,0] ![5,2,14,5,3,2,2]=true := by decide +kernel
def node2639 : Tree := .branch 3 5 node2637 node2638
theorem valid2639 : node2639.valid ![0,2,9,0,0,0,0] ![5,2,14,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2637,valid2638⟩
def node2640 : Tree := .branch 2 9 node2608 node2639
theorem valid2640 : node2640.valid ![0,2,8,0,0,0,0] ![5,2,14,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2608,valid2639⟩
def node2641 : Tree := (.bad r434)
theorem valid2641 : node2641.valid ![0,2,8,6,0,0,0] ![5,2,14,6,3,2,2]=true := by decide +kernel
def node2642 : Tree := .branch 3 6 node2640 node2641
theorem valid2642 : node2642.valid ![0,2,8,0,0,0,0] ![5,2,14,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2640,valid2641⟩
def node2643 : Tree := (.bad r430)
theorem valid2643 : node2643.valid ![0,2,8,0,4,0,0] ![5,2,14,6,4,2,2]=true := by decide +kernel
def node2644 : Tree := .branch 4 4 node2642 node2643
theorem valid2644 : node2644.valid ![0,2,8,0,0,0,0] ![5,2,14,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2642,valid2643⟩
def node2645 : Tree := (.bad r545)
theorem valid2645 : node2645.valid ![0,2,8,0,0,3,0] ![5,2,14,6,4,3,2]=true := by decide +kernel
def node2646 : Tree := .branch 5 3 node2644 node2645
theorem valid2646 : node2646.valid ![0,2,8,0,0,0,0] ![5,2,14,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2644,valid2645⟩
def node2647 : Tree := .branch 2 8 node2599 node2646
theorem valid2647 : node2647.valid ![0,2,7,0,0,0,0] ![5,2,14,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2599,valid2646⟩
def node2648 : Tree := (.bad r290)
theorem valid2648 : node2648.valid ![0,2,7,0,5,0,0] ![5,2,14,6,5,3,2]=true := by decide +kernel
def node2649 : Tree := .branch 4 5 node2647 node2648
theorem valid2649 : node2649.valid ![0,2,7,0,0,0,0] ![5,2,14,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2647,valid2648⟩
def node2650 : Tree := (.bad r540)
theorem valid2650 : node2650.valid ![0,2,7,0,0,0,3] ![5,2,14,6,5,3,3]=true := by decide +kernel
def node2651 : Tree := .branch 6 3 node2649 node2650
theorem valid2651 : node2651.valid ![0,2,7,0,0,0,0] ![5,2,14,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2649,valid2650⟩
def node2652 : Tree := .branch 2 7 node2580 node2651
theorem valid2652 : node2652.valid ![0,2,6,0,0,0,0] ![5,2,14,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2580,valid2651⟩
def node2653 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r260))) (.bad r411)))) (.branch 6 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r412))) (.bad r533))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r413))) (.bad r647))) (.bad r534)) (.bad r646))) (.bad r261)))
theorem valid2653 : node2653.valid ![0,3,6,0,0,0,0] ![0,3,6,0,4,3,3]=true := by decide +kernel
def node2654 : Tree := (.branch 6 3 (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r411)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r413))) (.bad r647))) (.bad r534)) (.bad r646))) (.bad r1536))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r260)) (.bad r3165))) (.bad r411)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r265))) (.branch 6 1 (.branch 4 4 .skip (.bad r413)) (.bad r1537))) (.bad r534)) (.bad r646))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3168))) (.bad r647))) (.branch 4 3 (.branch 6 1 .skip (.bad r1537)) (.bad r2649))) (.bad r534)) (.bad r646)))) (.bad r1536)))) (.bad r1580))
theorem valid2654 : node2654.valid ![1,3,6,0,0,0,0] ![5,3,6,0,4,3,3]=true := by decide +kernel
def node2655 : Tree := .branch 0 1 node2653 node2654
theorem valid2655 : node2655.valid ![0,3,6,0,0,0,0] ![5,3,6,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2653,valid2654⟩
def node2656 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r207))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r649))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r270))) (.branch 5 1 (.branch 6 1 .skip (.bad r416)) (.bad r642))) (.bad r269)) (.bad r415)))) (.branch 6 2 (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r644))) (.branch 4 2 (.branch 6 1 .skip (.bad r418)) (.bad r537))) (.bad r643))) (.branch 5 2 (.branch 4 3 (.branch 3 4 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r278))) (.branch 6 1 (.branch 4 2 .skip (.bad r279)) (.bad r645))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r282)) (.bad r530)) (.bad r651))) (.bad r420))) (.bad r529)) (.bad r538))) (.bad r650)))
theorem valid2656 : node2656.valid ![0,3,6,1,0,0,0] ![0,3,6,6,3,2,2]=true := by decide +kernel
def node2657 : Tree := (.branch 3 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r535))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r416)) (.bad r649))) (.bad r1539))) (.branch 6 2 (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r644))) (.branch 4 2 (.branch 6 1 .skip (.bad r418)) (.bad r537))) (.bad r643))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r420)) (.bad r651)))) (.branch 4 1 (.branch 3 5 .skip (.bad r531)) (.bad r539))) (.branch 6 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r279)) (.bad r530))) (.bad r421)) (.bad r645))) (.bad r529)) (.bad r538))) (.bad r650)))
theorem valid2657 : node2657.valid ![1,3,6,1,0,0,0] ![1,3,6,5,3,2,2]=true := by decide +kernel
def node2658 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r1538)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r416)) (.bad r649))) (.bad r1539))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r1538)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2651))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r642)) (.bad r3169))) (.bad r649))) (.bad r1539)) (.bad r2650))))
theorem valid2658 : node2658.valid ![2,3,6,1,0,0,0] ![5,3,6,1,3,2,2]=true := by decide +kernel
def node2659 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r537)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r418))) (.bad r644))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r2188))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r2189))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r651)) (.bad r539)) (.bad r2186))) (.bad r538)) (.bad r2187))) (.branch 3 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r643)) (.bad r3171))) (.bad r537))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r644)) (.bad r3172))) (.bad r2652))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 5 .skip (.bad r3897))) (.bad r2188))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r2189))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r651)) (.bad r3067))) (.bad r539)) (.bad r2186))) (.bad r538)) (.bad r2187)))) (.bad r2185)) (.bad r650))
theorem valid2659 : node2659.valid ![2,3,6,2,0,0,0] ![5,3,6,5,3,2,2]=true := by decide +kernel
def node2660 : Tree := .branch 3 2 node2658 node2659
theorem valid2660 : node2660.valid ![2,3,6,1,0,0,0] ![5,3,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2658,valid2659⟩
def node2661 : Tree := .branch 0 2 node2657 node2660
theorem valid2661 : node2661.valid ![1,3,6,1,0,0,0] ![5,3,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2657,valid2660⟩
def node2662 : Tree := (.bad r1581)
theorem valid2662 : node2662.valid ![1,3,6,6,0,0,0] ![5,3,6,6,3,2,2]=true := by decide +kernel
def node2663 : Tree := .branch 3 6 node2661 node2662
theorem valid2663 : node2663.valid ![1,3,6,1,0,0,0] ![5,3,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2661,valid2662⟩
def node2664 : Tree := .branch 0 1 node2656 node2663
theorem valid2664 : node2664.valid ![0,3,6,1,0,0,0] ![5,3,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2656,valid2663⟩
def node2665 : Tree := (.bad r536)
theorem valid2665 : node2665.valid ![0,3,6,1,4,0,0] ![5,3,6,6,4,2,2]=true := by decide +kernel
def node2666 : Tree := .branch 4 4 node2664 node2665
theorem valid2666 : node2666.valid ![0,3,6,1,0,0,0] ![5,3,6,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2664,valid2665⟩
def node2667 : Tree := (.bad r414)
theorem valid2667 : node2667.valid ![0,3,6,1,0,0,3] ![5,3,6,6,4,2,3]=true := by decide +kernel
def node2668 : Tree := .branch 6 3 node2666 node2667
theorem valid2668 : node2668.valid ![0,3,6,1,0,0,0] ![5,3,6,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2666,valid2667⟩
def node2669 : Tree := (.bad r648)
theorem valid2669 : node2669.valid ![0,3,6,1,0,3,0] ![5,3,6,6,4,3,3]=true := by decide +kernel
def node2670 : Tree := .branch 5 3 node2668 node2669
theorem valid2670 : node2670.valid ![0,3,6,1,0,0,0] ![5,3,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2668,valid2669⟩
def node2671 : Tree := .branch 3 1 node2655 node2670
theorem valid2671 : node2671.valid ![0,3,6,0,0,0,0] ![5,3,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2655,valid2670⟩
def node2672 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r411))) (.bad r761))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r265))) (.branch 6 1 (.branch 4 4 .skip (.bad r413)) (.bad r755))) (.bad r534)) (.bad r646))) (.bad r261)) (.bad r754)))
theorem valid2672 : node2672.valid ![0,4,6,0,0,0,0] ![0,4,6,0,4,3,3]=true := by decide +kernel
def node2673 : Tree := (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r756)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r416)) (.bad r649))) (.bad r757))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r537)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r418))) (.bad r644))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r420)) (.bad r651)))) (.branch 3 4 (.branch 4 1 .skip (.bad r539)) (.bad r764))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r421)) (.bad r645)) (.bad r763))) (.bad r538))) (.bad r762)) (.bad r650))) (.bad r536)) (.bad r414)) (.bad r648))
theorem valid2673 : node2673.valid ![0,4,6,1,0,0,0] ![0,4,6,5,4,3,3]=true := by decide +kernel
def node2674 : Tree := .branch 3 1 node2672 node2673
theorem valid2674 : node2674.valid ![0,4,6,0,0,0,0] ![0,4,6,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2672,valid2673⟩
def node2675 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r411)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r647))) (.branch 6 1 (.branch 4 4 .skip (.bad r413)) (.bad r755))) (.bad r534)) (.bad r646))) (.bad r754)))
theorem valid2675 : node2675.valid ![1,4,6,0,0,0,0] ![1,4,6,0,4,3,2]=true := by decide +kernel
def node2676 : Tree := (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r411)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r755))) (.branch 5 1 (.branch 6 1 .skip (.bad r647)) (.bad r2255))) (.bad r534)) (.bad r646))) (.bad r754))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3287))) (.bad r2692))) (.bad r761))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r2255)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r533)) (.bad r755)) (.bad r3288))) (.bad r647))) (.bad r754)) (.bad r2693)))) (.bad r2256))
theorem valid2676 : node2676.valid ![2,4,6,0,0,0,0] ![5,4,6,0,4,3,2]=true := by decide +kernel
def node2677 : Tree := .branch 0 2 node2675 node2676
theorem valid2677 : node2677.valid ![1,4,6,0,0,0,0] ![5,4,6,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2675,valid2676⟩
def node2678 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r756)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r416)) (.bad r649))) (.bad r757))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r537)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r418))) (.bad r644))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r764))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r1626))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r651)) (.bad r539)) (.bad r763))) (.bad r538)) (.bad r1625))) (.bad r762)) (.bad r650)))
theorem valid2678 : node2678.valid ![1,4,6,1,0,0,0] ![1,4,6,5,3,2,2]=true := by decide +kernel
def node2679 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2258))) (.branch 4 2 (.branch 6 1 .skip (.bad r649)) (.bad r2259))) (.bad r757)) (.bad r2257))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r535)) (.bad r3291))) (.bad r756))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r3170))) (.bad r2258))) (.branch 4 2 (.branch 6 1 .skip (.bad r649)) (.bad r2259))) (.bad r757)) (.bad r2257))))
theorem valid2679 : node2679.valid ![2,4,6,1,0,0,0] ![5,4,6,1,3,2,2]=true := by decide +kernel
def node2680 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r644))) (.branch 6 1 (.branch 4 2 .skip (.bad r537)) (.bad r2260))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r764))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r1626))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r539)) (.bad r763)) (.bad r2263))) (.bad r1625))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.branch 3 3 (.branch 0 5 .skip (.bad r3965)) (.bad r1625))) (.bad r2263))) (.branch 4 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r764)) (.bad r3174))) (.bad r2262))) (.branch 6 1 (.branch 3 4 (.branch 4 2 (.branch 3 3 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r3173))) (.branch 4 1 (.branch 0 5 .skip (.bad r3966)) (.bad r763))) (.bad r537)) (.bad r1626)) (.bad r2260))) (.bad r2694))) (.bad r762)) (.bad r650)) (.bad r2261))
theorem valid2680 : node2680.valid ![2,4,6,2,0,0,0] ![5,4,6,5,3,2,2]=true := by decide +kernel
def node2681 : Tree := .branch 3 2 node2679 node2680
theorem valid2681 : node2681.valid ![2,4,6,1,0,0,0] ![5,4,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2679,valid2680⟩
def node2682 : Tree := .branch 0 2 node2678 node2681
theorem valid2682 : node2682.valid ![1,4,6,1,0,0,0] ![5,4,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2678,valid2681⟩
def node2683 : Tree := (.bad r536)
theorem valid2683 : node2683.valid ![1,4,6,1,4,0,0] ![5,4,6,5,4,2,2]=true := by decide +kernel
def node2684 : Tree := .branch 4 4 node2682 node2683
theorem valid2684 : node2684.valid ![1,4,6,1,0,0,0] ![5,4,6,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2682,valid2683⟩
def node2685 : Tree := (.bad r648)
theorem valid2685 : node2685.valid ![1,4,6,1,0,3,0] ![5,4,6,5,4,3,2]=true := by decide +kernel
def node2686 : Tree := .branch 5 3 node2684 node2685
theorem valid2686 : node2686.valid ![1,4,6,1,0,0,0] ![5,4,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2684,valid2685⟩
def node2687 : Tree := .branch 3 1 node2677 node2686
theorem valid2687 : node2687.valid ![1,4,6,0,0,0,0] ![5,4,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2677,valid2686⟩
def node2688 : Tree := (.bad r1580)
theorem valid2688 : node2688.valid ![1,4,6,0,0,0,3] ![5,4,6,5,4,3,3]=true := by decide +kernel
def node2689 : Tree := .branch 6 3 node2687 node2688
theorem valid2689 : node2689.valid ![1,4,6,0,0,0,0] ![5,4,6,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2687,valid2688⟩
def node2690 : Tree := .branch 0 1 node2674 node2689
theorem valid2690 : node2690.valid ![0,4,6,0,0,0,0] ![5,4,6,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2674,valid2689⟩
def node2691 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r411)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r647))) (.branch 4 3 (.branch 6 1 .skip (.bad r755)) (.bad r871))) (.bad r534)) (.bad r646))) (.bad r754)))
theorem valid2691 : node2691.valid ![0,5,6,0,0,0,0] ![0,5,6,0,4,3,2]=true := by decide +kernel
def node2692 : Tree := (.branch 5 3 (.branch 4 4 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r535)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r873))) (.branch 6 1 (.branch 4 3 .skip (.bad r642)) (.bad r649))) (.bad r757)) (.bad r872))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r537)))) (.branch 5 1 (.branch 4 2 .skip (.bad r644)) (.bad r874))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r764))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r876))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r539)) (.bad r763)) (.bad r877))) (.bad r538)) (.bad r875))) (.bad r762)) (.bad r650))) (.bad r536)) (.bad r648))
theorem valid2692 : node2692.valid ![0,5,6,1,0,0,0] ![0,5,6,5,4,3,2]=true := by decide +kernel
def node2693 : Tree := .branch 3 1 node2691 node2692
theorem valid2693 : node2693.valid ![0,5,6,0,0,0,0] ![0,5,6,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2691,valid2692⟩
def node2694 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r646)) (.bad r871)))) (.branch 5 1 (.branch 4 3 .skip (.bad r647)) (.bad r997))) (.bad r996))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r872)) (.bad r1000)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r756)) (.bad r649))) (.bad r873))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r875)) (.bad r877)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1003)) (.bad r1005))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r876)) (.bad r874)) (.bad r1004))) (.bad r1002))) (.bad r1001)) (.bad r999)))
theorem valid2694 : node2694.valid ![0,6,6,0,0,0,0] ![0,6,6,4,3,2,2]=true := by decide +kernel
def node2695 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r994)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1114))) (.branch 6 1 (.branch 4 3 .skip (.bad r871)) (.bad r997))) (.bad r996)) (.bad r1113))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1355))) (.branch 5 2 (.branch 1 10 .skip (.bad r1446)) (.bad r1113))) (.bad r1237))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1354))) (.branch 1 9 (.branch 5 1 .skip (.bad r997)) (.bad r1356))) (.bad r994)) (.bad r1114))) (.bad r1238)) (.bad r1236)))
theorem valid2695 : node2695.valid ![0,7,6,0,0,0,0] ![0,10,6,0,3,2,2]=true := by decide +kernel
def node2696 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r872)) (.bad r1000)))) (.branch 5 1 (.branch 4 2 .skip (.bad r873)) (.bad r1115))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1005))) (.branch 3 3 (.branch 6 1 .skip (.bad r874)) (.bad r1117))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1003)) (.bad r1004)) (.bad r1118))) (.bad r1002)) (.bad r1116))) (.branch 4 2 (.branch 5 2 (.branch 3 4 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 3 3 .skip (.bad r1358))) (.branch 3 2 (.branch 1 10 .skip (.bad r1448)) (.bad r1243))) (.branch 3 2 (.branch 6 1 .skip (.bad r1115)) (.bad r1244))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 1 9 (.branch 3 3 .skip (.bad r1118)) (.bad r1357))) (.bad r1240)) (.bad r1241))) (.bad r1245)) (.bad r1239)) (.bad r1242))) (.bad r1001)) (.bad r999))
theorem valid2696 : node2696.valid ![0,7,6,1,0,0,0] ![0,10,6,4,3,2,2]=true := by decide +kernel
def node2697 : Tree := .branch 3 1 node2695 node2696
theorem valid2697 : node2697.valid ![0,7,6,0,0,0,0] ![0,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2695,valid2696⟩
def node2698 : Tree := .branch 1 7 node2694 node2697
theorem valid2698 : node2698.valid ![0,6,6,0,0,0,0] ![0,10,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2694,valid2697⟩
def node2699 : Tree := (.bad r1006)
theorem valid2699 : node2699.valid ![0,6,6,5,0,0,0] ![0,10,6,5,3,2,2]=true := by decide +kernel

end
end Profile60

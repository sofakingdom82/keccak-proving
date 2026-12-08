import Profile61Boxes28
import Profile61Rows0
import Profile61Rows1
import Profile61Rows2
import Profile61Rows24
import Profile61Rows28
import Profile61Rows29
import Profile61Rows30
import Profile61Rows37
import Profile61Rows5
import Profile61Rows7
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2610 : Tree := .branch 5 4 node2608 node2609
theorem valid2610 : node2610.valid ![0,0,2,4,0,0,0,0] ![5,0,2,10,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2608,valid2609⟩
def node2611 : Tree := (.bad r329)
theorem valid2611 : node2611.valid ![0,0,2,4,0,0,3,0] ![5,0,2,10,5,4,3,2]=true := by decide +kernel
def node2612 : Tree := .branch 6 3 node2610 node2611
theorem valid2612 : node2612.valid ![0,0,2,4,0,0,0,0] ![5,0,2,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2610,valid2611⟩
def node2613 : Tree := .branch 3 4 node2573 node2612
theorem valid2613 : node2613.valid ![0,0,2,3,0,0,0,0] ![5,0,2,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2573,valid2612⟩
def node2614 : Tree := (.bad r257)
theorem valid2614 : node2614.valid ![0,0,2,3,6,0,0,0] ![5,0,2,10,6,4,3,2]=true := by decide +kernel
def node2615 : Tree := .branch 4 6 node2613 node2614
theorem valid2615 : node2615.valid ![0,0,2,3,0,0,0,0] ![5,0,2,10,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2613,valid2614⟩
def node2616 : Tree := (.bad r248)
theorem valid2616 : node2616.valid ![0,0,2,3,0,0,0,3] ![5,0,2,10,6,4,3,3]=true := by decide +kernel
def node2617 : Tree := .branch 7 3 node2615 node2616
theorem valid2617 : node2617.valid ![0,0,2,3,0,0,0,0] ![5,0,2,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2615,valid2616⟩
def node2618 : Tree := .branch 3 3 node2560 node2617
theorem valid2618 : node2618.valid ![0,0,2,2,0,0,0,0] ![5,0,2,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2560,valid2617⟩
def node2619 : Tree := (.bad r240)
theorem valid2619 : node2619.valid ![0,0,2,2,0,5,0,0] ![5,0,2,10,6,5,3,3]=true := by decide +kernel
def node2620 : Tree := .branch 5 5 node2618 node2619
theorem valid2620 : node2620.valid ![0,0,2,2,0,0,0,0] ![5,0,2,10,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2618,valid2619⟩
def node2621 : Tree := (.bad r237)
theorem valid2621 : node2621.valid ![0,0,2,2,0,0,4,0] ![5,0,2,10,6,5,4,3]=true := by decide +kernel
def node2622 : Tree := .branch 6 4 node2620 node2621
theorem valid2622 : node2622.valid ![0,0,2,2,0,0,0,0] ![5,0,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2620,valid2621⟩
def node2623 : Tree := .branch 3 2 node2543 node2622
theorem valid2623 : node2623.valid ![0,0,2,1,0,0,0,0] ![5,0,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2543,valid2622⟩
def node2624 : Tree := (.bad r312)
theorem valid2624 : node2624.valid ![0,0,2,1,7,0,0,0] ![5,0,2,10,7,5,4,3]=true := by decide +kernel
def node2625 : Tree := .branch 4 7 node2623 node2624
theorem valid2625 : node2625.valid ![0,0,2,1,0,0,0,0] ![5,0,2,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2623,valid2624⟩
def node2626 : Tree := .branch 3 1 node2520 node2625
theorem valid2626 : node2626.valid ![0,0,2,0,0,0,0,0] ![5,0,2,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2520,valid2625⟩
def node2627 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r209))) (.bad r10)) (.bad r287))) (.bad r207)))
theorem valid2627 : node2627.valid ![0,1,2,0,0,0,0,0] ![0,1,2,0,0,5,4,3]=true := by decide +kernel
def node2628 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r209))) (.bad r10)) (.bad r287))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7)))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r288))) (.bad r209))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209)))) (.bad r10)) (.bad r287)))) (.bad r207)))
theorem valid2628 : node2628.valid ![1,1,2,0,0,0,0,0] ![5,1,2,0,0,5,4,3]=true := by decide +kernel
def node2629 : Tree := .branch 0 1 node2627 node2628
theorem valid2629 : node2629.valid ![0,1,2,0,0,0,0,0] ![5,1,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2627,valid2628⟩
def node2630 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r291)))) (.bad r24)))))
theorem valid2630 : node2630.valid ![0,1,2,0,1,0,0,0] ![5,1,2,0,1,4,3,3]=true := by decide +kernel
def node2631 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r222)) (.bad r299))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid2631 : node2631.valid ![0,1,2,0,2,0,0,0] ![0,1,2,0,7,4,3,2]=true := by decide +kernel
def node2632 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r39)) (.bad r294))) (.bad r38)) (.bad r215)))) (.bad r37))))
theorem valid2632 : node2632.valid ![1,1,2,0,2,0,0,0] ![5,1,2,0,2,4,3,2]=true := by decide +kernel
def node2633 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r222)) (.bad r299))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219)))
theorem valid2633 : node2633.valid ![1,1,2,0,3,0,0,0] ![1,1,2,0,7,3,2,2]=true := by decide +kernel
def node2634 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295))))
theorem valid2634 : node2634.valid ![2,1,2,0,3,0,0,0] ![5,1,2,0,3,3,2,2]=true := by decide +kernel
def node2635 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r222))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221)) (.bad r4448))) (.bad r57)) (.bad r298)))) (.bad r220)) (.bad r219))
theorem valid2635 : node2635.valid ![2,1,2,0,4,0,0,0] ![5,1,2,0,7,3,2,2]=true := by decide +kernel
def node2636 : Tree := .branch 4 4 node2634 node2635
theorem valid2636 : node2636.valid ![2,1,2,0,3,0,0,0] ![5,1,2,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2634,valid2635⟩
def node2637 : Tree := .branch 0 2 node2633 node2636
theorem valid2637 : node2637.valid ![1,1,2,0,3,0,0,0] ![5,1,2,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2633,valid2636⟩
def node2638 : Tree := (.bad r49)
theorem valid2638 : node2638.valid ![1,1,2,0,3,4,0,0] ![5,1,2,0,7,4,2,2]=true := by decide +kernel
def node2639 : Tree := .branch 5 4 node2637 node2638
theorem valid2639 : node2639.valid ![1,1,2,0,3,0,0,0] ![5,1,2,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2637,valid2638⟩
def node2640 : Tree := (.bad r217)
theorem valid2640 : node2640.valid ![1,1,2,0,3,0,3,0] ![5,1,2,0,7,4,3,2]=true := by decide +kernel
def node2641 : Tree := .branch 6 3 node2639 node2640
theorem valid2641 : node2641.valid ![1,1,2,0,3,0,0,0] ![5,1,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2639,valid2640⟩
def node2642 : Tree := .branch 4 3 node2632 node2641
theorem valid2642 : node2642.valid ![1,1,2,0,2,0,0,0] ![5,1,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2632,valid2641⟩
def node2643 : Tree := .branch 0 1 node2631 node2642
theorem valid2643 : node2643.valid ![0,1,2,0,2,0,0,0] ![5,1,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2631,valid2642⟩
def node2644 : Tree := (.bad r214)
theorem valid2644 : node2644.valid ![0,1,2,0,2,0,0,3] ![5,1,2,0,7,4,3,3]=true := by decide +kernel
def node2645 : Tree := .branch 7 3 node2643 node2644
theorem valid2645 : node2645.valid ![0,1,2,0,2,0,0,0] ![5,1,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2643,valid2644⟩
def node2646 : Tree := .branch 4 2 node2630 node2645
theorem valid2646 : node2646.valid ![0,1,2,0,1,0,0,0] ![5,1,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2630,valid2645⟩
def node2647 : Tree := (.bad r292)
theorem valid2647 : node2647.valid ![0,1,2,0,1,5,0,0] ![5,1,2,0,7,5,3,3]=true := by decide +kernel
def node2648 : Tree := .branch 5 5 node2646 node2647
theorem valid2648 : node2648.valid ![0,1,2,0,1,0,0,0] ![5,1,2,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2646,valid2647⟩
def node2649 : Tree := (.bad r289)
theorem valid2649 : node2649.valid ![0,1,2,0,1,0,4,0] ![5,1,2,0,7,5,4,3]=true := by decide +kernel
def node2650 : Tree := .branch 6 4 node2648 node2649
theorem valid2650 : node2650.valid ![0,1,2,0,1,0,0,0] ![5,1,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2648,valid2649⟩
def node2651 : Tree := .branch 4 1 node2629 node2650
theorem valid2651 : node2651.valid ![0,1,2,0,0,0,0,0] ![5,1,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2629,valid2650⟩
def node2652 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r288))) (.bad r209))) (.bad r10)) (.bad r287))) (.bad r207)))
theorem valid2652 : node2652.valid ![0,2,2,0,0,0,0,0] ![0,2,2,0,0,5,4,3]=true := by decide +kernel
def node2653 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r288))) (.bad r209))) (.bad r10)) (.bad r287))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209)))) (.bad r10)) (.bad r287)))) (.bad r207)))
theorem valid2653 : node2653.valid ![1,2,2,0,0,0,0,0] ![5,2,2,0,0,5,4,3]=true := by decide +kernel
def node2654 : Tree := .branch 0 1 node2652 node2653
theorem valid2654 : node2654.valid ![0,2,2,0,0,0,0,0] ![5,2,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2652,valid2653⟩
def node2655 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24)))
theorem valid2655 : node2655.valid ![0,2,2,0,1,0,0,0] ![0,2,2,0,1,4,3,3]=true := by decide +kernel
def node2656 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r26)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 4 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22)))) (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r27)) (.bad r213))) (.bad r291))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r291)))) (.bad r24))))
theorem valid2656 : node2656.valid ![1,2,2,0,1,0,0,0] ![5,2,2,0,1,4,3,3]=true := by decide +kernel
def node2657 : Tree := .branch 0 1 node2655 node2656
theorem valid2657 : node2657.valid ![0,2,2,0,1,0,0,0] ![5,2,2,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2655,valid2656⟩
def node2658 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 4 6 (.branch 6 1 .skip (.bad r221)) (.bad r896))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid2658 : node2658.valid ![0,2,2,0,2,0,0,0] ![0,2,2,0,7,4,3,2]=true := by decide +kernel
def node2659 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))) (.bad r37)))
theorem valid2659 : node2659.valid ![1,2,2,0,2,0,0,0] ![1,2,2,0,2,4,3,2]=true := by decide +kernel
def node2660 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r39))) (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215))))) (.bad r4540))) (.bad r37)))
theorem valid2660 : node2660.valid ![2,2,2,0,2,0,0,0] ![5,2,2,0,2,4,3,2]=true := by decide +kernel
def node2661 : Tree := .branch 0 2 node2659 node2660
theorem valid2661 : node2661.valid ![1,2,2,0,2,0,0,0] ![5,2,2,0,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2659,valid2660⟩
def node2662 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r896))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219)))
theorem valid2662 : node2662.valid ![1,2,2,0,3,0,0,0] ![1,2,2,0,7,3,2,2]=true := by decide +kernel
def node2663 : Tree := (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r57)) (.bad r221)) (.bad r299))) (.bad r298))) (.branch 6 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r53)) (.bad r58))) (.bad r222)) (.bad r297))) (.bad r220)) (.bad r219)))
theorem valid2663 : node2663.valid ![2,2,2,0,3,0,0,0] ![2,2,2,0,6,3,2,2]=true := by decide +kernel
def node2664 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r296))) (.branch 5 2 (.branch 7 1 .skip (.bad r218)) (.bad r4541))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r896)))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r4543))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r4542)))
theorem valid2664 : node2664.valid ![3,2,2,0,3,0,0,0] ![5,2,2,0,6,3,2,2]=true := by decide +kernel
def node2665 : Tree := .branch 0 3 node2663 node2664
theorem valid2665 : node2665.valid ![2,2,2,0,3,0,0,0] ![5,2,2,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2663,valid2664⟩
def node2666 : Tree := (.bad r3707)
theorem valid2666 : node2666.valid ![2,2,2,0,7,0,0,0] ![5,2,2,0,7,3,2,2]=true := by decide +kernel
def node2667 : Tree := .branch 4 7 node2665 node2666
theorem valid2667 : node2667.valid ![2,2,2,0,3,0,0,0] ![5,2,2,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2665,valid2666⟩
def node2668 : Tree := .branch 0 2 node2662 node2667
theorem valid2668 : node2668.valid ![1,2,2,0,3,0,0,0] ![5,2,2,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2662,valid2667⟩
def node2669 : Tree := (.bad r49)
theorem valid2669 : node2669.valid ![1,2,2,0,3,4,0,0] ![5,2,2,0,7,4,2,2]=true := by decide +kernel
def node2670 : Tree := .branch 5 4 node2668 node2669
theorem valid2670 : node2670.valid ![1,2,2,0,3,0,0,0] ![5,2,2,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2668,valid2669⟩
def node2671 : Tree := (.bad r217)
theorem valid2671 : node2671.valid ![1,2,2,0,3,0,3,0] ![5,2,2,0,7,4,3,2]=true := by decide +kernel
def node2672 : Tree := .branch 6 3 node2670 node2671
theorem valid2672 : node2672.valid ![1,2,2,0,3,0,0,0] ![5,2,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2670,valid2671⟩
def node2673 : Tree := .branch 4 3 node2661 node2672
theorem valid2673 : node2673.valid ![1,2,2,0,2,0,0,0] ![5,2,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2661,valid2672⟩
def node2674 : Tree := .branch 0 1 node2658 node2673
theorem valid2674 : node2674.valid ![0,2,2,0,2,0,0,0] ![5,2,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2658,valid2673⟩
def node2675 : Tree := (.bad r214)
theorem valid2675 : node2675.valid ![0,2,2,0,2,0,0,3] ![5,2,2,0,7,4,3,3]=true := by decide +kernel
def node2676 : Tree := .branch 7 3 node2674 node2675
theorem valid2676 : node2676.valid ![0,2,2,0,2,0,0,0] ![5,2,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2674,valid2675⟩
def node2677 : Tree := .branch 4 2 node2657 node2676
theorem valid2677 : node2677.valid ![0,2,2,0,1,0,0,0] ![5,2,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2657,valid2676⟩
def node2678 : Tree := (.bad r292)
theorem valid2678 : node2678.valid ![0,2,2,0,1,5,0,0] ![5,2,2,0,7,5,3,3]=true := by decide +kernel
def node2679 : Tree := .branch 5 5 node2677 node2678
theorem valid2679 : node2679.valid ![0,2,2,0,1,0,0,0] ![5,2,2,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2677,valid2678⟩
def node2680 : Tree := (.bad r289)
theorem valid2680 : node2680.valid ![0,2,2,0,1,0,4,0] ![5,2,2,0,7,5,4,3]=true := by decide +kernel
def node2681 : Tree := .branch 6 4 node2679 node2680
theorem valid2681 : node2681.valid ![0,2,2,0,1,0,0,0] ![5,2,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2679,valid2680⟩
def node2682 : Tree := .branch 4 1 node2654 node2681
theorem valid2682 : node2682.valid ![0,2,2,0,0,0,0,0] ![5,2,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2654,valid2681⟩
def node2683 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209))) (.bad r10)) (.bad r287))) (.bad r207)))
theorem valid2683 : node2683.valid ![0,3,2,0,0,0,0,0] ![0,3,2,0,0,5,4,3]=true := by decide +kernel
def node2684 : Tree := (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4))))
theorem valid2684 : node2684.valid ![1,3,2,0,0,0,0,0] ![5,3,2,0,0,0,4,3]=true := by decide +kernel
def node2685 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209))) (.bad r10)) (.bad r287))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r288))) (.bad r209))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r288))) (.bad r209)) (.bad r4629)))) (.bad r10)) (.bad r287)))) (.bad r207))
theorem valid2685 : node2685.valid ![1,3,2,0,0,1,0,0] ![5,3,2,0,0,5,4,3]=true := by decide +kernel
def node2686 : Tree := .branch 5 1 node2684 node2685
theorem valid2686 : node2686.valid ![1,3,2,0,0,0,0,0] ![5,3,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2684,valid2685⟩
def node2687 : Tree := .branch 0 1 node2683 node2686
theorem valid2687 : node2687.valid ![0,3,2,0,0,0,0,0] ![5,3,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2683,valid2686⟩
def node2688 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r27)) (.bad r213))) (.bad r291))) (.bad r24)))
theorem valid2688 : node2688.valid ![0,3,2,0,1,0,0,0] ![0,3,2,0,1,4,3,3]=true := by decide +kernel
def node2689 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r38)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r1095))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r896))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r1097))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r1096))) (.bad r217))) (.bad r1094)) (.bad r214))
theorem valid2689 : node2689.valid ![0,3,2,0,2,0,0,0] ![0,3,2,0,6,4,3,3]=true := by decide +kernel
def node2690 : Tree := .branch 4 2 node2688 node2689
theorem valid2690 : node2690.valid ![0,3,2,0,1,0,0,0] ![0,3,2,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2688,valid2689⟩
def node2691 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r291))) (.bad r24))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r291))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r4632))) (.bad r291))) (.bad r4631))) (.bad r24))))
theorem valid2691 : node2691.valid ![1,3,2,0,1,0,0,0] ![5,3,2,0,1,4,3,3]=true := by decide +kernel
def node2692 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r1095))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r298))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r1097))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r1096))) (.bad r217)))
theorem valid2692 : node2692.valid ![1,3,2,0,2,0,0,0] ![1,3,2,0,6,3,3,2]=true := by decide +kernel
def node2693 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r293)))) (.bad r4633))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r4634))))
theorem valid2693 : node2693.valid ![2,3,2,0,2,0,0,0] ![5,3,2,0,2,3,3,2]=true := by decide +kernel
def node2694 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r896)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1097)) (.bad r3803))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r3802))) (.bad r219)) (.bad r1096)))
theorem valid2694 : node2694.valid ![2,3,2,0,3,0,0,0] ![2,3,2,0,6,2,2,2]=true := by decide +kernel
def node2695 : Tree := (.branch 4 4 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r218))) (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r1095))) (.bad r45)) (.bad r295))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r1095)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.bad r6737)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r896)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1097)) (.bad r3803))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r3802))) (.bad r219)) (.bad r1096)))
theorem valid2695 : node2695.valid ![3,3,2,0,3,0,0,0] ![5,3,2,0,6,2,2,2]=true := by decide +kernel
def node2696 : Tree := .branch 0 3 node2694 node2695
theorem valid2696 : node2696.valid ![2,3,2,0,3,0,0,0] ![5,3,2,0,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2694,valid2695⟩
def node2697 : Tree := (.bad r217)
theorem valid2697 : node2697.valid ![2,3,2,0,3,0,3,0] ![5,3,2,0,6,2,3,2]=true := by decide +kernel
def node2698 : Tree := .branch 6 3 node2696 node2697
theorem valid2698 : node2698.valid ![2,3,2,0,3,0,0,0] ![5,3,2,0,6,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2696,valid2697⟩
def node2699 : Tree := (.bad r3801)
theorem valid2699 : node2699.valid ![2,3,2,0,3,3,0,0] ![5,3,2,0,6,3,3,2]=true := by decide +kernel

end
end Profile61

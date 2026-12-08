import Profile61Boxes40
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows24
import Profile61Rows29
import Profile61Rows32
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows6
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3690 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r398)) (.bad r400)))) (.branch 4 2 (.branch 5 1 .skip (.bad r731)) (.bad r3641))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r3640))) (.bad r331)) (.bad r730)))
theorem valid3690 : node3690.valid ![2,1,3,4,0,0,0,0] ![2,1,3,4,3,2,2,2]=true := by decide +kernel
def node3691 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r330))) (.branch 6 1 (.branch 7 1 .skip (.bad r396)) (.bad r729))) (.bad r259)) (.bad r395))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.bad r6477)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r398)) (.bad r400)))) (.branch 4 2 (.branch 5 1 .skip (.bad r731)) (.bad r3641))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r3640))) (.bad r331)) (.bad r730)))
theorem valid3691 : node3691.valid ![3,1,3,4,0,0,0,0] ![5,1,3,4,3,2,2,2]=true := by decide +kernel
def node3692 : Tree := .branch 0 3 node3690 node3691
theorem valid3692 : node3692.valid ![2,1,3,4,0,0,0,0] ![5,1,3,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3690,valid3691⟩
def node3693 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r404))) (.branch 5 1 (.branch 4 2 .skip (.bad r405)) (.bad r3643))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r403))) (.bad r406)) (.bad r733))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r413)) (.bad r2605)))) (.branch 3 7 (.branch 4 1 .skip (.bad r410)) (.bad r737))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r736)) (.bad r2659))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r415)) (.bad r408)) (.bad r409)) (.bad r2658))) (.bad r735)))
theorem valid3693 : node3693.valid ![2,1,3,5,0,0,0,0] ![2,1,3,8,2,2,1,1]=true := by decide +kernel
def node3694 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r734)))) (.branch 5 1 (.branch 4 2 .skip (.bad r405)) (.bad r3643))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r403)) (.bad r5196))) (.bad r406)) (.bad r733))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.branch 3 7 (.branch 0 5 .skip (.bad r6324)) (.bad r413))) (.bad r2605))) (.branch 3 7 (.branch 4 1 .skip (.bad r410)) (.bad r737))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r736)) (.bad r2659))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 3 8 (.branch 0 5 .skip (.bad r6325)) (.bad r415))) (.bad r408)) (.bad r409)) (.bad r2658))) (.bad r735)))
theorem valid3694 : node3694.valid ![3,1,3,5,0,0,0,0] ![5,1,3,8,2,2,1,1]=true := by decide +kernel
def node3695 : Tree := .branch 0 3 node3693 node3694
theorem valid3695 : node3695.valid ![2,1,3,5,0,0,0,0] ![5,1,3,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3693,valid3694⟩
def node3696 : Tree := (.bad r2657)
theorem valid3696 : node3696.valid ![2,1,3,5,3,0,0,0] ![5,1,3,8,3,2,1,1]=true := by decide +kernel
def node3697 : Tree := .branch 4 3 node3695 node3696
theorem valid3697 : node3697.valid ![2,1,3,5,0,0,0,0] ![5,1,3,8,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3695,valid3696⟩
def node3698 : Tree := (.bad r401)
theorem valid3698 : node3698.valid ![2,1,3,5,0,0,0,2] ![5,1,3,8,3,2,1,2]=true := by decide +kernel
def node3699 : Tree := .branch 7 2 node3697 node3698
theorem valid3699 : node3699.valid ![2,1,3,5,0,0,0,0] ![5,1,3,8,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3697,valid3698⟩
def node3700 : Tree := (.bad r3642)
theorem valid3700 : node3700.valid ![2,1,3,5,0,0,2,0] ![5,1,3,8,3,2,2,2]=true := by decide +kernel
def node3701 : Tree := .branch 6 2 node3699 node3700
theorem valid3701 : node3701.valid ![2,1,3,5,0,0,0,0] ![5,1,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3699,valid3700⟩
def node3702 : Tree := .branch 3 5 node3692 node3701
theorem valid3702 : node3702.valid ![2,1,3,4,0,0,0,0] ![5,1,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3692,valid3701⟩
def node3703 : Tree := (.bad r3639)
theorem valid3703 : node3703.valid ![2,1,3,4,0,3,0,0] ![5,1,3,8,3,3,2,2]=true := by decide +kernel
def node3704 : Tree := .branch 5 3 node3702 node3703
theorem valid3704 : node3704.valid ![2,1,3,4,0,0,0,0] ![5,1,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3702,valid3703⟩
def node3705 : Tree := .branch 0 2 node3689 node3704
theorem valid3705 : node3705.valid ![1,1,3,4,0,0,0,0] ![5,1,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3689,valid3704⟩
def node3706 : Tree := (.bad r732)
theorem valid3706 : node3706.valid ![1,1,3,4,4,0,0,0] ![5,1,3,8,4,3,2,2]=true := by decide +kernel
def node3707 : Tree := .branch 4 4 node3705 node3706
theorem valid3707 : node3707.valid ![1,1,3,4,0,0,0,0] ![5,1,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3705,valid3706⟩
def node3708 : Tree := (.bad r329)
theorem valid3708 : node3708.valid ![1,1,3,4,0,0,3,0] ![5,1,3,8,4,3,3,2]=true := by decide +kernel
def node3709 : Tree := .branch 6 3 node3707 node3708
theorem valid3709 : node3709.valid ![1,1,3,4,0,0,0,0] ![5,1,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3707,valid3708⟩
def node3710 : Tree := .branch 3 4 node3686 node3709
theorem valid3710 : node3710.valid ![1,1,3,3,0,0,0,0] ![5,1,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3686,valid3709⟩
def node3711 : Tree := .branch 0 1 node3681 node3710
theorem valid3711 : node3711.valid ![0,1,3,3,0,0,0,0] ![5,1,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3681,valid3710⟩
def node3712 : Tree := (.bad r394)
theorem valid3712 : node3712.valid ![0,1,3,3,5,0,0,0] ![5,1,3,8,5,3,3,2]=true := by decide +kernel
def node3713 : Tree := .branch 4 5 node3711 node3712
theorem valid3713 : node3713.valid ![0,1,3,3,0,0,0,0] ![5,1,3,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3711,valid3712⟩
def node3714 : Tree := (.bad r389)
theorem valid3714 : node3714.valid ![0,1,3,3,0,4,0,0] ![5,1,3,8,5,4,3,2]=true := by decide +kernel
def node3715 : Tree := .branch 5 4 node3713 node3714
theorem valid3715 : node3715.valid ![0,1,3,3,0,0,0,0] ![5,1,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3713,valid3714⟩
def node3716 : Tree := .branch 3 3 node3672 node3715
theorem valid3716 : node3716.valid ![0,1,3,2,0,0,0,0] ![5,1,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3672,valid3715⟩
def node3717 : Tree := (.bad r386)
theorem valid3717 : node3717.valid ![0,1,3,2,6,0,0,0] ![5,1,3,8,6,4,3,2]=true := by decide +kernel
def node3718 : Tree := .branch 4 6 node3716 node3717
theorem valid3718 : node3718.valid ![0,1,3,2,0,0,0,0] ![5,1,3,8,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3716,valid3717⟩
def node3719 : Tree := (.bad r377)
theorem valid3719 : node3719.valid ![0,1,3,2,0,0,0,3] ![5,1,3,8,6,4,3,3]=true := by decide +kernel
def node3720 : Tree := .branch 7 3 node3718 node3719
theorem valid3720 : node3720.valid ![0,1,3,2,0,0,0,0] ![5,1,3,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3718,valid3719⟩
def node3721 : Tree := .branch 3 2 node3659 node3720
theorem valid3721 : node3721.valid ![0,1,3,1,0,0,0,0] ![5,1,3,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3659,valid3720⟩
def node3722 : Tree := (.bad r369)
theorem valid3722 : node3722.valid ![0,1,3,1,0,5,0,0] ![5,1,3,8,6,5,3,3]=true := by decide +kernel
def node3723 : Tree := .branch 5 5 node3721 node3722
theorem valid3723 : node3723.valid ![0,1,3,1,0,0,0,0] ![5,1,3,8,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3721,valid3722⟩
def node3724 : Tree := (.bad r366)
theorem valid3724 : node3724.valid ![0,1,3,1,0,0,4,0] ![5,1,3,8,6,5,4,3]=true := by decide +kernel
def node3725 : Tree := .branch 6 4 node3723 node3724
theorem valid3725 : node3725.valid ![0,1,3,1,0,0,0,0] ![5,1,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3723,valid3724⟩
def node3726 : Tree := .branch 3 1 node3636 node3725
theorem valid3726 : node3726.valid ![0,1,3,0,0,0,0,0] ![5,1,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3636,valid3725⟩
def node3727 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3727 : node3727.valid ![0,2,3,0,0,0,0,0] ![0,2,3,0,0,5,4,3]=true := by decide +kernel
def node3728 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355))) (.bad r287))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r356))) (.branch 5 4 (.branch 7 1 .skip (.bad r288)) (.bad r4556))) (.bad r209)) (.bad r355)))) (.bad r287)))) (.bad r207)) (.bad r354)))
theorem valid3728 : node3728.valid ![1,2,3,0,0,0,0,0] ![5,2,3,0,0,5,4,3]=true := by decide +kernel
def node3729 : Tree := .branch 0 1 node3727 node3728
theorem valid3729 : node3729.valid ![0,2,3,0,0,0,0,0] ![5,2,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3727,valid3728⟩
def node3730 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291))) (.bad r24)) (.bad r357))) (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r294))) (.bad r360))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r45)) (.bad r296))) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r298))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r919))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r918))) (.bad r219)) (.bad r363))) (.bad r217)) (.bad r917))) (.bad r361)) (.bad r214)))
theorem valid3730 : node3730.valid ![0,2,3,0,1,0,0,0] ![0,2,3,0,6,4,3,3]=true := by decide +kernel
def node3731 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291))) (.bad r24)) (.bad r357))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 7 1 (.branch 5 4 .skip (.bad r213)) (.bad r358))) (.bad r291)) (.bad r4557)))) (.bad r24)) (.bad r357))))
theorem valid3731 : node3731.valid ![1,2,3,0,1,0,0,0] ![5,2,3,0,1,4,3,3]=true := by decide +kernel
def node3732 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r215))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r360))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r365)))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r919))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r918))) (.bad r219)) (.bad r363))) (.bad r217)) (.bad r917)))
theorem valid3732 : node3732.valid ![1,2,3,0,2,0,0,0] ![1,2,3,0,6,3,3,2]=true := by decide +kernel
def node3733 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r360))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r4560))) (.bad r360))) (.bad r4559)))
theorem valid3733 : node3733.valid ![2,2,3,0,2,0,0,0] ![5,2,3,0,2,3,3,2]=true := by decide +kernel
def node3734 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r3719))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r918))) (.bad r219)) (.bad r363)) (.bad r3718))) (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r919))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r3719))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r918))) (.bad r363)) (.bad r3718))) (.bad r4561))) (.bad r217)) (.bad r917))
theorem valid3734 : node3734.valid ![2,2,3,0,3,0,0,0] ![5,2,3,0,6,3,3,2]=true := by decide +kernel
def node3735 : Tree := .branch 4 3 node3733 node3734
theorem valid3735 : node3735.valid ![2,2,3,0,2,0,0,0] ![5,2,3,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3733,valid3734⟩
def node3736 : Tree := .branch 0 2 node3732 node3735
theorem valid3736 : node3736.valid ![1,2,3,0,2,0,0,0] ![5,2,3,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3732,valid3735⟩
def node3737 : Tree := (.bad r361)
theorem valid3737 : node3737.valid ![1,2,3,0,2,4,0,0] ![5,2,3,0,6,4,3,2]=true := by decide +kernel
def node3738 : Tree := .branch 5 4 node3736 node3737
theorem valid3738 : node3738.valid ![1,2,3,0,2,0,0,0] ![5,2,3,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3736,valid3737⟩
def node3739 : Tree := (.bad r214)
theorem valid3739 : node3739.valid ![1,2,3,0,2,0,0,3] ![5,2,3,0,6,4,3,3]=true := by decide +kernel
def node3740 : Tree := .branch 7 3 node3738 node3739
theorem valid3740 : node3740.valid ![1,2,3,0,2,0,0,0] ![5,2,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3738,valid3739⟩
def node3741 : Tree := .branch 4 2 node3731 node3740
theorem valid3741 : node3741.valid ![1,2,3,0,1,0,0,0] ![5,2,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3731,valid3740⟩
def node3742 : Tree := .branch 0 1 node3730 node3741
theorem valid3742 : node3742.valid ![0,2,3,0,1,0,0,0] ![5,2,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3730,valid3741⟩
def node3743 : Tree := (.bad r292)
theorem valid3743 : node3743.valid ![0,2,3,0,1,5,0,0] ![5,2,3,0,6,5,3,3]=true := by decide +kernel
def node3744 : Tree := .branch 5 5 node3742 node3743
theorem valid3744 : node3744.valid ![0,2,3,0,1,0,0,0] ![5,2,3,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3742,valid3743⟩
def node3745 : Tree := (.bad r289)
theorem valid3745 : node3745.valid ![0,2,3,0,1,0,4,0] ![5,2,3,0,6,5,4,3]=true := by decide +kernel
def node3746 : Tree := .branch 6 4 node3744 node3745
theorem valid3746 : node3746.valid ![0,2,3,0,1,0,0,0] ![5,2,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3744,valid3745⟩
def node3747 : Tree := .branch 4 1 node3729 node3746
theorem valid3747 : node3747.valid ![0,2,3,0,0,0,0,0] ![5,2,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3729,valid3746⟩
def node3748 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r70)) (.bad r302))) (.bad r368))) (.bad r225)))
theorem valid3748 : node3748.valid ![0,2,3,1,0,0,0,0] ![0,2,3,1,0,4,3,3]=true := by decide +kernel
def node3749 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r78)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r921))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r723))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r923))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r922))) (.bad r306))) (.bad r920)) (.bad r303))
theorem valid3749 : node3749.valid ![0,2,3,1,1,0,0,0] ![0,2,3,1,5,4,3,3]=true := by decide +kernel
def node3750 : Tree := .branch 4 1 node3748 node3749
theorem valid3750 : node3750.valid ![0,2,3,1,0,0,0,0] ![0,2,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3748,valid3749⟩
def node3751 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r226))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r368))) (.bad r225))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r368))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r4563))) (.bad r368))) (.bad r4562))) (.bad r225))))
theorem valid3751 : node3751.valid ![1,2,3,1,0,0,0,0] ![5,2,3,1,0,4,3,3]=true := by decide +kernel
def node3752 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r921))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r375))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r923))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r922))) (.bad r306)))
theorem valid3752 : node3752.valid ![1,2,3,1,1,0,0,0] ![1,2,3,1,5,3,3,2]=true := by decide +kernel
def node3753 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r370)))) (.bad r4564))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r4565))))
theorem valid3753 : node3753.valid ![2,2,3,1,1,0,0,0] ![5,2,3,1,1,3,3,2]=true := by decide +kernel
def node3754 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r723)))) (.branch 4 4 (.branch 5 1 .skip (.bad r923)) (.bad r3722))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r3721))) (.bad r308)) (.bad r922)))
theorem valid3754 : node3754.valid ![2,2,3,1,2,0,0,0] ![2,2,3,1,5,2,2,2]=true := by decide +kernel
def node3755 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r307))) (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r921))) (.bad r231)) (.bad r372))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.bad r6615)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r723)))) (.branch 4 4 (.branch 5 1 .skip (.bad r923)) (.bad r3722))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r3721))) (.bad r308)) (.bad r922)))
theorem valid3755 : node3755.valid ![3,2,3,1,2,0,0,0] ![5,2,3,1,5,2,2,2]=true := by decide +kernel
def node3756 : Tree := .branch 0 3 node3754 node3755
theorem valid3756 : node3756.valid ![2,2,3,1,2,0,0,0] ![5,2,3,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3754,valid3755⟩
def node3757 : Tree := (.bad r306)
theorem valid3757 : node3757.valid ![2,2,3,1,2,0,3,0] ![5,2,3,1,5,2,3,2]=true := by decide +kernel
def node3758 : Tree := .branch 6 3 node3756 node3757
theorem valid3758 : node3758.valid ![2,2,3,1,2,0,0,0] ![5,2,3,1,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3756,valid3757⟩
def node3759 : Tree := (.bad r3720)
theorem valid3759 : node3759.valid ![2,2,3,1,2,3,0,0] ![5,2,3,1,5,3,3,2]=true := by decide +kernel
def node3760 : Tree := .branch 5 3 node3758 node3759
theorem valid3760 : node3760.valid ![2,2,3,1,2,0,0,0] ![5,2,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3758,valid3759⟩
def node3761 : Tree := .branch 4 2 node3753 node3760
theorem valid3761 : node3761.valid ![2,2,3,1,1,0,0,0] ![5,2,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3753,valid3760⟩
def node3762 : Tree := .branch 0 2 node3752 node3761
theorem valid3762 : node3762.valid ![1,2,3,1,1,0,0,0] ![5,2,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3752,valid3761⟩
def node3763 : Tree := (.bad r920)
theorem valid3763 : node3763.valid ![1,2,3,1,1,4,0,0] ![5,2,3,1,5,4,3,2]=true := by decide +kernel
def node3764 : Tree := .branch 5 4 node3762 node3763
theorem valid3764 : node3764.valid ![1,2,3,1,1,0,0,0] ![5,2,3,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3762,valid3763⟩
def node3765 : Tree := (.bad r303)
theorem valid3765 : node3765.valid ![1,2,3,1,1,0,0,3] ![5,2,3,1,5,4,3,3]=true := by decide +kernel
def node3766 : Tree := .branch 7 3 node3764 node3765
theorem valid3766 : node3766.valid ![1,2,3,1,1,0,0,0] ![5,2,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3764,valid3765⟩
def node3767 : Tree := .branch 4 1 node3751 node3766
theorem valid3767 : node3767.valid ![1,2,3,1,0,0,0,0] ![5,2,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3751,valid3766⟩
def node3768 : Tree := .branch 0 1 node3750 node3767
theorem valid3768 : node3768.valid ![0,2,3,1,0,0,0,0] ![5,2,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3750,valid3767⟩
def node3769 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r925))) (.bad r239)) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r927))) (.bad r316)) (.bad r926))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r928))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r725))) (.branch 4 4 (.branch 7 1 .skip (.bad r320)) (.bad r929))) (.bad r319)) (.bad r724))) (.bad r383)) (.bad r382))) (.bad r317)) (.bad r380)))
theorem valid3769 : node3769.valid ![0,2,3,2,0,0,0,0] ![0,2,3,2,5,4,3,2]=true := by decide +kernel
def node3770 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r925))) (.bad r239)) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r927))) (.bad r316)) (.bad r926))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r319)) (.bad r384)) (.bad r725))) (.bad r724))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r244)) (.bad r320))) (.bad r385)) (.bad r928))) (.bad r383)) (.bad r382))) (.bad r317)) (.bad r380)))
theorem valid3770 : node3770.valid ![1,2,3,2,0,0,0,0] ![1,2,3,2,4,4,3,2]=true := by decide +kernel
def node3771 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313)))
theorem valid3771 : node3771.valid ![2,2,3,2,0,0,0,0] ![2,2,3,2,0,3,3,2]=true := by decide +kernel
def node3772 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r314))) (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r925))) (.bad r239)) (.bad r378))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r6618)))) (.bad r313)))
theorem valid3772 : node3772.valid ![3,2,3,2,0,0,0,0] ![5,2,3,2,0,3,3,2]=true := by decide +kernel
def node3773 : Tree := .branch 0 3 node3771 node3772
theorem valid3773 : node3773.valid ![2,2,3,2,0,0,0,0] ![5,2,3,2,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3771,valid3772⟩
def node3774 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r927)) (.bad r3724))) (.bad r316)) (.bad r926))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r724))) (.branch 5 1 (.branch 4 4 .skip (.bad r385)) (.bad r3726))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r384))) (.bad r725)) (.bad r928))) (.bad r383)) (.bad r382)) (.bad r3725)))
theorem valid3774 : node3774.valid ![2,2,3,2,1,0,0,0] ![2,2,3,2,4,3,2,2]=true := by decide +kernel
def node3775 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r927))) (.branch 5 2 (.branch 7 1 .skip (.bad r381)) (.bad r3724))) (.bad r316)) (.bad r926))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r724)) (.bad r929)))) (.branch 5 1 (.branch 4 4 .skip (.bad r385)) (.bad r3726))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r384)) (.bad r5295))) (.bad r725)) (.bad r928))) (.bad r383)) (.bad r382)) (.bad r3725)))
theorem valid3775 : node3775.valid ![3,2,3,2,1,0,0,0] ![5,2,3,2,4,3,2,2]=true := by decide +kernel
def node3776 : Tree := .branch 0 3 node3774 node3775
theorem valid3776 : node3776.valid ![2,2,3,2,1,0,0,0] ![5,2,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3774,valid3775⟩
def node3777 : Tree := (.bad r380)
theorem valid3777 : node3777.valid ![2,2,3,2,1,0,3,0] ![5,2,3,2,4,3,3,2]=true := by decide +kernel
def node3778 : Tree := .branch 6 3 node3776 node3777
theorem valid3778 : node3778.valid ![2,2,3,2,1,0,0,0] ![5,2,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3776,valid3777⟩
def node3779 : Tree := .branch 4 1 node3773 node3778
theorem valid3779 : node3779.valid ![2,2,3,2,0,0,0,0] ![5,2,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3773,valid3778⟩

end
end Profile61

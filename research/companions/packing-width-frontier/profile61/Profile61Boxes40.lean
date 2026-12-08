import Profile61Boxes39
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows29
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3600 : Tree := (.bad r386)
theorem valid3600 : node3600.valid ![0,0,3,2,6,0,0,0] ![5,0,3,10,6,4,3,2]=true := by decide +kernel
def node3601 : Tree := .branch 4 6 node3599 node3600
theorem valid3601 : node3601.valid ![0,0,3,2,0,0,0,0] ![5,0,3,10,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3599,valid3600⟩
def node3602 : Tree := (.bad r377)
theorem valid3602 : node3602.valid ![0,0,3,2,0,0,0,3] ![5,0,3,10,6,4,3,3]=true := by decide +kernel
def node3603 : Tree := .branch 7 3 node3601 node3602
theorem valid3603 : node3603.valid ![0,0,3,2,0,0,0,0] ![5,0,3,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3601,valid3602⟩
def node3604 : Tree := .branch 3 2 node3542 node3603
theorem valid3604 : node3604.valid ![0,0,3,1,0,0,0,0] ![5,0,3,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3542,valid3603⟩
def node3605 : Tree := (.bad r312)
theorem valid3605 : node3605.valid ![0,0,3,1,7,0,0,0] ![5,0,3,10,7,4,3,3]=true := by decide +kernel
def node3606 : Tree := .branch 4 7 node3604 node3605
theorem valid3606 : node3606.valid ![0,0,3,1,0,0,0,0] ![5,0,3,10,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3604,valid3605⟩
def node3607 : Tree := (.bad r369)
theorem valid3607 : node3607.valid ![0,0,3,1,0,5,0,0] ![5,0,3,10,7,5,3,3]=true := by decide +kernel
def node3608 : Tree := .branch 5 5 node3606 node3607
theorem valid3608 : node3608.valid ![0,0,3,1,0,0,0,0] ![5,0,3,10,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3606,valid3607⟩
def node3609 : Tree := (.bad r366)
theorem valid3609 : node3609.valid ![0,0,3,1,0,0,4,0] ![5,0,3,10,7,5,4,3]=true := by decide +kernel
def node3610 : Tree := .branch 6 4 node3608 node3609
theorem valid3610 : node3610.valid ![0,0,3,1,0,0,0,0] ![5,0,3,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3608,valid3609⟩
def node3611 : Tree := .branch 3 1 node3525 node3610
theorem valid3611 : node3611.valid ![0,0,3,0,0,0,0,0] ![5,0,3,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3525,valid3610⟩
def node3612 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3612 : node3612.valid ![0,1,3,0,0,0,0,0] ![0,1,3,0,0,5,4,3]=true := by decide +kernel
def node3613 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355)))) (.bad r287)))) (.bad r207)) (.bad r354)))
theorem valid3613 : node3613.valid ![1,1,3,0,0,0,0,0] ![5,1,3,0,0,5,4,3]=true := by decide +kernel
def node3614 : Tree := .branch 0 1 node3612 node3613
theorem valid3614 : node3614.valid ![0,1,3,0,0,0,0,0] ![5,1,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3612,valid3613⟩
def node3615 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r213)) (.bad r358))) (.bad r291))) (.bad r24)) (.bad r357))) (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r215))) (.bad r294))) (.bad r360))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364))) (.branch 7 1 (.branch 4 6 (.branch 5 2 .skip (.bad r54)) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r363))) (.bad r217))) (.bad r361)) (.bad r214)))
theorem valid3615 : node3615.valid ![0,1,3,0,1,0,0,0] ![0,1,3,0,6,4,3,3]=true := by decide +kernel
def node3616 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r213)) (.bad r358))) (.bad r291))) (.bad r24)) (.bad r357))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291)))) (.bad r24)) (.bad r357))))
theorem valid3616 : node3616.valid ![1,1,3,0,1,0,0,0] ![5,1,3,0,1,4,3,3]=true := by decide +kernel
def node3617 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r36)) (.bad r215))) (.bad r294))) (.bad r360))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r365))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r364))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r363))) (.bad r217)))
theorem valid3617 : node3617.valid ![1,1,3,0,2,0,0,0] ![1,1,3,0,6,3,3,2]=true := by decide +kernel
def node3618 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r294))) (.bad r360))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r360))))
theorem valid3618 : node3618.valid ![2,1,3,0,2,0,0,0] ![5,1,3,0,2,3,3,2]=true := by decide +kernel
def node3619 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r298))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r364))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r220)) (.bad r219)) (.bad r363)))
theorem valid3619 : node3619.valid ![2,1,3,0,3,0,0,0] ![2,1,3,0,6,3,2,2]=true := by decide +kernel
def node3620 : Tree := (.branch 5 3 (.branch 4 4 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r218)) (.bad r296))) (.bad r295))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r218))) (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r365)))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r4464))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r4463))) (.bad r219)) (.bad r363))) (.bad r4462))
theorem valid3620 : node3620.valid ![3,1,3,0,3,0,0,0] ![5,1,3,0,6,3,2,2]=true := by decide +kernel
def node3621 : Tree := .branch 0 3 node3619 node3620
theorem valid3621 : node3621.valid ![2,1,3,0,3,0,0,0] ![5,1,3,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3619,valid3620⟩
def node3622 : Tree := (.bad r217)
theorem valid3622 : node3622.valid ![2,1,3,0,3,0,3,0] ![5,1,3,0,6,3,3,2]=true := by decide +kernel
def node3623 : Tree := .branch 6 3 node3621 node3622
theorem valid3623 : node3623.valid ![2,1,3,0,3,0,0,0] ![5,1,3,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3621,valid3622⟩
def node3624 : Tree := .branch 4 3 node3618 node3623
theorem valid3624 : node3624.valid ![2,1,3,0,2,0,0,0] ![5,1,3,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3618,valid3623⟩
def node3625 : Tree := .branch 0 2 node3617 node3624
theorem valid3625 : node3625.valid ![1,1,3,0,2,0,0,0] ![5,1,3,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3617,valid3624⟩
def node3626 : Tree := (.bad r361)
theorem valid3626 : node3626.valid ![1,1,3,0,2,4,0,0] ![5,1,3,0,6,4,3,2]=true := by decide +kernel
def node3627 : Tree := .branch 5 4 node3625 node3626
theorem valid3627 : node3627.valid ![1,1,3,0,2,0,0,0] ![5,1,3,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3625,valid3626⟩
def node3628 : Tree := (.bad r214)
theorem valid3628 : node3628.valid ![1,1,3,0,2,0,0,3] ![5,1,3,0,6,4,3,3]=true := by decide +kernel
def node3629 : Tree := .branch 7 3 node3627 node3628
theorem valid3629 : node3629.valid ![1,1,3,0,2,0,0,0] ![5,1,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3627,valid3628⟩
def node3630 : Tree := .branch 4 2 node3616 node3629
theorem valid3630 : node3630.valid ![1,1,3,0,1,0,0,0] ![5,1,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3616,valid3629⟩
def node3631 : Tree := .branch 0 1 node3615 node3630
theorem valid3631 : node3631.valid ![0,1,3,0,1,0,0,0] ![5,1,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3615,valid3630⟩
def node3632 : Tree := (.bad r292)
theorem valid3632 : node3632.valid ![0,1,3,0,1,5,0,0] ![5,1,3,0,6,5,3,3]=true := by decide +kernel
def node3633 : Tree := .branch 5 5 node3631 node3632
theorem valid3633 : node3633.valid ![0,1,3,0,1,0,0,0] ![5,1,3,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3631,valid3632⟩
def node3634 : Tree := (.bad r289)
theorem valid3634 : node3634.valid ![0,1,3,0,1,0,4,0] ![5,1,3,0,6,5,4,3]=true := by decide +kernel
def node3635 : Tree := .branch 6 4 node3633 node3634
theorem valid3635 : node3635.valid ![0,1,3,0,1,0,0,0] ![5,1,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3633,valid3634⟩
def node3636 : Tree := .branch 4 1 node3614 node3635
theorem valid3636 : node3636.valid ![0,1,3,0,0,0,0,0] ![5,1,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3614,valid3635⟩
def node3637 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r226))) (.bad r302))) (.bad r368))) (.bad r225)))
theorem valid3637 : node3637.valid ![0,1,3,1,0,0,0,0] ![0,1,3,1,0,4,3,3]=true := by decide +kernel
def node3638 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r69)) (.bad r226))) (.bad r302))) (.bad r368))) (.bad r225))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 4 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67)))) (.bad r224))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r70)) (.bad r302))) (.bad r368))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r368)))) (.bad r225))))
theorem valid3638 : node3638.valid ![1,1,3,1,0,0,0,0] ![5,1,3,1,0,4,3,3]=true := by decide +kernel
def node3639 : Tree := .branch 0 1 node3637 node3638
theorem valid3639 : node3639.valid ![0,1,3,1,0,0,0,0] ![5,1,3,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3637,valid3638⟩
def node3640 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r373))) (.bad r231)) (.bad r372))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r376))) (.branch 4 5 (.branch 6 1 .skip (.bad r310)) (.bad r723))) (.bad r234)) (.bad r375))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid3640 : node3640.valid ![0,1,3,1,1,0,0,0] ![0,1,3,1,6,4,3,2]=true := by decide +kernel
def node3641 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))) (.bad r228)))
theorem valid3641 : node3641.valid ![1,1,3,1,1,0,0,0] ![1,1,3,1,1,4,3,2]=true := by decide +kernel
def node3642 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r229))) (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))))) (.bad r4465))) (.bad r228)))
theorem valid3642 : node3642.valid ![2,1,3,1,1,0,0,0] ![5,1,3,1,1,4,3,2]=true := by decide +kernel
def node3643 : Tree := .branch 0 2 node3641 node3642
theorem valid3643 : node3643.valid ![1,1,3,1,1,0,0,0] ![5,1,3,1,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3641,valid3642⟩
def node3644 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r373))) (.bad r231)) (.bad r372))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r376))) (.branch 4 5 (.branch 7 1 .skip (.bad r235)) (.bad r723))) (.bad r234)) (.bad r375))) (.bad r309)) (.bad r308)))
theorem valid3644 : node3644.valid ![1,1,3,1,2,0,0,0] ![1,1,3,1,6,3,2,2]=true := by decide +kernel
def node3645 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r373))) (.bad r231)) (.bad r372))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r234)) (.bad r310)) (.bad r376))) (.bad r375))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r89)) (.bad r235))) (.bad r311)) (.bad r374))) (.bad r309)) (.bad r308)))
theorem valid3645 : node3645.valid ![2,1,3,1,2,0,0,0] ![2,1,3,1,5,3,2,2]=true := by decide +kernel
def node3646 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r373))) (.branch 5 2 (.branch 7 1 .skip (.bad r307)) (.bad r4466))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r723)))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r4468))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r4467)))
theorem valid3646 : node3646.valid ![3,1,3,1,2,0,0,0] ![5,1,3,1,5,3,2,2]=true := by decide +kernel
def node3647 : Tree := .branch 0 3 node3645 node3646
theorem valid3647 : node3647.valid ![2,1,3,1,2,0,0,0] ![5,1,3,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3645,valid3646⟩
def node3648 : Tree := (.bad r3635)
theorem valid3648 : node3648.valid ![2,1,3,1,6,0,0,0] ![5,1,3,1,6,3,2,2]=true := by decide +kernel
def node3649 : Tree := .branch 4 6 node3647 node3648
theorem valid3649 : node3649.valid ![2,1,3,1,2,0,0,0] ![5,1,3,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3647,valid3648⟩
def node3650 : Tree := .branch 0 2 node3644 node3649
theorem valid3650 : node3650.valid ![1,1,3,1,2,0,0,0] ![5,1,3,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3644,valid3649⟩
def node3651 : Tree := (.bad r232)
theorem valid3651 : node3651.valid ![1,1,3,1,2,4,0,0] ![5,1,3,1,6,4,2,2]=true := by decide +kernel
def node3652 : Tree := .branch 5 4 node3650 node3651
theorem valid3652 : node3652.valid ![1,1,3,1,2,0,0,0] ![5,1,3,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3650,valid3651⟩
def node3653 : Tree := (.bad r306)
theorem valid3653 : node3653.valid ![1,1,3,1,2,0,3,0] ![5,1,3,1,6,4,3,2]=true := by decide +kernel
def node3654 : Tree := .branch 6 3 node3652 node3653
theorem valid3654 : node3654.valid ![1,1,3,1,2,0,0,0] ![5,1,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3652,valid3653⟩
def node3655 : Tree := .branch 4 2 node3643 node3654
theorem valid3655 : node3655.valid ![1,1,3,1,1,0,0,0] ![5,1,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3643,valid3654⟩
def node3656 : Tree := .branch 0 1 node3640 node3655
theorem valid3656 : node3656.valid ![0,1,3,1,1,0,0,0] ![5,1,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3640,valid3655⟩
def node3657 : Tree := (.bad r303)
theorem valid3657 : node3657.valid ![0,1,3,1,1,0,0,3] ![5,1,3,1,6,4,3,3]=true := by decide +kernel
def node3658 : Tree := .branch 7 3 node3656 node3657
theorem valid3658 : node3658.valid ![0,1,3,1,1,0,0,0] ![5,1,3,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3656,valid3657⟩
def node3659 : Tree := .branch 4 1 node3639 node3658
theorem valid3659 : node3659.valid ![0,1,3,1,0,0,0,0] ![5,1,3,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3639,valid3658⟩
def node3660 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r379))) (.bad r239)) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r381))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r318))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r385)) (.bad r725))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r384))) (.bad r319)) (.bad r724))) (.bad r383)) (.bad r382))) (.bad r317)) (.bad r380)))
theorem valid3660 : node3660.valid ![0,1,3,2,0,0,0,0] ![0,1,3,2,5,4,3,2]=true := by decide +kernel
def node3661 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r379))) (.bad r239)) (.bad r378))) (.bad r313))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r379))) (.bad r239)) (.bad r378))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r379))) (.branch 5 3 (.branch 7 1 .skip (.bad r314)) (.bad r4469))) (.bad r239)) (.bad r378)))) (.bad r313))))
theorem valid3661 : node3661.valid ![1,1,3,2,0,0,0,0] ![5,1,3,2,0,4,3,2]=true := by decide +kernel
def node3662 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r381))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r243))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r725))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r384))) (.bad r319)) (.bad r724))) (.bad r383)) (.bad r382)))
theorem valid3662 : node3662.valid ![1,1,3,2,1,0,0,0] ![1,1,3,2,5,3,2,2]=true := by decide +kernel
def node3663 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r381))) (.bad r316))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 7 1 (.branch 5 3 .skip (.bad r242)) (.bad r381))) (.bad r316)) (.bad r4470))))
theorem valid3663 : node3663.valid ![2,1,3,2,1,0,0,0] ![5,1,3,2,1,3,2,2]=true := by decide +kernel
def node3664 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r725))) (.branch 4 4 (.branch 7 1 .skip (.bad r320)) (.bad r3636))) (.bad r319)) (.bad r724))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r4472))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r385))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r725))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r320)) (.bad r384)) (.bad r3636))) (.bad r319)) (.bad r724)))) (.bad r383)) (.bad r382))
theorem valid3664 : node3664.valid ![2,1,3,2,2,0,0,0] ![5,1,3,2,5,3,2,2]=true := by decide +kernel
def node3665 : Tree := .branch 4 2 node3663 node3664
theorem valid3665 : node3665.valid ![2,1,3,2,1,0,0,0] ![5,1,3,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3663,valid3664⟩
def node3666 : Tree := .branch 0 2 node3662 node3665
theorem valid3666 : node3666.valid ![1,1,3,2,1,0,0,0] ![5,1,3,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3662,valid3665⟩
def node3667 : Tree := (.bad r317)
theorem valid3667 : node3667.valid ![1,1,3,2,1,4,0,0] ![5,1,3,2,5,4,2,2]=true := by decide +kernel
def node3668 : Tree := .branch 5 4 node3666 node3667
theorem valid3668 : node3668.valid ![1,1,3,2,1,0,0,0] ![5,1,3,2,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3666,valid3667⟩
def node3669 : Tree := (.bad r380)
theorem valid3669 : node3669.valid ![1,1,3,2,1,0,3,0] ![5,1,3,2,5,4,3,2]=true := by decide +kernel
def node3670 : Tree := .branch 6 3 node3668 node3669
theorem valid3670 : node3670.valid ![1,1,3,2,1,0,0,0] ![5,1,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3668,valid3669⟩
def node3671 : Tree := .branch 4 1 node3661 node3670
theorem valid3671 : node3671.valid ![1,1,3,2,0,0,0,0] ![5,1,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3661,valid3670⟩
def node3672 : Tree := .branch 0 1 node3660 node3671
theorem valid3672 : node3672.valid ![0,1,3,2,0,0,0,0] ![5,1,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3660,valid3671⟩
def node3673 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r126)) (.bad r323))) (.bad r388))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r132)) (.bad r325))) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r327))) (.branch 4 3 (.branch 5 1 .skip (.bad r392)) (.bad r728))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r727))) (.bad r253)) (.bad r391))) (.bad r251)) (.bad r726)))
theorem valid3673 : node3673.valid ![0,1,3,3,0,0,0,0] ![0,1,3,3,4,3,3,2]=true := by decide +kernel
def node3674 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r396)) (.bad r729))) (.bad r259)) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r400))) (.branch 5 1 (.branch 4 3 .skip (.bad r334)) (.bad r731))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r333))) (.bad r399)) (.bad r397))) (.bad r332)) (.bad r331)) (.bad r730)))
theorem valid3674 : node3674.valid ![0,1,3,4,0,0,0,0] ![0,1,3,4,3,3,2,2]=true := by decide +kernel
def node3675 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r733))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r406))) (.branch 4 2 (.branch 7 1 .skip (.bad r338)) (.bad r734))) (.bad r337)) (.bad r404))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 2 .skip (.bad r350))) (.branch 3 7 (.branch 4 1 .skip (.bad r410)) (.bad r737))) (.branch 4 1 (.branch 7 1 (.branch 3 8 .skip (.bad r414)) (.bad r341)) (.bad r736))) (.branch 6 1 (.branch 7 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r344)) (.bad r412))) (.bad r415)) (.bad r408)) (.bad r409))) (.bad r411)) (.bad r407)) (.bad r735))) (.bad r402)) (.bad r401))
theorem valid3675 : node3675.valid ![0,1,3,5,0,0,0,0] ![0,1,3,8,3,3,2,2]=true := by decide +kernel
def node3676 : Tree := .branch 3 5 node3674 node3675
theorem valid3676 : node3676.valid ![0,1,3,4,0,0,0,0] ![0,1,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3674,valid3675⟩
def node3677 : Tree := (.bad r732)
theorem valid3677 : node3677.valid ![0,1,3,4,4,0,0,0] ![0,1,3,8,4,3,2,2]=true := by decide +kernel
def node3678 : Tree := .branch 4 4 node3676 node3677
theorem valid3678 : node3678.valid ![0,1,3,4,0,0,0,0] ![0,1,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3676,valid3677⟩
def node3679 : Tree := (.bad r329)
theorem valid3679 : node3679.valid ![0,1,3,4,0,0,3,0] ![0,1,3,8,4,3,3,2]=true := by decide +kernel
def node3680 : Tree := .branch 6 3 node3678 node3679
theorem valid3680 : node3680.valid ![0,1,3,4,0,0,0,0] ![0,1,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3678,valid3679⟩
def node3681 : Tree := .branch 3 4 node3673 node3680
theorem valid3681 : node3681.valid ![0,1,3,3,0,0,0,0] ![0,1,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3673,valid3680⟩
def node3682 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r249))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r388))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r393)))) (.branch 4 3 (.branch 5 1 .skip (.bad r392)) (.bad r728))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r727))) (.bad r253)) (.bad r391))) (.bad r251)) (.bad r726)))
theorem valid3682 : node3682.valid ![1,1,3,3,0,0,0,0] ![1,1,3,3,4,3,3,2]=true := by decide +kernel
def node3683 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r388))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r4474))) (.bad r388))) (.bad r4473)))
theorem valid3683 : node3683.valid ![2,1,3,3,0,0,0,0] ![5,1,3,3,0,3,3,2]=true := by decide +kernel
def node3684 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r3638))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392)) (.bad r727))) (.bad r253)) (.bad r391)) (.bad r3637))) (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r728))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r3638))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392)) (.bad r727))) (.bad r391)) (.bad r3637))) (.bad r4475))) (.bad r251)) (.bad r726))
theorem valid3684 : node3684.valid ![2,1,3,3,1,0,0,0] ![5,1,3,3,4,3,3,2]=true := by decide +kernel
def node3685 : Tree := .branch 4 1 node3683 node3684
theorem valid3685 : node3685.valid ![2,1,3,3,0,0,0,0] ![5,1,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3683,valid3684⟩
def node3686 : Tree := .branch 0 2 node3682 node3685
theorem valid3686 : node3686.valid ![1,1,3,3,0,0,0,0] ![5,1,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3682,valid3685⟩
def node3687 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r396)) (.bad r729))) (.bad r259)) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r398))) (.branch 5 1 (.branch 4 3 .skip (.bad r334)) (.bad r731))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r333))) (.bad r399)) (.bad r397))) (.bad r332)) (.bad r331)) (.bad r730)))
theorem valid3687 : node3687.valid ![1,1,3,4,0,0,0,0] ![1,1,3,4,3,3,2,2]=true := by decide +kernel
def node3688 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 6 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r337)) (.bad r403)) (.bad r406))) (.bad r404))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r266)) (.bad r338))) (.bad r405)) (.bad r733))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 7 .skip (.bad r413))) (.branch 3 7 (.branch 4 1 .skip (.bad r410)) (.bad r737))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r736)) (.bad r2659))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r415)) (.bad r408)) (.bad r409)) (.bad r2658))) (.bad r407)) (.bad r735))) (.bad r402)) (.bad r2657)) (.bad r401))
theorem valid3688 : node3688.valid ![1,1,3,5,0,0,0,0] ![1,1,3,8,3,3,2,2]=true := by decide +kernel
def node3689 : Tree := .branch 3 5 node3687 node3688
theorem valid3689 : node3689.valid ![1,1,3,4,0,0,0,0] ![1,1,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3687,valid3688⟩

end
end Profile61

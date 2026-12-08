import Profile61Boxes50
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows25
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4590 : Tree := (.bad r964)
theorem valid4590 : node4590.valid ![1,2,4,4,3,0,0,0] ![5,2,4,8,3,2,1,1]=true := by decide +kernel
def node4591 : Tree := .branch 4 3 node4589 node4590
theorem valid4591 : node4591.valid ![1,2,4,4,0,0,0,0] ![5,2,4,8,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4589,valid4590⟩
def node4592 : Tree := (.bad r753)
theorem valid4592 : node4592.valid ![1,2,4,4,0,0,0,2] ![5,2,4,8,3,2,1,2]=true := by decide +kernel
def node4593 : Tree := .branch 7 2 node4591 node4592
theorem valid4593 : node4593.valid ![1,2,4,4,0,0,0,0] ![5,2,4,8,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4591,valid4592⟩
def node4594 : Tree := (.bad r2725)
theorem valid4594 : node4594.valid ![1,2,4,4,0,0,2,0] ![5,2,4,8,3,2,2,2]=true := by decide +kernel
def node4595 : Tree := .branch 6 2 node4593 node4594
theorem valid4595 : node4595.valid ![1,2,4,4,0,0,0,0] ![5,2,4,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4593,valid4594⟩
def node4596 : Tree := .branch 3 4 node4582 node4595
theorem valid4596 : node4596.valid ![1,2,4,3,0,0,0,0] ![5,2,4,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4582,valid4595⟩
def node4597 : Tree := (.bad r2660)
theorem valid4597 : node4597.valid ![1,2,4,3,4,0,0,0] ![5,2,4,8,4,2,2,2]=true := by decide +kernel
def node4598 : Tree := .branch 4 4 node4596 node4597
theorem valid4598 : node4598.valid ![1,2,4,3,0,0,0,0] ![5,2,4,8,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4596,valid4597⟩
def node4599 : Tree := (.bad r2722)
theorem valid4599 : node4599.valid ![1,2,4,3,0,3,0,0] ![5,2,4,8,4,3,2,2]=true := by decide +kernel
def node4600 : Tree := .branch 5 3 node4598 node4599
theorem valid4600 : node4600.valid ![1,2,4,3,0,0,0,0] ![5,2,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4598,valid4599⟩
def node4601 : Tree := .branch 0 1 node4577 node4600
theorem valid4601 : node4601.valid ![0,2,4,3,0,0,0,0] ![5,2,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4577,valid4600⟩
def node4602 : Tree := (.bad r447)
theorem valid4602 : node4602.valid ![0,2,4,3,0,0,3,0] ![5,2,4,8,4,3,3,2]=true := by decide +kernel
def node4603 : Tree := .branch 6 3 node4601 node4602
theorem valid4603 : node4603.valid ![0,2,4,3,0,0,0,0] ![5,2,4,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4601,valid4602⟩
def node4604 : Tree := .branch 3 3 node4574 node4603
theorem valid4604 : node4604.valid ![0,2,4,2,0,0,0,0] ![5,2,4,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4574,valid4603⟩
def node4605 : Tree := (.bad r748)
theorem valid4605 : node4605.valid ![0,2,4,2,5,0,0,0] ![5,2,4,8,5,3,3,2]=true := by decide +kernel
def node4606 : Tree := .branch 4 5 node4604 node4605
theorem valid4606 : node4606.valid ![0,2,4,2,0,0,0,0] ![5,2,4,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4604,valid4605⟩
def node4607 : Tree := (.bad r744)
theorem valid4607 : node4607.valid ![0,2,4,2,0,4,0,0] ![5,2,4,8,5,4,3,2]=true := by decide +kernel
def node4608 : Tree := .branch 5 4 node4606 node4607
theorem valid4608 : node4608.valid ![0,2,4,2,0,0,0,0] ![5,2,4,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4606,valid4607⟩
def node4609 : Tree := (.bad r377)
theorem valid4609 : node4609.valid ![0,2,4,2,0,0,0,3] ![5,2,4,8,5,4,3,3]=true := by decide +kernel
def node4610 : Tree := .branch 7 3 node4608 node4609
theorem valid4610 : node4610.valid ![0,2,4,2,0,0,0,0] ![5,2,4,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4608,valid4609⟩
def node4611 : Tree := .branch 3 2 node4565 node4610
theorem valid4611 : node4611.valid ![0,2,4,1,0,0,0,0] ![5,2,4,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4565,valid4610⟩
def node4612 : Tree := (.bad r438)
theorem valid4612 : node4612.valid ![0,2,4,1,6,0,0,0] ![5,2,4,8,6,4,3,3]=true := by decide +kernel
def node4613 : Tree := .branch 4 6 node4611 node4612
theorem valid4613 : node4613.valid ![0,2,4,1,0,0,0,0] ![5,2,4,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4611,valid4612⟩
def node4614 : Tree := (.bad r366)
theorem valid4614 : node4614.valid ![0,2,4,1,0,0,4,0] ![5,2,4,8,6,4,4,3]=true := by decide +kernel
def node4615 : Tree := .branch 6 4 node4613 node4614
theorem valid4615 : node4615.valid ![0,2,4,1,0,0,0,0] ![5,2,4,8,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4613,valid4614⟩
def node4616 : Tree := .branch 3 1 node4550 node4615
theorem valid4616 : node4616.valid ![0,2,4,0,0,0,0,0] ![5,2,4,8,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4550,valid4615⟩
def node4617 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1154))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r355))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r1155))) (.bad r354)))
theorem valid4617 : node4617.valid ![0,3,4,0,0,0,0,0] ![0,3,4,0,0,4,3,3]=true := by decide +kernel
def node4618 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1154))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r1155))) (.bad r354)))
theorem valid4618 : node4618.valid ![1,3,4,0,0,0,0,0] ![1,3,4,0,0,4,3,3]=true := by decide +kernel
def node4619 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1154))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r3831))) (.bad r1155))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r3831))) (.bad r1155)))) (.bad r354)) (.bad r3830)))
theorem valid4619 : node4619.valid ![2,3,4,0,0,0,0,0] ![5,3,4,0,0,4,3,3]=true := by decide +kernel
def node4620 : Tree := .branch 0 2 node4618 node4619
theorem valid4620 : node4620.valid ![1,3,4,0,0,0,0,0] ![5,3,4,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4618,valid4619⟩
def node4621 : Tree := .branch 0 1 node4617 node4620
theorem valid4621 : node4621.valid ![0,3,4,0,0,0,0,0] ![5,3,4,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4617,valid4620⟩
def node4622 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r945)) (.bad r1158))) (.bad r360)) (.bad r944))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r362))) (.bad r1160))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r427))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r740))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r364)) (.bad r426)) (.bad r947))) (.bad r739))) (.bad r425)) (.bad r424)) (.bad r1159))) (.bad r422)))
theorem valid4622 : node4622.valid ![0,3,4,0,1,0,0,0] ![0,3,4,0,6,3,3,2]=true := by decide +kernel
def node4623 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r945))) (.bad r944))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r739)) (.bad r947)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1160)) (.bad r2795))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r740)) (.bad r946)) (.bad r2794))) (.bad r424)) (.bad r1159))) (.bad r422)) (.bad r2793)))
theorem valid4623 : node4623.valid ![1,3,4,0,1,0,0,0] ![1,3,4,0,5,3,3,2]=true := by decide +kernel
def node4624 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3832))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r3833))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1156))) (.bad r3832))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358)) (.bad r5486))) (.bad r421))) (.bad r357)) (.bad r3833))))
theorem valid4624 : node4624.valid ![2,3,4,0,1,0,0,0] ![5,3,4,0,1,3,3,2]=true := by decide +kernel
def node4625 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r945))) (.bad r944))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r739)) (.bad r947)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1160)) (.bad r2795))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r740)) (.bad r946)) (.bad r2794))) (.bad r424)) (.bad r1159)))
theorem valid4625 : node4625.valid ![2,3,4,0,2,0,0,0] ![2,3,4,0,5,2,2,2]=true := by decide +kernel
def node4626 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r423))) (.branch 6 1 (.branch 7 1 .skip (.bad r945)) (.bad r1158))) (.bad r360)) (.bad r944))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r945))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 6 1 (.branch 5 2 .skip (.bad r945)) (.bad r6780)))) (.bad r5487))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r739)) (.bad r5488))) (.bad r947))) (.branch 4 4 (.branch 5 1 .skip (.bad r1160)) (.bad r2795))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r740)) (.bad r5489))) (.bad r946)) (.bad r2794))) (.bad r424)) (.bad r1159)))
theorem valid4626 : node4626.valid ![3,3,4,0,2,0,0,0] ![5,3,4,0,5,2,2,2]=true := by decide +kernel
def node4627 : Tree := .branch 0 3 node4625 node4626
theorem valid4627 : node4627.valid ![2,3,4,0,2,0,0,0] ![5,3,4,0,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4625,valid4626⟩
def node4628 : Tree := (.bad r422)
theorem valid4628 : node4628.valid ![2,3,4,0,2,0,3,0] ![5,3,4,0,5,2,3,2]=true := by decide +kernel
def node4629 : Tree := .branch 6 3 node4627 node4628
theorem valid4629 : node4629.valid ![2,3,4,0,2,0,0,0] ![5,3,4,0,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4627,valid4628⟩
def node4630 : Tree := (.bad r2793)
theorem valid4630 : node4630.valid ![2,3,4,0,2,3,0,0] ![5,3,4,0,5,3,3,2]=true := by decide +kernel
def node4631 : Tree := .branch 5 3 node4629 node4630
theorem valid4631 : node4631.valid ![2,3,4,0,2,0,0,0] ![5,3,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4629,valid4630⟩
def node4632 : Tree := .branch 4 2 node4624 node4631
theorem valid4632 : node4632.valid ![2,3,4,0,1,0,0,0] ![5,3,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4624,valid4631⟩
def node4633 : Tree := .branch 0 2 node4623 node4632
theorem valid4633 : node4633.valid ![1,3,4,0,1,0,0,0] ![5,3,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4623,valid4632⟩
def node4634 : Tree := (.bad r2718)
theorem valid4634 : node4634.valid ![1,3,4,0,6,0,0,0] ![5,3,4,0,6,3,3,2]=true := by decide +kernel
def node4635 : Tree := .branch 4 6 node4633 node4634
theorem valid4635 : node4635.valid ![1,3,4,0,1,0,0,0] ![5,3,4,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4633,valid4634⟩
def node4636 : Tree := .branch 0 1 node4622 node4635
theorem valid4636 : node4636.valid ![0,3,4,0,1,0,0,0] ![5,3,4,0,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4622,valid4635⟩
def node4637 : Tree := (.bad r1157)
theorem valid4637 : node4637.valid ![0,3,4,0,1,4,0,0] ![5,3,4,0,6,4,3,2]=true := by decide +kernel
def node4638 : Tree := .branch 5 4 node4636 node4637
theorem valid4638 : node4638.valid ![0,3,4,0,1,0,0,0] ![5,3,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4636,valid4637⟩
def node4639 : Tree := (.bad r419)
theorem valid4639 : node4639.valid ![0,3,4,0,1,0,0,3] ![5,3,4,0,6,4,3,3]=true := by decide +kernel
def node4640 : Tree := .branch 7 3 node4638 node4639
theorem valid4640 : node4640.valid ![0,3,4,0,1,0,0,0] ![5,3,4,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4638,valid4639⟩
def node4641 : Tree := .branch 4 1 node4621 node4640
theorem valid4641 : node4641.valid ![0,3,4,0,0,0,0,0] ![5,3,4,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4621,valid4640⟩
def node4642 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1154))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r1369))) (.bad r1155))) (.bad r354)) (.bad r1368)))
theorem valid4642 : node4642.valid ![0,4,4,0,0,0,0,0] ![0,4,4,0,0,4,3,3]=true := by decide +kernel
def node4643 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1370))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r1371))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r945))) (.branch 5 2 (.branch 7 1 .skip (.bad r423)) (.bad r1158))) (.bad r360)) (.bad r944))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 7 1 (.branch 4 4 .skip (.branch 4 5 (.branch 6 1 .skip (.bad r426)) (.bad r947))) (.bad r1160))) (.bad r424)) (.bad r1159)) (.bad r1372))) (.bad r422))) (.bad r1157)) (.bad r419))
theorem valid4643 : node4643.valid ![0,4,4,0,1,0,0,0] ![0,4,4,0,5,4,3,3]=true := by decide +kernel
def node4644 : Tree := .branch 4 1 node4642 node4643
theorem valid4644 : node4644.valid ![0,4,4,0,0,0,0,0] ![0,4,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4642,valid4643⟩
def node4645 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r2879))) (.bad r1155)) (.bad r2878))) (.bad r354)) (.bad r1368))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r2879))) (.bad r1155)) (.bad r2878))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2879))) (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 5 4 .skip (.bad r418)) (.bad r5700))) (.bad r1369))) (.bad r1155)) (.bad r2878)))) (.bad r354)) (.bad r1368))))
theorem valid4645 : node4645.valid ![1,4,4,0,0,0,0,0] ![5,4,4,0,0,4,3,3]=true := by decide +kernel
def node4646 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1370))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r2881))) (.bad r1371))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r945))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r947)) (.bad r1160)) (.bad r2794))) (.bad r1159)) (.bad r1372))) (.bad r2793)) (.bad r2882)))
theorem valid4646 : node4646.valid ![1,4,4,0,1,0,0,0] ![1,4,4,0,5,3,2,2]=true := by decide +kernel
def node4647 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1156))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r2881))) (.bad r1371))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r420)) (.bad r5702))) (.bad r943))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r421)) (.bad r5703))) (.bad r2881))) (.bad r1371))))
theorem valid4647 : node4647.valid ![2,4,4,0,1,0,0,0] ![5,4,4,0,1,3,2,2]=true := by decide +kernel
def node4648 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r945))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r2795))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r947)) (.bad r1160)) (.bad r2794))) (.bad r1159)) (.bad r1372))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423)) (.bad r5705))) (.bad r945))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r5708))) (.bad r2795))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1160)) (.bad r2794)) (.bad r4726))) (.bad r1159)) (.bad r1372)))) (.bad r2793)) (.bad r2882))
theorem valid4648 : node4648.valid ![2,4,4,0,2,0,0,0] ![5,4,4,0,5,3,2,2]=true := by decide +kernel
def node4649 : Tree := .branch 4 2 node4647 node4648
theorem valid4649 : node4649.valid ![2,4,4,0,1,0,0,0] ![5,4,4,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4647,valid4648⟩
def node4650 : Tree := .branch 0 2 node4646 node4649
theorem valid4650 : node4650.valid ![1,4,4,0,1,0,0,0] ![5,4,4,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4646,valid4649⟩
def node4651 : Tree := (.bad r1157)
theorem valid4651 : node4651.valid ![1,4,4,0,1,4,0,0] ![5,4,4,0,5,4,2,2]=true := by decide +kernel
def node4652 : Tree := .branch 5 4 node4650 node4651
theorem valid4652 : node4652.valid ![1,4,4,0,1,0,0,0] ![5,4,4,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4650,valid4651⟩
def node4653 : Tree := (.bad r419)
theorem valid4653 : node4653.valid ![1,4,4,0,1,0,0,3] ![5,4,4,0,5,4,2,3]=true := by decide +kernel
def node4654 : Tree := .branch 7 3 node4652 node4653
theorem valid4654 : node4654.valid ![1,4,4,0,1,0,0,0] ![5,4,4,0,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4652,valid4653⟩
def node4655 : Tree := (.bad r2880)
theorem valid4655 : node4655.valid ![1,4,4,0,1,0,3,0] ![5,4,4,0,5,4,3,3]=true := by decide +kernel
def node4656 : Tree := .branch 6 3 node4654 node4655
theorem valid4656 : node4656.valid ![1,4,4,0,1,0,0,0] ![5,4,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4654,valid4655⟩
def node4657 : Tree := .branch 4 1 node4645 node4656
theorem valid4657 : node4657.valid ![1,4,4,0,0,0,0,0] ![5,4,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4645,valid4656⟩
def node4658 : Tree := .branch 0 1 node4644 node4657
theorem valid4658 : node4658.valid ![0,4,4,0,0,0,0,0] ![5,4,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4644,valid4657⟩
def node4659 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1572))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r1369))) (.bad r1155))) (.bad r354)) (.bad r1368)))
theorem valid4659 : node4659.valid ![0,5,4,0,0,0,0,0] ![0,5,4,0,0,4,3,3]=true := by decide +kernel
def node4660 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1156))) (.bad r1370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r943))) (.bad r1574))) (.bad r1371)) (.bad r1573))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1575))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r423))) (.branch 6 1 (.branch 7 1 .skip (.bad r945)) (.bad r1158))) (.bad r360)) (.bad r944))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r947)) (.bad r1160)) (.bad r1558))) (.bad r424)) (.bad r1159)) (.bad r1372))) (.bad r422)) (.bad r1557))) (.bad r1157)) (.bad r419))
theorem valid4660 : node4660.valid ![0,5,4,0,1,0,0,0] ![0,5,4,0,5,4,3,3]=true := by decide +kernel
def node4661 : Tree := .branch 4 1 node4659 node4660
theorem valid4661 : node4661.valid ![0,5,4,0,0,0,0,0] ![0,5,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4659,valid4660⟩
def node4662 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r416))) (.bad r1772))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1752))) (.branch 5 3 (.branch 7 1 .skip (.bad r1369)) (.bad r1572))) (.bad r1155)) (.bad r1751))) (.bad r354)) (.bad r1368)))
theorem valid4662 : node4662.valid ![0,6,4,0,0,0,0,0] ![0,6,4,0,0,4,3,3]=true := by decide +kernel
def node4663 : Tree := (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r421))) (.branch 7 1 (.branch 5 3 .skip (.bad r943)) (.bad r1754))) (.bad r1371)) (.bad r1573))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1558))) (.branch 5 1 (.branch 6 1 .skip (.bad r1373)) (.bad r1773))) (.bad r1159)) (.bad r1372))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r945)) (.bad r1160))) (.bad r1559)) (.bad r1575))) (.bad r1557)) (.bad r1755))) (.bad r1157)) (.bad r419)) (.bad r1753))
theorem valid4663 : node4663.valid ![0,6,4,0,1,0,0,0] ![0,6,4,0,4,4,3,3]=true := by decide +kernel
def node4664 : Tree := .branch 4 1 node4662 node4663
theorem valid4664 : node4664.valid ![0,6,4,0,0,0,0,0] ![0,6,4,0,4,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4662,valid4663⟩
def node4665 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1369))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r1572))) (.bad r1155)) (.bad r1751))) (.bad r1368))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r2191)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r1572)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2572))) (.bad r2408))) (.bad r2406))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1752)) (.bad r2407))) (.bad r2194))) (.bad r2193))) (.bad r2192)))
theorem valid4665 : node4665.valid ![0,7,4,0,0,0,0,0] ![0,10,4,0,0,3,3,2]=true := by decide +kernel
def node4666 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r1986))) (.bad r1371)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1773)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1989)) (.bad r1991))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1373)) (.bad r1575)) (.bad r1990))) (.bad r1755)) (.bad r1988)))
theorem valid4666 : node4666.valid ![0,7,4,0,1,0,0,0] ![0,7,4,0,4,2,2,2]=true := by decide +kernel
def node4667 : Tree := (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2410))) (.branch 6 2 (.branch 1 10 .skip (.bad r2573)) (.bad r1573))) (.bad r1986))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2409))) (.branch 1 9 (.branch 6 1 .skip (.bad r1754)) (.bad r2411))) (.bad r1370)) (.bad r1574))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 9 .skip (.bad r2412))) (.branch 4 3 (.branch 1 10 .skip (.bad r2575)) (.bad r1991))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r2197))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1989)) (.bad r1990)) (.bad r2198))) (.bad r1988)) (.bad r2196))) (.bad r2195))
theorem valid4667 : node4667.valid ![0,8,4,0,1,0,0,0] ![0,10,4,0,4,2,2,2]=true := by decide +kernel
def node4668 : Tree := .branch 1 8 node4666 node4667
theorem valid4668 : node4668.valid ![0,7,4,0,1,0,0,0] ![0,10,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4666,valid4667⟩
def node4669 : Tree := (.bad r1753)
theorem valid4669 : node4669.valid ![0,7,4,0,1,0,3,0] ![0,10,4,0,4,2,3,2]=true := by decide +kernel
def node4670 : Tree := .branch 6 3 node4668 node4669
theorem valid4670 : node4670.valid ![0,7,4,0,1,0,0,0] ![0,10,4,0,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4668,valid4669⟩
def node4671 : Tree := (.bad r1987)
theorem valid4671 : node4671.valid ![0,7,4,0,1,3,0,0] ![0,10,4,0,4,3,3,2]=true := by decide +kernel
def node4672 : Tree := .branch 5 3 node4670 node4671
theorem valid4672 : node4672.valid ![0,7,4,0,1,0,0,0] ![0,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4670,valid4671⟩
def node4673 : Tree := .branch 4 1 node4665 node4672
theorem valid4673 : node4673.valid ![0,7,4,0,0,0,0,0] ![0,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4665,valid4672⟩
def node4674 : Tree := (.bad r1985)
theorem valid4674 : node4674.valid ![0,7,4,0,0,4,0,0] ![0,10,4,0,4,4,3,2]=true := by decide +kernel
def node4675 : Tree := .branch 5 4 node4673 node4674
theorem valid4675 : node4675.valid ![0,7,4,0,0,0,0,0] ![0,10,4,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4673,valid4674⟩
def node4676 : Tree := (.bad r1963)
theorem valid4676 : node4676.valid ![0,7,4,0,0,0,0,3] ![0,10,4,0,4,4,3,3]=true := by decide +kernel
def node4677 : Tree := .branch 7 3 node4675 node4676
theorem valid4677 : node4677.valid ![0,7,4,0,0,0,0,0] ![0,10,4,0,4,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4675,valid4676⟩
def node4678 : Tree := .branch 1 7 node4664 node4677
theorem valid4678 : node4678.valid ![0,6,4,0,0,0,0,0] ![0,10,4,0,4,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4664,valid4677⟩
def node4679 : Tree := (.bad r1774)
theorem valid4679 : node4679.valid ![0,6,4,0,5,0,0,0] ![0,10,4,0,5,4,3,3]=true := by decide +kernel

end
end Profile61

import Profile61Boxes61
import Profile61Rows17
import Profile61Rows23
import Profile61Rows28
import Profile61Rows3
import Profile61Rows32
import Profile61Rows37
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5580 : Tree := .branch 3 3 node5566 node5579
theorem valid5580 : node5580.valid ![1,0,7,2,0,0,0,0] ![5,0,7,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5566,valid5579⟩
def node5581 : Tree := (.bad r2611)
theorem valid5581 : node5581.valid ![1,0,7,2,4,0,0,0] ![5,0,7,7,4,2,2,2]=true := by decide +kernel
def node5582 : Tree := .branch 4 4 node5580 node5581
theorem valid5582 : node5582.valid ![1,0,7,2,0,0,0,0] ![5,0,7,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5580,valid5581⟩
def node5583 : Tree := .branch 0 1 node5563 node5582
theorem valid5583 : node5583.valid ![0,0,7,2,0,0,0,0] ![5,0,7,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5563,valid5582⟩
def node5584 : Tree := (.bad r592)
theorem valid5584 : node5584.valid ![0,0,7,2,0,3,0,0] ![5,0,7,7,4,3,2,2]=true := by decide +kernel
def node5585 : Tree := .branch 5 3 node5583 node5584
theorem valid5585 : node5585.valid ![0,0,7,2,0,0,0,0] ![5,0,7,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5583,valid5584⟩
def node5586 : Tree := .branch 3 2 node5560 node5585
theorem valid5586 : node5586.valid ![0,0,7,1,0,0,0,0] ![5,0,7,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5560,valid5585⟩
def node5587 : Tree := (.bad r547)
theorem valid5587 : node5587.valid ![0,0,7,1,5,0,0,0] ![5,0,7,7,5,3,2,2]=true := by decide +kernel
def node5588 : Tree := .branch 4 5 node5586 node5587
theorem valid5588 : node5588.valid ![0,0,7,1,0,0,0,0] ![5,0,7,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5586,valid5587⟩
def node5589 : Tree := (.bad r539)
theorem valid5589 : node5589.valid ![0,0,7,1,0,4,0,0] ![5,0,7,7,5,4,2,2]=true := by decide +kernel
def node5590 : Tree := .branch 5 4 node5588 node5589
theorem valid5590 : node5590.valid ![0,0,7,1,0,0,0,0] ![5,0,7,7,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5588,valid5589⟩
def node5591 : Tree := (.bad r582)
theorem valid5591 : node5591.valid ![0,0,7,1,0,0,3,0] ![5,0,7,7,5,4,3,2]=true := by decide +kernel
def node5592 : Tree := .branch 6 3 node5590 node5591
theorem valid5592 : node5592.valid ![0,0,7,1,0,0,0,0] ![5,0,7,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5590,valid5591⟩
def node5593 : Tree := .branch 3 1 node5553 node5592
theorem valid5593 : node5593.valid ![0,0,7,0,0,0,0,0] ![5,0,7,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5553,valid5592⟩
def node5594 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r525)) (.bad r571))) (.bad r605))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r528)) (.bad r575))) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611))) (.branch 7 1 (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r579))) (.branch 4 4 (.branch 6 1 .skip (.bad r534)) (.bad r580))) (.bad r578)) (.bad r612))) (.bad r576)) (.bad r609))) (.bad r572)) (.bad r608)))
theorem valid5594 : node5594.valid ![0,0,8,0,0,0,0,0] ![0,0,8,0,5,3,3,2]=true := by decide +kernel
def node5595 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r569))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r570))) (.bad r525)) (.bad r605))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r528)) (.bad r573)) (.bad r575))) (.bad r574))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r612)) (.bad r2623))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r610)) (.bad r611))) (.bad r576)) (.bad r609)) (.bad r2622))) (.bad r572)) (.bad r608)))
theorem valid5595 : node5595.valid ![1,0,8,0,0,0,0,0] ![1,0,8,0,4,3,3,2]=true := by decide +kernel
def node5596 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r3589))) (.bad r605))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r603))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r3589))) (.bad r605))))
theorem valid5596 : node5596.valid ![2,0,8,0,0,0,0,0] ![5,0,8,0,0,3,2,2]=true := by decide +kernel
def node5597 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r574))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573))) (.bad r575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r535))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r2623))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r610)) (.bad r611))) (.bad r609)) (.bad r2622))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573)) (.bad r5144))) (.bad r575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r2623))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r610)) (.bad r611))) (.bad r609)) (.bad r2622)))) (.bad r608)) (.bad r3590))
theorem valid5597 : node5597.valid ![2,0,8,0,1,0,0,0] ![5,0,8,0,4,3,2,2]=true := by decide +kernel
def node5598 : Tree := .branch 4 1 node5596 node5597
theorem valid5598 : node5598.valid ![2,0,8,0,0,0,0,0] ![5,0,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5596,valid5597⟩
def node5599 : Tree := (.bad r3588)
theorem valid5599 : node5599.valid ![2,0,8,0,0,0,3,0] ![5,0,8,0,4,3,3,2]=true := by decide +kernel
def node5600 : Tree := .branch 6 3 node5598 node5599
theorem valid5600 : node5600.valid ![2,0,8,0,0,0,0,0] ![5,0,8,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5598,valid5599⟩
def node5601 : Tree := .branch 0 2 node5595 node5600
theorem valid5601 : node5601.valid ![1,0,8,0,0,0,0,0] ![5,0,8,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5595,valid5600⟩
def node5602 : Tree := (.bad r2616)
theorem valid5602 : node5602.valid ![1,0,8,0,5,0,0,0] ![5,0,8,0,5,3,3,2]=true := by decide +kernel
def node5603 : Tree := .branch 4 5 node5601 node5602
theorem valid5603 : node5603.valid ![1,0,8,0,0,0,0,0] ![5,0,8,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5601,valid5602⟩
def node5604 : Tree := .branch 0 1 node5594 node5603
theorem valid5604 : node5604.valid ![0,0,8,0,0,0,0,0] ![5,0,8,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5594,valid5603⟩
def node5605 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r537))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r614)) (.bad r615))) (.bad r583)) (.bad r613))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r542))) (.bad r618))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r589))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r590))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r546)) (.bad r545)) (.bad r587))) (.bad r588))) (.bad r586)) (.bad r585)) (.bad r617)))
theorem valid5605 : node5605.valid ![0,0,8,1,0,0,0,0] ![0,0,8,1,4,3,2,2]=true := by decide +kernel
def node5606 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 2 .skip (.bad r554))) (.bad r595))) (.bad r593))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r551)) (.bad r594))) (.bad r596)) (.bad r620))) (.branch 6 2 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r622))) (.branch 5 1 (.branch 4 2 .skip (.bad r561)) (.bad r599))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r559))) (.bad r562)) (.bad r597))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r625))) (.branch 3 5 (.branch 7 1 .skip (.bad r564)) (.bad r601))) (.branch 5 1 (.branch 7 1 (.branch 3 6 .skip (.bad r567)) (.bad r566)) (.bad r622))) (.bad r624)) (.bad r600)) (.bad r623))) (.bad r598))) (.bad r621)) (.bad r621)) (.bad r592)) (.bad r619))
theorem valid5606 : node5606.valid ![0,0,8,2,0,0,0,0] ![0,0,8,6,4,3,2,2]=true := by decide +kernel
def node5607 : Tree := .branch 3 2 node5605 node5606
theorem valid5607 : node5607.valid ![0,0,8,1,0,0,0,0] ![0,0,8,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5605,valid5606⟩
def node5608 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r583)) (.bad r614))) (.bad r613))) (.branch 6 2 (.branch 7 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r2625))) (.branch 7 1 (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r590))) (.branch 4 3 (.branch 6 1 .skip (.bad r587)) (.bad r2617))) (.bad r588)) (.bad r2626))) (.bad r585)) (.bad r617)))
theorem valid5608 : node5608.valid ![1,0,8,1,0,0,0,0] ![1,0,8,1,4,2,2,2]=true := by decide +kernel
def node5609 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r583)) (.bad r584)) (.bad r614))) (.bad r613))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r2617)))) (.branch 4 2 (.branch 5 1 .skip (.bad r618)) (.bad r2626))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r616)) (.bad r2625))) (.bad r585)) (.bad r617)))
theorem valid5609 : node5609.valid ![2,0,8,1,0,0,0,0] ![2,0,8,1,3,2,2,2]=true := by decide +kernel
def node5610 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r583)) (.bad r584)) (.bad r614))) (.bad r613))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r614))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r6398)))) (.bad r5146))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r2617)) (.bad r5147)))) (.branch 4 2 (.branch 5 1 .skip (.bad r618)) (.bad r2626))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r616)) (.bad r2625))) (.bad r585)) (.bad r617)))
theorem valid5610 : node5610.valid ![3,0,8,1,0,0,0,0] ![5,0,8,1,3,2,2,2]=true := by decide +kernel
def node5611 : Tree := .branch 0 3 node5609 node5610
theorem valid5611 : node5611.valid ![2,0,8,1,0,0,0,0] ![5,0,8,1,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5609,valid5610⟩
def node5612 : Tree := (.bad r3591)
theorem valid5612 : node5612.valid ![2,0,8,1,4,0,0,0] ![5,0,8,1,4,2,2,2]=true := by decide +kernel
def node5613 : Tree := .branch 4 4 node5611 node5612
theorem valid5613 : node5613.valid ![2,0,8,1,0,0,0,0] ![5,0,8,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5611,valid5612⟩
def node5614 : Tree := .branch 0 2 node5608 node5613
theorem valid5614 : node5614.valid ![1,0,8,1,0,0,0,0] ![5,0,8,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5608,valid5613⟩
def node5615 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r2618))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r2628))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r2619)) (.bad r620))) (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r622))) (.branch 4 1 (.branch 5 1 .skip (.bad r599)) (.bad r2621))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r597)) (.bad r2620))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r625))) (.branch 3 5 (.branch 7 1 .skip (.bad r564)) (.bad r601))) (.branch 5 1 (.branch 7 1 (.branch 3 6 .skip (.bad r567)) (.bad r566)) (.bad r622))) (.bad r624)) (.bad r600)) (.bad r623))))
theorem valid5615 : node5615.valid ![1,0,8,2,0,0,0,0] ![1,0,8,6,2,2,1,1]=true := by decide +kernel
def node5616 : Tree := (.branch 0 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2618)) (.bad r3592)))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r2628))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r2619)) (.bad r620))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2618)) (.bad r3592)))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r2628))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r2619)) (.bad r620))))
theorem valid5616 : node5616.valid ![2,0,8,2,0,0,0,0] ![5,0,8,2,2,2,1,1]=true := by decide +kernel
def node5617 : Tree := (.branch 5 2 (.branch 0 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r2621))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r3594))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r2620)) (.bad r622))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 5 .skip (.bad r601))) (.branch 3 5 (.branch 5 1 .skip (.bad r622)) (.bad r3596))) (.bad r600)) (.bad r3595)) (.bad r623))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r600)) (.bad r5151))) (.bad r3596))) (.branch 0 4 (.branch 3 4 (.branch 4 1 .skip (.bad r2621)) (.bad r3595)) (.bad r5150))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r3594)) (.bad r623))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r601)) (.bad r5152))) (.bad r599)) (.bad r2620)) (.bad r622))) (.bad r4418))) (.bad r3593))
theorem valid5617 : node5617.valid ![2,0,8,3,0,0,0,0] ![5,0,8,6,2,2,1,1]=true := by decide +kernel
def node5618 : Tree := .branch 3 3 node5616 node5617
theorem valid5618 : node5618.valid ![2,0,8,2,0,0,0,0] ![5,0,8,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5616,valid5617⟩
def node5619 : Tree := .branch 0 2 node5615 node5618
theorem valid5619 : node5619.valid ![1,0,8,2,0,0,0,0] ![5,0,8,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5615,valid5618⟩
def node5620 : Tree := (.bad r621)
theorem valid5620 : node5620.valid ![1,0,8,2,3,0,0,0] ![5,0,8,6,3,2,1,1]=true := by decide +kernel
def node5621 : Tree := .branch 4 3 node5619 node5620
theorem valid5621 : node5621.valid ![1,0,8,2,0,0,0,0] ![5,0,8,6,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5619,valid5620⟩
def node5622 : Tree := (.bad r621)
theorem valid5622 : node5622.valid ![1,0,8,2,4,0,0,0] ![5,0,8,6,4,2,1,1]=true := by decide +kernel
def node5623 : Tree := .branch 4 4 node5621 node5622
theorem valid5623 : node5623.valid ![1,0,8,2,0,0,0,0] ![5,0,8,6,4,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5621,valid5622⟩
def node5624 : Tree := (.bad r619)
theorem valid5624 : node5624.valid ![1,0,8,2,0,0,0,2] ![5,0,8,6,4,2,1,2]=true := by decide +kernel
def node5625 : Tree := .branch 7 2 node5623 node5624
theorem valid5625 : node5625.valid ![1,0,8,2,0,0,0,0] ![5,0,8,6,4,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5623,valid5624⟩
def node5626 : Tree := (.bad r2627)
theorem valid5626 : node5626.valid ![1,0,8,2,0,0,2,0] ![5,0,8,6,4,2,2,2]=true := by decide +kernel
def node5627 : Tree := .branch 6 2 node5625 node5626
theorem valid5627 : node5627.valid ![1,0,8,2,0,0,0,0] ![5,0,8,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5625,valid5626⟩
def node5628 : Tree := .branch 3 2 node5614 node5627
theorem valid5628 : node5628.valid ![1,0,8,1,0,0,0,0] ![5,0,8,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5614,valid5627⟩
def node5629 : Tree := (.bad r2624)
theorem valid5629 : node5629.valid ![1,0,8,1,0,3,0,0] ![5,0,8,6,4,3,2,2]=true := by decide +kernel
def node5630 : Tree := .branch 5 3 node5628 node5629
theorem valid5630 : node5630.valid ![1,0,8,1,0,0,0,0] ![5,0,8,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5628,valid5629⟩
def node5631 : Tree := .branch 0 1 node5607 node5630
theorem valid5631 : node5631.valid ![0,0,8,1,0,0,0,0] ![5,0,8,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5607,valid5630⟩
def node5632 : Tree := (.bad r547)
theorem valid5632 : node5632.valid ![0,0,8,1,5,0,0,0] ![5,0,8,6,5,3,2,2]=true := by decide +kernel
def node5633 : Tree := .branch 4 5 node5631 node5632
theorem valid5633 : node5633.valid ![0,0,8,1,0,0,0,0] ![5,0,8,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5631,valid5632⟩
def node5634 : Tree := (.bad r582)
theorem valid5634 : node5634.valid ![0,0,8,1,0,0,3,0] ![5,0,8,6,5,3,3,2]=true := by decide +kernel
def node5635 : Tree := .branch 6 3 node5633 node5634
theorem valid5635 : node5635.valid ![0,0,8,1,0,0,0,0] ![5,0,8,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5633,valid5634⟩
def node5636 : Tree := .branch 3 1 node5604 node5635
theorem valid5636 : node5636.valid ![0,0,8,0,0,0,0,0] ![5,0,8,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5604,valid5635⟩
def node5637 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r630))) (.bad r605)) (.bad r629))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 2 .skip (.bad r578))) (.bad r611))) (.bad r609))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r575)) (.bad r610))) (.bad r612)) (.bad r632))) (.bad r608)) (.bad r631)))
theorem valid5637 : node5637.valid ![0,0,9,0,0,0,0,0] ![0,0,9,0,3,3,2,2]=true := by decide +kernel
def node5638 : Tree := (.branch 7 2 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r581))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r614))) (.branch 5 2 (.branch 7 1 .skip (.bad r584)) (.bad r615))) (.bad r613))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r635))) (.branch 5 1 (.branch 4 3 .skip (.bad r589)) (.bad r618))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r587))) (.bad r590)) (.bad r616))) (.bad r586)) (.bad r617))) (.branch 5 2 (.branch 4 3 (.branch 3 3 (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 6 1 .skip (.bad r637))) (.branch 6 1 (.branch 4 2 .skip (.bad r596)) (.bad r620))) (.branch 4 2 (.branch 6 2 (.branch 4 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r549))) (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595))) (.bad r550)) (.bad r635))) (.branch 7 1 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r600)) (.bad r640)))) (.branch 3 4 (.branch 4 1 .skip (.bad r637)) (.bad r623))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r601)) (.bad r639)) (.bad r622))) (.bad r598)) (.bad r638))) (.bad r621)) (.bad r636))) (.bad r634))
theorem valid5638 : node5638.valid ![0,0,9,1,0,0,0,0] ![0,0,9,5,3,3,2,2]=true := by decide +kernel
def node5639 : Tree := .branch 3 1 node5637 node5638
theorem valid5639 : node5639.valid ![0,0,9,0,0,0,0,0] ![0,0,9,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5637,valid5638⟩
def node5640 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r630)) (.bad r2629))) (.bad r605)) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 2 .skip (.bad r578))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r2631))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r2623)) (.bad r632))) (.bad r608)) (.bad r631)) (.bad r2630)))
theorem valid5640 : node5640.valid ![1,0,9,0,0,0,0,0] ![1,0,9,0,3,3,2,2]=true := by decide +kernel
def node5641 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r603))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r630)) (.bad r2629))) (.bad r605)) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r2622))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r2631))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r2623)) (.bad r632))) (.bad r608)) (.bad r631)) (.bad r2630))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r630))) (.branch 5 2 (.branch 7 1 .skip (.bad r628)) (.bad r2629))) (.bad r605)) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2622)) (.bad r3597)))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r2631))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r2623)) (.bad r632))) (.bad r608)) (.bad r631)) (.bad r2630))))
theorem valid5641 : node5641.valid ![2,0,9,0,0,0,0,0] ![5,0,9,0,3,3,2,2]=true := by decide +kernel
def node5642 : Tree := .branch 0 2 node5640 node5641
theorem valid5642 : node5642.valid ![1,0,9,0,0,0,0,0] ![5,0,9,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5640,valid5641⟩
def node5643 : Tree := (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r2632))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r635))) (.branch 4 2 (.branch 5 1 .skip (.bad r618)) (.bad r2626))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r616)) (.bad r2625))) (.bad r617))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r596))) (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637))) (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r595)) (.bad r635))) (.bad r2628))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r623))) (.branch 3 4 (.branch 6 1 .skip (.bad r639)) (.bad r2634))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r640)) (.bad r637)) (.bad r622))) (.bad r2633)) (.bad r638))) (.bad r621)) (.bad r2627)) (.bad r636)))
theorem valid5643 : node5643.valid ![1,0,9,1,0,0,0,0] ![1,0,9,5,3,2,2,1]=true := by decide +kernel
def node5644 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r2632))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2626))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r3599))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r2625)) (.bad r635))) (.bad r617)) (.bad r3598))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)) (.bad r5156)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r2632))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5158))) (.bad r2626))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r3599))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r2625)) (.bad r635))) (.bad r617)) (.bad r3598))))
theorem valid5644 : node5644.valid ![2,0,9,1,0,0,0,0] ![5,0,9,1,3,2,2,1]=true := by decide +kernel
def node5645 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r596))) (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r635)) (.bad r2628)) (.bad r3600))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r623))) (.branch 3 4 (.branch 6 1 .skip (.bad r639)) (.bad r2634))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r622)) (.bad r3602))) (.bad r2633)) (.bad r638))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 0 4 (.branch 3 4 (.branch 4 2 .skip (.bad r2633)) (.bad r3602)) (.bad r5161)))) (.branch 3 3 (.branch 4 1 .skip (.bad r3601)) (.bad r638))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r623)) (.bad r5160))) (.bad r620)) (.bad r637))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 0 4 (.branch 3 3 (.branch 4 2 .skip (.bad r635)) (.bad r622)) (.bad r5159))) (.bad r2634)) (.bad r2628)) (.bad r3600))) (.bad r4419))) (.bad r621)) (.bad r2627)) (.bad r636))
theorem valid5645 : node5645.valid ![2,0,9,2,0,0,0,0] ![5,0,9,5,3,2,2,1]=true := by decide +kernel
def node5646 : Tree := .branch 3 2 node5644 node5645
theorem valid5646 : node5646.valid ![2,0,9,1,0,0,0,0] ![5,0,9,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5644,valid5645⟩
def node5647 : Tree := .branch 0 2 node5643 node5646
theorem valid5647 : node5647.valid ![1,0,9,1,0,0,0,0] ![5,0,9,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5643,valid5646⟩
def node5648 : Tree := (.bad r2624)
theorem valid5648 : node5648.valid ![1,0,9,1,0,3,0,0] ![5,0,9,5,3,3,2,1]=true := by decide +kernel
def node5649 : Tree := .branch 5 3 node5647 node5648
theorem valid5649 : node5649.valid ![1,0,9,1,0,0,0,0] ![5,0,9,5,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5647,valid5648⟩
def node5650 : Tree := (.bad r634)
theorem valid5650 : node5650.valid ![1,0,9,1,0,0,0,2] ![5,0,9,5,3,3,2,2]=true := by decide +kernel
def node5651 : Tree := .branch 7 2 node5649 node5650
theorem valid5651 : node5651.valid ![1,0,9,1,0,0,0,0] ![5,0,9,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5649,valid5650⟩
def node5652 : Tree := .branch 3 1 node5642 node5651
theorem valid5652 : node5652.valid ![1,0,9,0,0,0,0,0] ![5,0,9,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5642,valid5651⟩
def node5653 : Tree := .branch 0 1 node5639 node5652
theorem valid5653 : node5653.valid ![0,0,9,0,0,0,0,0] ![5,0,9,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5639,valid5652⟩
def node5654 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r630))) (.bad r605)) (.bad r629))) (.branch 5 2 (.branch 7 2 (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r643))) (.branch 6 1 (.branch 4 3 .skip (.bad r612)) (.bad r632))) (.branch 4 3 (.branch 6 2 (.branch 4 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r573))) (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611))) (.bad r574)) (.bad r644))) (.bad r631)) (.bad r642)))
theorem valid5654 : node5654.valid ![0,0,10,0,0,0,0,0] ![0,0,10,0,3,3,2,2]=true := by decide +kernel
def node5655 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r645))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r614))) (.branch 7 1 (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r643))) (.branch 4 2 (.branch 6 1 .skip (.bad r645)) (.bad r635))) (.bad r617)) (.bad r642)) (.bad r647))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r650)) (.bad r652)))) (.branch 3 3 (.branch 4 1 .skip (.bad r647)) (.bad r638))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r623)) (.bad r620)) (.bad r637))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r635)) (.bad r622))) (.bad r651)) (.bad r649)) (.bad r645))) (.bad r621)) (.bad r648)) (.bad r636))) (.bad r646)) (.bad r634))
theorem valid5655 : node5655.valid ![0,0,10,1,0,0,0,0] ![0,0,10,4,3,3,2,2]=true := by decide +kernel
def node5656 : Tree := .branch 3 1 node5654 node5655
theorem valid5656 : node5656.valid ![0,0,10,0,0,0,0,0] ![0,0,10,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5654,valid5655⟩
def node5657 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r570))) (.branch 5 2 (.branch 7 1 .skip (.bad r628)) (.bad r2629))) (.bad r629))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r612))) (.bad r643))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r611)) (.bad r644))) (.bad r2631))) (.bad r2630)) (.bad r642)))
theorem valid5657 : node5657.valid ![1,0,10,0,0,0,0,0] ![1,0,10,0,3,3,2,1]=true := by decide +kernel
def node5658 : Tree := (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r645))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r645))) (.branch 5 1 (.branch 6 1 .skip (.bad r643)) (.bad r635))) (.bad r617)) (.bad r642))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r2632)) (.bad r647))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r650)) (.bad r652)))) (.branch 3 3 (.branch 4 1 .skip (.bad r647)) (.bad r638))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637)) (.bad r2638))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r651)) (.bad r649)) (.bad r645)) (.bad r2637))) (.bad r648)) (.bad r636))) (.bad r646)) (.bad r2636))
theorem valid5658 : node5658.valid ![1,0,10,1,0,0,0,0] ![1,0,10,4,3,3,2,1]=true := by decide +kernel
def node5659 : Tree := .branch 3 1 node5657 node5658
theorem valid5659 : node5659.valid ![1,0,10,0,0,0,0,0] ![1,0,10,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5657,valid5658⟩
def node5660 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r629))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r612))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r644)) (.bad r2631)) (.bad r3604))) (.bad r2630)) (.bad r642))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r2629)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3605))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r644)) (.bad r2631)) (.bad r3604))) (.bad r2630)) (.bad r642))))
theorem valid5660 : node5660.valid ![2,0,10,0,0,0,0,0] ![5,0,10,0,3,2,2,1]=true := by decide +kernel
def node5661 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3607)) (.bad r647))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r2632)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r2638))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r649)) (.bad r645)) (.bad r3609))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r652)) (.bad r647)) (.bad r637)) (.bad r2637))) (.bad r636)) (.bad r3608)))
theorem valid5661 : node5661.valid ![2,0,10,1,0,0,0,0] ![2,0,10,4,2,2,1,1]=true := by decide +kernel
def node5662 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3607)) (.bad r647))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r2632)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r2638))) (.branch 0 4 (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r649)) (.bad r645)) (.bad r3609)) (.bad r5169))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r637)) (.bad r2637)) (.bad r4420))) (.bad r636)) (.bad r3608)))
theorem valid5662 : node5662.valid ![3,0,10,1,0,0,0,0] ![5,0,10,4,2,2,1,1]=true := by decide +kernel
def node5663 : Tree := .branch 0 3 node5661 node5662
theorem valid5663 : node5663.valid ![2,0,10,1,0,0,0,0] ![5,0,10,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5661,valid5662⟩
def node5664 : Tree := (.bad r2636)
theorem valid5664 : node5664.valid ![2,0,10,1,3,0,0,0] ![5,0,10,4,3,2,1,1]=true := by decide +kernel
def node5665 : Tree := .branch 4 3 node5663 node5664
theorem valid5665 : node5665.valid ![2,0,10,1,0,0,0,0] ![5,0,10,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5663,valid5664⟩
def node5666 : Tree := (.bad r3606)
theorem valid5666 : node5666.valid ![2,0,10,1,0,0,2,0] ![5,0,10,4,3,2,2,1]=true := by decide +kernel
def node5667 : Tree := .branch 6 2 node5665 node5666
theorem valid5667 : node5667.valid ![2,0,10,1,0,0,0,0] ![5,0,10,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5665,valid5666⟩
def node5668 : Tree := .branch 3 1 node5660 node5667
theorem valid5668 : node5668.valid ![2,0,10,0,0,0,0,0] ![5,0,10,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5660,valid5667⟩
def node5669 : Tree := (.bad r3603)
theorem valid5669 : node5669.valid ![2,0,10,0,0,3,0,0] ![5,0,10,4,3,3,2,1]=true := by decide +kernel

end
end Profile61

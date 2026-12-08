import Profile61Boxes63
import Profile61Rows17
import Profile61Rows2
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows32
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5760 : Tree := .branch 6 3 node5758 node5759
theorem valid5760 : node5760.valid ![2,1,6,1,0,0,0,0] ![5,1,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5758,valid5759⟩
def node5761 : Tree := .branch 0 2 node5755 node5760
theorem valid5761 : node5761.valid ![1,1,6,1,0,0,0,0] ![5,1,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5755,valid5760⟩
def node5762 : Tree := .branch 0 1 node5754 node5761
theorem valid5762 : node5762.valid ![0,1,6,1,0,0,0,0] ![5,1,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5754,valid5761⟩
def node5763 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r551)) (.bad r793))) (.bad r497)) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r499))) (.bad r795))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r504))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r555))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r502)) (.bad r503)) (.bad r556))) (.bad r554))) (.bad r500)) (.bad r552)) (.bad r794)))
theorem valid5763 : node5763.valid ![0,1,6,2,0,0,0,0] ![0,1,6,2,4,3,2,2]=true := by decide +kernel
def node5764 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 4 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r510)) (.bad r559)) (.bad r562))) (.bad r560))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r507)) (.bad r511))) (.bad r561)) (.bad r796))) (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r798))) (.branch 4 1 (.branch 5 1 .skip (.bad r564)) (.bad r566))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r517)) (.bad r515)) (.bad r565))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r523))) (.branch 3 6 (.branch 7 1 .skip (.bad r464)) (.bad r780))) (.branch 3 6 (.branch 5 1 (.branch 7 1 .skip (.bad r521)) (.bad r798)) (.bad r567))) (.bad r520)) (.bad r779)) (.bad r799))) (.bad r563))) (.bad r797)) (.bad r513)) (.bad r558)) (.bad r557))
theorem valid5764 : node5764.valid ![0,1,6,3,0,0,0,0] ![0,1,6,7,4,3,2,2]=true := by decide +kernel
def node5765 : Tree := .branch 3 3 node5763 node5764
theorem valid5765 : node5765.valid ![0,1,6,2,0,0,0,0] ![0,1,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5763,valid5764⟩
def node5766 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r549)) (.bad r551))) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r554)) (.bad r556)))) (.branch 4 2 (.branch 5 1 .skip (.bad r795)) (.bad r2676))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r555)) (.bad r553)) (.bad r2675))) (.bad r552)) (.bad r794)))
theorem valid5766 : node5766.valid ![1,1,6,2,0,0,0,0] ![1,1,6,2,3,2,2,2]=true := by decide +kernel
def node5767 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r549)) (.bad r551))) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r554)) (.bad r556)))) (.branch 4 2 (.branch 5 1 .skip (.bad r795)) (.bad r2676))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r555)) (.bad r553)) (.bad r2675))) (.bad r552)) (.bad r794)))
theorem valid5767 : node5767.valid ![2,1,6,2,0,0,0,0] ![2,1,6,2,3,2,2,2]=true := by decide +kernel
def node5768 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r549))) (.branch 6 1 (.branch 7 1 .skip (.bad r551)) (.bad r793))) (.bad r497)) (.bad r550))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549))) (.bad r551))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r6525)))) (.bad r5230))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6369)) (.bad r554))) (.bad r556))) (.branch 4 2 (.branch 5 1 .skip (.bad r795)) (.bad r2676))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r6370)) (.bad r555))) (.bad r553)) (.bad r2675))) (.bad r552)) (.bad r794)))
theorem valid5768 : node5768.valid ![3,1,6,2,0,0,0,0] ![5,1,6,2,3,2,2,2]=true := by decide +kernel
def node5769 : Tree := .branch 0 3 node5767 node5768
theorem valid5769 : node5769.valid ![2,1,6,2,0,0,0,0] ![5,1,6,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5767,valid5768⟩
def node5770 : Tree := .branch 0 2 node5766 node5769
theorem valid5770 : node5770.valid ![1,1,6,2,0,0,0,0] ![5,1,6,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5766,valid5769⟩
def node5771 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r560))) (.branch 5 1 (.branch 4 2 .skip (.bad r561)) (.bad r2678))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r559))) (.bad r562)) (.bad r796))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r566))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r798))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 6 .skip (.bad r780))) (.branch 3 6 (.branch 5 1 .skip (.bad r798)) (.bad r567))) (.bad r779)) (.bad r2615)) (.bad r799))) (.bad r2613)))
theorem valid5771 : node5771.valid ![1,1,6,3,0,0,0,0] ![1,1,6,7,2,2,1,1]=true := by decide +kernel
def node5772 : Tree := (.branch 0 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r2612)))) (.branch 5 1 (.branch 4 2 .skip (.bad r561)) (.bad r2678))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r559))) (.bad r562)) (.bad r796))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r2612)))) (.branch 5 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6372)) (.bad r561))) (.bad r2678))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 (.branch 0 5 .skip (.bad r6371)) (.bad r508)) (.bad r559))) (.bad r562)) (.bad r796))))
theorem valid5772 : node5772.valid ![2,1,6,3,0,0,0,0] ![5,1,6,3,2,2,1,1]=true := by decide +kernel
def node5773 : Tree := (.branch 5 2 (.branch 0 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r566))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r798))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 6 .skip (.bad r780))) (.branch 3 6 (.branch 5 1 .skip (.bad r798)) (.bad r567))) (.bad r779)) (.bad r2615)) (.bad r799))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 6 (.branch 3 5 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5128))) (.branch 4 2 (.branch 0 5 .skip (.bad r6376)) (.bad r779))) (.bad r567))) (.branch 0 4 (.branch 3 5 (.branch 4 1 .skip (.bad r566)) (.bad r2615)) (.bad r5234))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614)) (.bad r799))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r780)) (.bad r5129))) (.bad r564)) (.bad r565)) (.bad r798))) (.bad r4494))) (.bad r2613))
theorem valid5773 : node5773.valid ![2,1,6,4,0,0,0,0] ![5,1,6,7,2,2,1,1]=true := by decide +kernel
def node5774 : Tree := .branch 3 4 node5772 node5773
theorem valid5774 : node5774.valid ![2,1,6,3,0,0,0,0] ![5,1,6,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5772,valid5773⟩
def node5775 : Tree := .branch 0 2 node5771 node5774
theorem valid5775 : node5775.valid ![1,1,6,3,0,0,0,0] ![5,1,6,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5771,valid5774⟩
def node5776 : Tree := (.bad r797)
theorem valid5776 : node5776.valid ![1,1,6,3,3,0,0,0] ![5,1,6,7,3,2,1,1]=true := by decide +kernel
def node5777 : Tree := .branch 4 3 node5775 node5776
theorem valid5777 : node5777.valid ![1,1,6,3,0,0,0,0] ![5,1,6,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5775,valid5776⟩
def node5778 : Tree := (.bad r557)
theorem valid5778 : node5778.valid ![1,1,6,3,0,0,0,2] ![5,1,6,7,3,2,1,2]=true := by decide +kernel
def node5779 : Tree := .branch 7 2 node5777 node5778
theorem valid5779 : node5779.valid ![1,1,6,3,0,0,0,0] ![5,1,6,7,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5777,valid5778⟩
def node5780 : Tree := (.bad r2677)
theorem valid5780 : node5780.valid ![1,1,6,3,0,0,2,0] ![5,1,6,7,3,2,2,2]=true := by decide +kernel
def node5781 : Tree := .branch 6 2 node5779 node5780
theorem valid5781 : node5781.valid ![1,1,6,3,0,0,0,0] ![5,1,6,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5779,valid5780⟩
def node5782 : Tree := .branch 3 3 node5770 node5781
theorem valid5782 : node5782.valid ![1,1,6,2,0,0,0,0] ![5,1,6,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5770,valid5781⟩
def node5783 : Tree := (.bad r2611)
theorem valid5783 : node5783.valid ![1,1,6,2,4,0,0,0] ![5,1,6,7,4,2,2,2]=true := by decide +kernel
def node5784 : Tree := .branch 4 4 node5782 node5783
theorem valid5784 : node5784.valid ![1,1,6,2,0,0,0,0] ![5,1,6,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5782,valid5783⟩
def node5785 : Tree := (.bad r2674)
theorem valid5785 : node5785.valid ![1,1,6,2,0,3,0,0] ![5,1,6,7,4,3,2,2]=true := by decide +kernel
def node5786 : Tree := .branch 5 3 node5784 node5785
theorem valid5786 : node5786.valid ![1,1,6,2,0,0,0,0] ![5,1,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5784,valid5785⟩
def node5787 : Tree := .branch 0 1 node5765 node5786
theorem valid5787 : node5787.valid ![0,1,6,2,0,0,0,0] ![5,1,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5765,valid5786⟩
def node5788 : Tree := (.bad r548)
theorem valid5788 : node5788.valid ![0,1,6,2,0,0,3,0] ![5,1,6,7,4,3,3,2]=true := by decide +kernel
def node5789 : Tree := .branch 6 3 node5787 node5788
theorem valid5789 : node5789.valid ![0,1,6,2,0,0,0,0] ![5,1,6,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5787,valid5788⟩
def node5790 : Tree := .branch 3 2 node5762 node5789
theorem valid5790 : node5790.valid ![0,1,6,1,0,0,0,0] ![5,1,6,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5762,valid5789⟩
def node5791 : Tree := (.bad r547)
theorem valid5791 : node5791.valid ![0,1,6,1,5,0,0,0] ![5,1,6,7,5,3,3,2]=true := by decide +kernel
def node5792 : Tree := .branch 4 5 node5790 node5791
theorem valid5792 : node5792.valid ![0,1,6,1,0,0,0,0] ![5,1,6,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5790,valid5791⟩
def node5793 : Tree := (.bad r539)
theorem valid5793 : node5793.valid ![0,1,6,1,0,4,0,0] ![5,1,6,7,5,4,3,2]=true := by decide +kernel
def node5794 : Tree := .branch 5 4 node5792 node5793
theorem valid5794 : node5794.valid ![0,1,6,1,0,0,0,0] ![5,1,6,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5792,valid5793⟩
def node5795 : Tree := (.bad r485)
theorem valid5795 : node5795.valid ![0,1,6,1,0,0,0,3] ![5,1,6,7,5,4,3,3]=true := by decide +kernel
def node5796 : Tree := .branch 7 3 node5794 node5795
theorem valid5796 : node5796.valid ![0,1,6,1,0,0,0,0] ![5,1,6,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5794,valid5795⟩
def node5797 : Tree := .branch 3 1 node5753 node5796
theorem valid5797 : node5797.valid ![0,1,6,0,0,0,0,0] ![5,1,6,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5753,valid5796⟩
def node5798 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r570))) (.bad r569))) (.bad r525))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r575)) (.bad r802))) (.bad r528)) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r530))) (.bad r804))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r535))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r579))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r533)) (.bad r534)) (.bad r580))) (.bad r578))) (.bad r531)) (.bad r576)) (.bad r803))) (.bad r572)))
theorem valid5798 : node5798.valid ![0,1,7,0,0,0,0,0] ![0,1,7,0,5,3,3,2]=true := by decide +kernel
def node5799 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r570))) (.bad r569))) (.bad r525))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r528)) (.bad r573)) (.bad r575))) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r578)) (.bad r580)))) (.branch 4 3 (.branch 5 1 .skip (.bad r804)) (.bad r2681))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r579)) (.bad r577)) (.bad r2680))) (.bad r576)) (.bad r803))) (.bad r572)) (.bad r2679)))
theorem valid5799 : node5799.valid ![1,1,7,0,0,0,0,0] ![1,1,7,0,4,3,3,2]=true := by decide +kernel
def node5800 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3672))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r570))) (.bad r525)) (.bad r3673))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r800)))) (.bad r3672))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526)) (.bad r5237))) (.bad r570))) (.bad r525)) (.bad r3673))))
theorem valid5800 : node5800.valid ![2,1,7,0,0,0,0,0] ![5,1,7,0,0,3,3,2]=true := by decide +kernel
def node5801 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r528)) (.bad r573)) (.bad r575))) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r578)) (.bad r580)))) (.branch 4 3 (.branch 5 1 .skip (.bad r804)) (.bad r2681))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r579)) (.bad r577)) (.bad r2680))) (.bad r576)) (.bad r803)))
theorem valid5801 : node5801.valid ![2,1,7,0,1,0,0,0] ![2,1,7,0,4,2,2,2]=true := by decide +kernel
def node5802 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r573))) (.branch 6 1 (.branch 7 1 .skip (.bad r575)) (.bad r802))) (.bad r528)) (.bad r574))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573))) (.bad r575))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r6531)))) (.bad r5238))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r6379)) (.bad r578))) (.bad r580))) (.branch 4 3 (.branch 5 1 .skip (.bad r804)) (.bad r2681))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 0 5 .skip (.bad r6380)) (.bad r579))) (.bad r577)) (.bad r2680))) (.bad r576)) (.bad r803)))
theorem valid5802 : node5802.valid ![3,1,7,0,1,0,0,0] ![5,1,7,0,4,2,2,2]=true := by decide +kernel
def node5803 : Tree := .branch 0 3 node5801 node5802
theorem valid5803 : node5803.valid ![2,1,7,0,1,0,0,0] ![5,1,7,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5801,valid5802⟩
def node5804 : Tree := (.bad r572)
theorem valid5804 : node5804.valid ![2,1,7,0,1,0,3,0] ![5,1,7,0,4,2,3,2]=true := by decide +kernel
def node5805 : Tree := .branch 6 3 node5803 node5804
theorem valid5805 : node5805.valid ![2,1,7,0,1,0,0,0] ![5,1,7,0,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5803,valid5804⟩
def node5806 : Tree := (.bad r2679)
theorem valid5806 : node5806.valid ![2,1,7,0,1,3,0,0] ![5,1,7,0,4,3,3,2]=true := by decide +kernel
def node5807 : Tree := .branch 5 3 node5805 node5806
theorem valid5807 : node5807.valid ![2,1,7,0,1,0,0,0] ![5,1,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5805,valid5806⟩
def node5808 : Tree := .branch 4 1 node5800 node5807
theorem valid5808 : node5808.valid ![2,1,7,0,0,0,0,0] ![5,1,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5800,valid5807⟩
def node5809 : Tree := .branch 0 2 node5799 node5808
theorem valid5809 : node5809.valid ![1,1,7,0,0,0,0,0] ![5,1,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5799,valid5808⟩
def node5810 : Tree := (.bad r2616)
theorem valid5810 : node5810.valid ![1,1,7,0,5,0,0,0] ![5,1,7,0,5,3,3,2]=true := by decide +kernel
def node5811 : Tree := .branch 4 5 node5809 node5810
theorem valid5811 : node5811.valid ![1,1,7,0,0,0,0,0] ![5,1,7,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5809,valid5810⟩
def node5812 : Tree := .branch 0 1 node5798 node5811
theorem valid5812 : node5812.valid ![0,1,7,0,0,0,0,0] ![5,1,7,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5798,valid5811⟩
def node5813 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r537))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r538))) (.bad r806))) (.bad r583)) (.bad r805))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r544)) (.bad r587)) (.bad r590))) (.bad r588))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r541)) (.bad r545))) (.bad r589)) (.bad r807))) (.bad r586)) (.bad r585)))
theorem valid5813 : node5813.valid ![0,1,7,1,0,0,0,0] ![0,1,7,1,3,3,2,2]=true := by decide +kernel
def node5814 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549))) (.bad r551))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r810))) (.branch 4 2 (.branch 5 1 .skip (.bad r594)) (.bad r596))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r555)) (.bad r553)) (.bad r595))) (.bad r593))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r561))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812))) (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r559)) (.bad r810))) (.bad r599))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r799))) (.branch 3 5 (.branch 6 1 .skip (.bad r565)) (.bad r601))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r567)) (.bad r812)) (.bad r798))) (.bad r600)) (.bad r813))) (.bad r797)) (.bad r598)) (.bad r811))) (.bad r592)) (.bad r809))
theorem valid5814 : node5814.valid ![0,1,7,2,0,0,0,0] ![0,1,7,6,3,3,2,2]=true := by decide +kernel
def node5815 : Tree := .branch 3 2 node5813 node5814
theorem valid5815 : node5815.valid ![0,1,7,1,0,0,0,0] ![0,1,7,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5813,valid5814⟩
def node5816 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r806)) (.bad r2682))) (.bad r583)) (.bad r805))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r588))) (.branch 5 1 (.branch 4 3 .skip (.bad r589)) (.bad r2684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r587))) (.bad r590)) (.bad r807))) (.bad r586)) (.bad r585)) (.bad r2683)))
theorem valid5816 : node5816.valid ![1,1,7,1,0,0,0,0] ![1,1,7,1,3,3,2,2]=true := by decide +kernel
def node5817 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r487))) (.branch 5 2 (.branch 7 1 .skip (.bad r584)) (.bad r2682))) (.bad r583)) (.bad r805))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r2617)))) (.branch 5 1 (.branch 4 3 .skip (.bad r589)) (.bad r2684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r587))) (.bad r590)) (.bad r807))) (.bad r586)) (.bad r585)) (.bad r2683)))
theorem valid5817 : node5817.valid ![2,1,7,1,0,0,0,0] ![2,1,7,1,3,3,2,2]=true := by decide +kernel
def node5818 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r6381))) (.bad r806))) (.branch 5 2 (.branch 7 1 .skip (.bad r584)) (.bad r2682))) (.bad r583)) (.bad r805))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r2617)))) (.branch 5 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r6383)) (.bad r589))) (.bad r2684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 (.branch 0 5 .skip (.bad r6382)) (.bad r542)) (.bad r587))) (.bad r590)) (.bad r807))) (.bad r586)) (.bad r585)) (.bad r2683)))
theorem valid5818 : node5818.valid ![3,1,7,1,0,0,0,0] ![5,1,7,1,3,3,2,2]=true := by decide +kernel
def node5819 : Tree := .branch 0 3 node5817 node5818
theorem valid5819 : node5819.valid ![2,1,7,1,0,0,0,0] ![5,1,7,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5817,valid5818⟩
def node5820 : Tree := .branch 0 2 node5816 node5819
theorem valid5820 : node5820.valid ![1,1,7,1,0,0,0,0] ![5,1,7,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5816,valid5819⟩
def node5821 : Tree := (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r2685))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595)) (.bad r810))) (.bad r593)) (.bad r2618))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r561))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r810)) (.bad r599)) (.bad r2620))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r799))) (.branch 3 5 (.branch 6 1 .skip (.bad r565)) (.bad r601))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r567)) (.bad r812)) (.bad r798))) (.bad r600)) (.bad r813))) (.bad r797)) (.bad r598)) (.bad r811)))
theorem valid5821 : node5821.valid ![1,1,7,2,0,0,0,0] ![1,1,7,6,3,2,2,1]=true := by decide +kernel
def node5822 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r2685))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595)) (.bad r810))) (.bad r593)) (.bad r2618))) (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 0 5 .skip (.bad r6385)) (.bad r550))) (.bad r591))) (.branch 6 1 (.branch 5 1 .skip (.branch 5 2 (.branch 0 5 .skip (.bad r6386)) (.bad r551))) (.bad r2685))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5138))) (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595)) (.bad r810))) (.bad r593)) (.bad r2618))))
theorem valid5822 : node5822.valid ![2,1,7,2,0,0,0,0] ![5,1,7,2,3,2,2,1]=true := by decide +kernel
def node5823 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r2621))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r810)) (.bad r599)) (.bad r2620))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r799))) (.branch 3 5 (.branch 6 1 .skip (.bad r565)) (.bad r601))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r812)) (.bad r798)) (.bad r3674))) (.bad r600)) (.bad r813))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.branch 3 4 (.branch 0 5 .skip (.bad r6390)) (.bad r600))) (.bad r3674))) (.branch 3 4 (.branch 4 1 .skip (.bad r2621)) (.bad r813))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r799)) (.bad r5140))) (.bad r597)) (.bad r812))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 2 (.branch 3 4 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5139))) (.branch 4 1 (.branch 0 5 .skip (.bad r6392)) (.bad r798))) (.bad r810)) (.bad r601)) (.bad r599)) (.bad r2620))) (.bad r4495))) (.bad r797)) (.bad r598)) (.bad r811))
theorem valid5823 : node5823.valid ![2,1,7,3,0,0,0,0] ![5,1,7,6,3,2,2,1]=true := by decide +kernel
def node5824 : Tree := .branch 3 3 node5822 node5823
theorem valid5824 : node5824.valid ![2,1,7,2,0,0,0,0] ![5,1,7,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5822,valid5823⟩
def node5825 : Tree := .branch 0 2 node5821 node5824
theorem valid5825 : node5825.valid ![1,1,7,2,0,0,0,0] ![5,1,7,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5821,valid5824⟩
def node5826 : Tree := (.bad r592)
theorem valid5826 : node5826.valid ![1,1,7,2,0,3,0,0] ![5,1,7,6,3,3,2,1]=true := by decide +kernel
def node5827 : Tree := .branch 5 3 node5825 node5826
theorem valid5827 : node5827.valid ![1,1,7,2,0,0,0,0] ![5,1,7,6,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5825,valid5826⟩
def node5828 : Tree := (.bad r809)
theorem valid5828 : node5828.valid ![1,1,7,2,0,0,0,2] ![5,1,7,6,3,3,2,2]=true := by decide +kernel
def node5829 : Tree := .branch 7 2 node5827 node5828
theorem valid5829 : node5829.valid ![1,1,7,2,0,0,0,0] ![5,1,7,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5827,valid5828⟩
def node5830 : Tree := .branch 3 2 node5820 node5829
theorem valid5830 : node5830.valid ![1,1,7,1,0,0,0,0] ![5,1,7,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5820,valid5829⟩
def node5831 : Tree := .branch 0 1 node5815 node5830
theorem valid5831 : node5831.valid ![0,1,7,1,0,0,0,0] ![5,1,7,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5815,valid5830⟩
def node5832 : Tree := (.bad r808)
theorem valid5832 : node5832.valid ![0,1,7,1,4,0,0,0] ![5,1,7,6,4,3,2,2]=true := by decide +kernel
def node5833 : Tree := .branch 4 4 node5831 node5832
theorem valid5833 : node5833.valid ![0,1,7,1,0,0,0,0] ![5,1,7,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5831,valid5832⟩
def node5834 : Tree := (.bad r547)
theorem valid5834 : node5834.valid ![0,1,7,1,5,0,0,0] ![5,1,7,6,5,3,2,2]=true := by decide +kernel
def node5835 : Tree := .branch 4 5 node5833 node5834
theorem valid5835 : node5835.valid ![0,1,7,1,0,0,0,0] ![5,1,7,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5833,valid5834⟩
def node5836 : Tree := (.bad r582)
theorem valid5836 : node5836.valid ![0,1,7,1,0,0,3,0] ![5,1,7,6,5,3,3,2]=true := by decide +kernel
def node5837 : Tree := .branch 6 3 node5835 node5836
theorem valid5837 : node5837.valid ![0,1,7,1,0,0,0,0] ![5,1,7,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5835,valid5836⟩
def node5838 : Tree := .branch 3 1 node5812 node5837
theorem valid5838 : node5838.valid ![0,1,7,0,0,0,0,0] ![5,1,7,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5812,valid5837⟩
def node5839 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r816))) (.bad r605))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573))) (.bad r575))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r818))) (.branch 4 3 (.branch 5 1 .skip (.bad r610)) (.bad r612))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r579)) (.bad r577)) (.bad r611))) (.bad r609))) (.bad r608)) (.bad r817)))
theorem valid5839 : node5839.valid ![0,1,8,0,0,0,0,0] ![0,1,8,0,4,3,2,2]=true := by decide +kernel
def node5840 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r604))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r2687))) (.bad r605)) (.bad r2686))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r2688))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r2623))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611)) (.bad r818))) (.bad r609)) (.bad r2622))) (.bad r608)) (.bad r817)))
theorem valid5840 : node5840.valid ![1,1,8,0,0,0,0,0] ![1,1,8,0,4,3,2,2]=true := by decide +kernel
def node5841 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r603))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r2687))) (.bad r605)) (.bad r2686))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2687))) (.branch 7 1 (.branch 5 3 .skip (.bad r571)) (.bad r816))) (.bad r605)) (.bad r2686))))
theorem valid5841 : node5841.valid ![2,1,8,0,0,0,0,0] ![5,1,8,0,0,3,2,2]=true := by decide +kernel
def node5842 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r2688))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r2623))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611)) (.bad r818))) (.bad r609)) (.bad r2622))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r607)) (.bad r5246)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r2688))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 .skip (.bad r5145))) (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r2623))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611)) (.bad r818))) (.bad r609)) (.bad r2622)))) (.bad r608)) (.bad r817))
theorem valid5842 : node5842.valid ![2,1,8,0,1,0,0,0] ![5,1,8,0,4,3,2,2]=true := by decide +kernel
def node5843 : Tree := .branch 4 1 node5841 node5842
theorem valid5843 : node5843.valid ![2,1,8,0,0,0,0,0] ![5,1,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5841,valid5842⟩
def node5844 : Tree := .branch 0 2 node5840 node5843
theorem valid5844 : node5844.valid ![1,1,8,0,0,0,0,0] ![5,1,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5840,valid5843⟩
def node5845 : Tree := .branch 0 1 node5839 node5844
theorem valid5845 : node5845.valid ![0,1,8,0,0,0,0,0] ![5,1,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5839,valid5844⟩
def node5846 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r614))) (.branch 5 2 (.branch 7 1 .skip (.bad r584)) (.bad r615))) (.bad r583)) (.bad r613))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r589))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r587)) (.bad r818))) (.bad r618))) (.bad r585)) (.bad r617)) (.bad r820)))
theorem valid5846 : node5846.valid ![0,1,8,1,0,0,0,0] ![0,1,8,1,3,3,2,2]=true := by decide +kernel
def node5847 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r822))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r595))) (.branch 5 1 (.branch 6 1 .skip (.bad r821)) (.bad r810))) (.bad r593)) (.bad r820))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r620)) (.bad r823))) (.branch 5 2 (.branch 6 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r823))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r822)) (.bad r622))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 5 .skip (.bad r601))) (.branch 3 5 (.branch 5 1 .skip (.bad r622)) (.bad r824))) (.bad r600)) (.bad r813)) (.bad r623))) (.bad r598)) (.bad r811))) (.bad r592)) (.bad r621)) (.bad r619))
theorem valid5847 : node5847.valid ![0,1,8,2,0,0,0,0] ![0,1,8,6,3,3,2,2]=true := by decide +kernel
def node5848 : Tree := .branch 3 2 node5846 node5847
theorem valid5848 : node5848.valid ![0,1,8,1,0,0,0,0] ![0,1,8,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5846,valid5847⟩
def node5849 : Tree := (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r614))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r589))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r618)) (.bad r2625))) (.bad r617)) (.bad r820))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r810)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2628)) (.bad r823))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r620)) (.bad r822))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r600)) (.bad r824)))) (.branch 3 4 (.branch 4 1 .skip (.bad r823)) (.bad r813))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812)) (.bad r623))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r601)) (.bad r599)) (.bad r822)) (.bad r622))) (.bad r811))) (.bad r621)) (.bad r2627)))
theorem valid5849 : node5849.valid ![1,1,8,1,0,0,0,0] ![1,1,8,5,3,2,2,1]=true := by decide +kernel

end
end Profile61

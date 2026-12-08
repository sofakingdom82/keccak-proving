import Profile61Boxes64
import Profile61Rows17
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
def node5850 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r614))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2626))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r618)) (.bad r2625))) (.bad r617)) (.bad r820))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r614))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6401))) (.bad r2626))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r818)) (.bad r5147))) (.bad r618)) (.bad r2625))) (.bad r617)) (.bad r820))))
theorem valid5850 : node5850.valid ![2,1,8,1,0,0,0,0] ![5,1,8,1,3,2,2,1]=true := by decide +kernel
def node5851 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r810)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2628)) (.bad r823))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r620)) (.bad r822))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r813))) (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r623))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r822)) (.bad r3676))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r824)) (.bad r823)) (.bad r812)) (.bad r622))) (.bad r811)) (.bad r3675)))
theorem valid5851 : node5851.valid ![2,1,8,2,0,0,0,0] ![2,1,8,5,2,2,1,1]=true := by decide +kernel
def node5852 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5148))) (.branch 5 2 (.branch 0 5 .skip (.bad r6404)) (.bad r820))) (.bad r810))) (.branch 4 1 (.branch 5 1 .skip (.bad r2628)) (.bad r823))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r821)) (.bad r5149))) (.bad r620)) (.bad r822))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 5 .skip (.bad r5153))) (.branch 0 4 (.branch 3 4 .skip (.bad r813)) (.bad r5150))) (.branch 3 4 (.branch 7 1 (.branch 0 5 .skip (.bad r6405)) (.bad r597)) (.bad r623))) (.branch 0 4 (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r822)) (.bad r3676)) (.bad r5251))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r812)) (.bad r622)) (.bad r4496))) (.bad r811)) (.bad r3675)))
theorem valid5852 : node5852.valid ![3,1,8,2,0,0,0,0] ![5,1,8,5,2,2,1,1]=true := by decide +kernel
def node5853 : Tree := .branch 0 3 node5851 node5852
theorem valid5853 : node5853.valid ![2,1,8,2,0,0,0,0] ![5,1,8,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5851,valid5852⟩
def node5854 : Tree := (.bad r621)
theorem valid5854 : node5854.valid ![2,1,8,2,3,0,0,0] ![5,1,8,5,3,2,1,1]=true := by decide +kernel
def node5855 : Tree := .branch 4 3 node5853 node5854
theorem valid5855 : node5855.valid ![2,1,8,2,0,0,0,0] ![5,1,8,5,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5853,valid5854⟩
def node5856 : Tree := (.bad r2627)
theorem valid5856 : node5856.valid ![2,1,8,2,0,0,2,0] ![5,1,8,5,3,2,2,1]=true := by decide +kernel
def node5857 : Tree := .branch 6 2 node5855 node5856
theorem valid5857 : node5857.valid ![2,1,8,2,0,0,0,0] ![5,1,8,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5855,valid5856⟩
def node5858 : Tree := .branch 3 2 node5850 node5857
theorem valid5858 : node5858.valid ![2,1,8,1,0,0,0,0] ![5,1,8,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5850,valid5857⟩
def node5859 : Tree := .branch 0 2 node5849 node5858
theorem valid5859 : node5859.valid ![1,1,8,1,0,0,0,0] ![5,1,8,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5849,valid5858⟩
def node5860 : Tree := (.bad r2690)
theorem valid5860 : node5860.valid ![1,1,8,6,0,0,0,0] ![5,1,8,6,3,2,2,1]=true := by decide +kernel
def node5861 : Tree := .branch 3 6 node5859 node5860
theorem valid5861 : node5861.valid ![1,1,8,1,0,0,0,0] ![5,1,8,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5859,valid5860⟩
def node5862 : Tree := (.bad r2624)
theorem valid5862 : node5862.valid ![1,1,8,1,0,3,0,0] ![5,1,8,6,3,3,2,1]=true := by decide +kernel
def node5863 : Tree := .branch 5 3 node5861 node5862
theorem valid5863 : node5863.valid ![1,1,8,1,0,0,0,0] ![5,1,8,6,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5861,valid5862⟩
def node5864 : Tree := (.bad r2689)
theorem valid5864 : node5864.valid ![1,1,8,1,0,0,0,2] ![5,1,8,6,3,3,2,2]=true := by decide +kernel
def node5865 : Tree := .branch 7 2 node5863 node5864
theorem valid5865 : node5865.valid ![1,1,8,1,0,0,0,0] ![5,1,8,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5863,valid5864⟩
def node5866 : Tree := .branch 0 1 node5848 node5865
theorem valid5866 : node5866.valid ![0,1,8,1,0,0,0,0] ![5,1,8,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5848,valid5865⟩
def node5867 : Tree := (.bad r808)
theorem valid5867 : node5867.valid ![0,1,8,1,4,0,0,0] ![5,1,8,6,4,3,2,2]=true := by decide +kernel
def node5868 : Tree := .branch 4 4 node5866 node5867
theorem valid5868 : node5868.valid ![0,1,8,1,0,0,0,0] ![5,1,8,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5866,valid5867⟩
def node5869 : Tree := .branch 3 1 node5845 node5868
theorem valid5869 : node5869.valid ![0,1,8,0,0,0,0,0] ![5,1,8,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5845,valid5868⟩
def node5870 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r605)) (.bad r630))) (.bad r629))) (.branch 7 2 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r826))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r611))) (.branch 5 1 (.branch 6 1 .skip (.bad r829)) (.bad r818))) (.bad r609)) (.bad r828))) (.branch 4 2 (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r632)) (.bad r827))) (.bad r631)))
theorem valid5870 : node5870.valid ![0,1,9,0,0,0,0,0] ![0,1,9,0,3,2,2,2]=true := by decide +kernel
def node5871 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r615))) (.bad r831))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r826)) (.bad r635))) (.bad r820))) (.branch 5 2 (.branch 4 3 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r823))) (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r635)) (.bad r831)) (.bad r822))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r623))) (.branch 3 4 (.branch 6 1 .skip (.bad r639)) (.bad r833))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 3 5 (.row 2) (.bad r640))) (.bad r637)) (.bad r622))) (.bad r832)) (.bad r638))) (.bad r621)) (.bad r636))) (.bad r634)) (.bad r830))
theorem valid5871 : node5871.valid ![0,1,9,1,0,0,0,0] ![0,1,9,5,3,2,2,2]=true := by decide +kernel
def node5872 : Tree := .branch 3 1 node5870 node5871
theorem valid5872 : node5872.valid ![0,1,9,0,0,0,0,0] ![0,1,9,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5870,valid5871⟩
def node5873 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r605)) (.bad r628)) (.bad r630))) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r828)) (.bad r818)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2631)) (.bad r827))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r829)) (.bad r632)) (.bad r826))) (.bad r631)) (.bad r2630)))
theorem valid5873 : node5873.valid ![1,1,9,0,0,0,0,0] ![1,1,9,0,3,2,2,2]=true := by decide +kernel
def node5874 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r615))) (.bad r831))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r826)) (.bad r635))) (.bad r820))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r832)) (.bad r2691)))) (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r638))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r623)) (.bad r620)) (.bad r637))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r635)) (.bad r622))) (.bad r833)) (.bad r831)) (.bad r822))) (.bad r621)) (.bad r636))) (.bad r634)) (.bad r830))
theorem valid5874 : node5874.valid ![1,1,9,1,0,0,0,0] ![1,1,9,4,3,2,2,2]=true := by decide +kernel
def node5875 : Tree := .branch 3 1 node5873 node5874
theorem valid5875 : node5875.valid ![1,1,9,0,0,0,0,0] ![1,1,9,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5873,valid5874⟩
def node5876 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r605)) (.bad r628)) (.bad r630))) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r828)) (.bad r818)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2631)) (.bad r827))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r829)) (.bad r632)) (.bad r826))) (.bad r631)) (.bad r2630)))
theorem valid5876 : node5876.valid ![2,1,9,0,0,0,0,0] ![2,1,9,0,3,2,2,2]=true := by decide +kernel
def node5877 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r628))) (.branch 6 1 (.branch 7 1 .skip (.bad r630)) (.bad r2629))) (.bad r605)) (.bad r629))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r5252))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r628))) (.branch 6 1 (.branch 7 1 .skip (.bad r630)) (.bad r2629))) (.bad r605)) (.bad r629))) (.branch 6 2 (.branch 7 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2629))) (.bad r6543))) (.bad r6407)) (.bad r6542)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r828)) (.bad r5154))) (.bad r818))) (.branch 4 2 (.branch 5 1 .skip (.bad r2631)) (.bad r827))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r829)) (.bad r5155))) (.bad r632)) (.bad r826))) (.bad r631)) (.bad r2630)))
theorem valid5877 : node5877.valid ![3,1,9,0,0,0,0,0] ![5,1,9,0,3,2,2,2]=true := by decide +kernel
def node5878 : Tree := .branch 0 3 node5876 node5877
theorem valid5878 : node5878.valid ![2,1,9,0,0,0,0,0] ![5,1,9,0,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5876,valid5877⟩
def node5879 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r831))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r615)) (.bad r826))) (.bad r821)) (.bad r2632))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r832)) (.bad r2691)))) (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r638))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637)) (.bad r3679))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r833)) (.bad r831)) (.bad r822)) (.bad r3678))) (.bad r636)))
theorem valid5879 : node5879.valid ![2,1,9,1,0,0,0,0] ![2,1,9,4,2,2,1,1]=true := by decide +kernel
def node5880 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)) (.bad r5254)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r827)) (.bad r5157))) (.bad r831))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r615)) (.bad r826)) (.bad r5156))) (.bad r821)) (.bad r2632))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 0 4 (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r3679)) (.bad r5255))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r822)) (.bad r4498))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r2691)) (.bad r5161))) (.bad r823)) (.bad r637)) (.bad r3678))) (.bad r636)) (.bad r4497)))
theorem valid5880 : node5880.valid ![3,1,9,1,0,0,0,0] ![5,1,9,4,2,2,1,1]=true := by decide +kernel
def node5881 : Tree := .branch 0 3 node5879 node5880
theorem valid5881 : node5881.valid ![2,1,9,1,0,0,0,0] ![5,1,9,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5879,valid5880⟩
def node5882 : Tree := (.bad r3677)
theorem valid5882 : node5882.valid ![2,1,9,1,3,0,0,0] ![5,1,9,4,3,2,1,1]=true := by decide +kernel
def node5883 : Tree := .branch 4 3 node5881 node5882
theorem valid5883 : node5883.valid ![2,1,9,1,0,0,0,0] ![5,1,9,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5881,valid5882⟩
def node5884 : Tree := (.bad r634)
theorem valid5884 : node5884.valid ![2,1,9,1,0,0,0,2] ![5,1,9,4,3,2,1,2]=true := by decide +kernel
def node5885 : Tree := .branch 7 2 node5883 node5884
theorem valid5885 : node5885.valid ![2,1,9,1,0,0,0,0] ![5,1,9,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5883,valid5884⟩
def node5886 : Tree := (.bad r830)
theorem valid5886 : node5886.valid ![2,1,9,1,0,0,2,0] ![5,1,9,4,3,2,2,2]=true := by decide +kernel
def node5887 : Tree := .branch 6 2 node5885 node5886
theorem valid5887 : node5887.valid ![2,1,9,1,0,0,0,0] ![5,1,9,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5885,valid5886⟩
def node5888 : Tree := .branch 3 1 node5878 node5887
theorem valid5888 : node5888.valid ![2,1,9,0,0,0,0,0] ![5,1,9,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5878,valid5887⟩
def node5889 : Tree := .branch 0 2 node5875 node5888
theorem valid5889 : node5889.valid ![1,1,9,0,0,0,0,0] ![5,1,9,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5875,valid5888⟩
def node5890 : Tree := (.bad r2692)
theorem valid5890 : node5890.valid ![1,1,9,5,0,0,0,0] ![5,1,9,5,3,2,2,2]=true := by decide +kernel
def node5891 : Tree := .branch 3 5 node5889 node5890
theorem valid5891 : node5891.valid ![1,1,9,0,0,0,0,0] ![5,1,9,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5889,valid5890⟩
def node5892 : Tree := .branch 0 1 node5872 node5891
theorem valid5892 : node5892.valid ![0,1,9,0,0,0,0,0] ![5,1,9,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5872,valid5891⟩
def node5893 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r834))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r628))) (.branch 6 1 (.branch 7 1 .skip (.bad r630)) (.bad r835))) (.bad r605)) (.bad r629))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r612))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r644)) (.bad r837)) (.bad r826))) (.bad r631)) (.bad r836)) (.bad r642)))
theorem valid5893 : node5893.valid ![0,1,10,0,0,0,0,0] ![0,1,10,0,3,2,2,2]=true := by decide +kernel
def node5894 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r831)) (.bad r647))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r834)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r841))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r649)) (.bad r645)) (.bad r842))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r652)) (.bad r647)) (.bad r637)) (.bad r839))) (.bad r636)) (.bad r840))) (.bad r838)) (.bad r634)) (.bad r830))
theorem valid5894 : node5894.valid ![0,1,10,1,0,0,0,0] ![0,1,10,4,3,2,2,2]=true := by decide +kernel
def node5895 : Tree := .branch 3 1 node5893 node5894
theorem valid5895 : node5895.valid ![0,1,10,0,0,0,0,0] ![0,1,10,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5893,valid5894⟩
def node5896 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r844)))) (.branch 5 1 (.branch 4 2 .skip (.bad r659)) (.bad r655))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r656)) (.bad r658))) (.bad r643)) (.bad r834))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r663)) (.bad r666)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r849))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r660)) (.bad r847)) (.bad r850))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r665)) (.bad r655)) (.bad r645)) (.bad r848))) (.bad r846)))
theorem valid5896 : node5896.valid ![0,1,11,0,0,0,0,0] ![0,1,11,3,2,2,1,1]=true := by decide +kernel
def node5897 : Tree := (.branch 5 2 (.branch 2 13 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r659))) (.branch 4 1 (.branch 7 1 .skip (.bad r668)) (.bad r855))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r669)) (.bad r655)) (.bad r852))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r676))) (.branch 3 2 (.branch 6 1 .skip (.bad r645)) (.bad r677))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r672)) (.bad r673)) (.bad r857))) (.bad r674)) (.bad r856))) (.branch 4 2 (.branch 3 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 2 14 .skip (.bad r863))) (.branch 2 14 (.branch 3 1 .skip (.bad r684)) (.bad r688))) (.branch 2 14 (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r685)) (.bad r861))) (.branch 2 14 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r679)) (.bad r859)) (.bad r862))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r681)) (.bad r682)) (.bad r683)) (.bad r860))) (.bad r687)) (.bad r858))) (.bad r853))
theorem valid5897 : node5897.valid ![0,1,12,0,0,0,0,0] ![0,1,15,3,2,2,1,1]=true := by decide +kernel
def node5898 : Tree := .branch 2 12 node5896 node5897
theorem valid5898 : node5898.valid ![0,1,11,0,0,0,0,0] ![0,1,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5896,valid5897⟩
def node5899 : Tree := (.bad r851)
theorem valid5899 : node5899.valid ![0,1,11,4,0,0,0,0] ![0,1,15,4,2,2,1,1]=true := by decide +kernel
def node5900 : Tree := .branch 3 4 node5898 node5899
theorem valid5900 : node5900.valid ![0,1,11,0,0,0,0,0] ![0,1,15,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5898,valid5899⟩
def node5901 : Tree := (.bad r845)
theorem valid5901 : node5901.valid ![0,1,11,0,3,0,0,0] ![0,1,15,4,3,2,1,1]=true := by decide +kernel
def node5902 : Tree := .branch 4 3 node5900 node5901
theorem valid5902 : node5902.valid ![0,1,11,0,0,0,0,0] ![0,1,15,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5900,valid5901⟩
def node5903 : Tree := (.bad r843)
theorem valid5903 : node5903.valid ![0,1,11,0,0,0,0,2] ![0,1,15,4,3,2,1,2]=true := by decide +kernel
def node5904 : Tree := .branch 7 2 node5902 node5903
theorem valid5904 : node5904.valid ![0,1,11,0,0,0,0,0] ![0,1,15,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5902,valid5903⟩
def node5905 : Tree := (.bad r654)
theorem valid5905 : node5905.valid ![0,1,11,0,0,0,2,0] ![0,1,15,4,3,2,2,2]=true := by decide +kernel
def node5906 : Tree := .branch 6 2 node5904 node5905
theorem valid5906 : node5906.valid ![0,1,11,0,0,0,0,0] ![0,1,15,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5904,valid5905⟩
def node5907 : Tree := .branch 2 11 node5895 node5906
theorem valid5907 : node5907.valid ![0,1,10,0,0,0,0,0] ![0,1,15,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5895,valid5906⟩
def node5908 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r835)))) (.branch 6 1 (.branch 5 2 .skip (.bad r630)) (.bad r834))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r644)) (.bad r837)) (.bad r826))) (.bad r836)) (.bad r642))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r831)) (.bad r647))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r834)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r841))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r649)) (.bad r645)) (.bad r842))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r637)) (.bad r839)) (.bad r2693))) (.bad r636)) (.bad r840))) (.bad r838)) (.bad r830)))
theorem valid5908 : node5908.valid ![1,1,10,0,0,0,0,0] ![1,1,10,4,3,2,2,1]=true := by decide +kernel
def node5909 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r835)))) (.branch 6 1 (.branch 5 2 .skip (.bad r630)) (.bad r834))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r837)) (.bad r826)) (.bad r3680))) (.bad r836)) (.bad r642))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r840)) (.bad r2693)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r3683))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r841)) (.bad r834)) (.bad r3682))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r635)) (.bad r839))) (.bad r842)) (.bad r831)) (.bad r645))) (.bad r838)) (.bad r830)) (.bad r3681)))
theorem valid5909 : node5909.valid ![2,1,10,0,0,0,0,0] ![2,1,10,3,3,2,2,1]=true := by decide +kernel
def node5910 : Tree := (.branch 4 3 (.branch 3 1 (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r835)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r826))) (.branch 5 1 (.branch 6 1 .skip (.bad r643)) (.bad r3680))) (.bad r836)) (.bad r642))) (.branch 5 2 (.branch 6 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r3680))) (.bad r5257))) (.bad r5162)) (.bad r5256))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r630)) (.bad r837)) (.bad r5163))) (.bad r827)) (.bad r834))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r840)) (.bad r5167))) (.bad r2693))) (.branch 0 4 (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r3683)) (.bad r5258))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r3682)) (.bad r4501))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r842)) (.bad r5169))) (.bad r831)) (.bad r645)) (.bad r4500))) (.bad r830)) (.bad r3681))) (.bad r4499))
theorem valid5910 : node5910.valid ![3,1,10,0,0,0,0,0] ![5,1,10,3,3,2,2,1]=true := by decide +kernel
def node5911 : Tree := .branch 0 3 node5909 node5910
theorem valid5911 : node5911.valid ![2,1,10,0,0,0,0,0] ![5,1,10,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5909,valid5910⟩
def node5912 : Tree := (.bad r3684)
theorem valid5912 : node5912.valid ![2,1,10,4,0,0,0,0] ![5,1,10,4,3,2,2,1]=true := by decide +kernel
def node5913 : Tree := .branch 3 4 node5911 node5912
theorem valid5913 : node5913.valid ![2,1,10,0,0,0,0,0] ![5,1,10,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5911,valid5912⟩
def node5914 : Tree := .branch 0 2 node5908 node5913
theorem valid5914 : node5914.valid ![1,1,10,0,0,0,0,0] ![5,1,10,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5908,valid5913⟩
def node5915 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r844)))) (.branch 5 1 (.branch 4 2 .skip (.bad r659)) (.bad r655))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r656)) (.bad r658))) (.bad r643)) (.bad r834))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r849))) (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r850))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r2695))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r666)) (.bad r647)) (.bad r847)) (.bad r848))) (.bad r846)) (.bad r2694)))
theorem valid5915 : node5915.valid ![1,1,11,0,0,0,0,0] ![1,1,11,3,2,2,1,1]=true := by decide +kernel
def node5916 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r674)) (.bad r857)))) (.branch 3 1 (.branch 4 1 .skip (.bad r854)) (.bad r856))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r668)) (.bad r855)) (.bad r2697))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r677)) (.bad r655)) (.bad r852)) (.bad r2696))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 15 .skip (.branch 6 1 .skip (.bad r692))) (.branch 2 14 (.branch 6 1 .skip (.bad r679)) (.bad r862))) (.branch 2 14 (.branch 5 1 (.branch 6 1 .skip (.bad r682)) (.bad r683)) (.bad r2701))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r685)) (.bad r859)) (.bad r860))) (.bad r858)) (.bad r2700)) (.bad r2699))) (.bad r2698)) (.bad r853))
theorem valid5916 : node5916.valid ![1,1,12,0,0,0,0,0] ![1,1,15,3,2,2,1,1]=true := by decide +kernel
def node5917 : Tree := .branch 2 12 node5915 node5916
theorem valid5917 : node5917.valid ![1,1,11,0,0,0,0,0] ![1,1,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5915,valid5916⟩
def node5918 : Tree := (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r844)))) (.branch 4 1 (.branch 5 1 .skip (.bad r655)) (.bad r3686))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r834)) (.bad r3685))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r849))) (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r850))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r2695))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r847)) (.bad r848)) (.bad r3687))) (.bad r846)) (.bad r2694))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r2694)) (.bad r3687)))) (.branch 3 1 (.branch 4 1 .skip (.bad r3686)) (.bad r4504))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r850)) (.bad r834)) (.bad r4503))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 0 4 (.branch 3 1 (.branch 4 2 .skip (.bad r844)) (.bad r848)) (.bad r5173))) (.bad r2695)) (.bad r655)) (.bad r3685))) (.bad r4505)) (.bad r4502)))
theorem valid5918 : node5918.valid ![2,1,11,0,0,0,0,0] ![5,1,11,3,2,2,1,1]=true := by decide +kernel
def node5919 : Tree := (.branch 5 2 (.branch 3 3 (.branch 0 3 (.branch 2 13 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r856))) (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r2697))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r852)) (.bad r3689))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r857)) (.bad r854)) (.bad r855)) (.bad r2696))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 2 15 .skip (.branch 5 1 .skip (.bad r693))) (.branch 2 14 (.branch 5 1 .skip (.bad r683)) (.bad r2701))) (.branch 2 14 (.branch 4 1 (.branch 5 1 .skip (.bad r859)) (.bad r860)) (.bad r3691))) (.bad r2700)) (.bad r2699)) (.bad r3690))) (.branch 2 15 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 13 .skip (.branch 3 1 .skip (.branch 2 14 (.branch 3 2 .skip (.bad r2700)) (.bad r3691)))) (.branch 0 4 (.branch 2 13 (.branch 3 1 .skip (.bad r856)) (.bad r2699)) (.bad r5176))) (.branch 2 13 (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r2697)) (.bad r3690))) (.branch 2 13 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r852)) (.bad r3689)) (.bad r4507))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 14 .skip (.bad r2701)) (.bad r854)) (.bad r855)) (.bad r2696)) (.bad r4506))) (.bad r4508))) (.bad r2698)) (.bad r853))
theorem valid5919 : node5919.valid ![2,1,12,0,0,0,0,0] ![5,1,15,3,1,2,1,1]=true := by decide +kernel
def node5920 : Tree := (.bad r3688)
theorem valid5920 : node5920.valid ![2,1,12,0,2,0,0,0] ![5,1,15,3,2,2,1,1]=true := by decide +kernel
def node5921 : Tree := .branch 4 2 node5919 node5920
theorem valid5921 : node5921.valid ![2,1,12,0,0,0,0,0] ![5,1,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5919,valid5920⟩
def node5922 : Tree := .branch 2 12 node5918 node5921
theorem valid5922 : node5922.valid ![2,1,11,0,0,0,0,0] ![5,1,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5918,valid5921⟩
def node5923 : Tree := .branch 0 2 node5917 node5922
theorem valid5923 : node5923.valid ![1,1,11,0,0,0,0,0] ![5,1,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5917,valid5922⟩
def node5924 : Tree := (.bad r851)
theorem valid5924 : node5924.valid ![1,1,11,4,0,0,0,0] ![5,1,15,4,2,2,1,1]=true := by decide +kernel
def node5925 : Tree := .branch 3 4 node5923 node5924
theorem valid5925 : node5925.valid ![1,1,11,0,0,0,0,0] ![5,1,15,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5923,valid5924⟩
def node5926 : Tree := (.bad r845)
theorem valid5926 : node5926.valid ![1,1,11,0,3,0,0,0] ![5,1,15,4,3,2,1,1]=true := by decide +kernel
def node5927 : Tree := .branch 4 3 node5925 node5926
theorem valid5927 : node5927.valid ![1,1,11,0,0,0,0,0] ![5,1,15,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5925,valid5926⟩
def node5928 : Tree := (.bad r654)
theorem valid5928 : node5928.valid ![1,1,11,0,0,0,2,0] ![5,1,15,4,3,2,2,1]=true := by decide +kernel
def node5929 : Tree := .branch 6 2 node5927 node5928
theorem valid5929 : node5929.valid ![1,1,11,0,0,0,0,0] ![5,1,15,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5927,valid5928⟩
def node5930 : Tree := .branch 2 11 node5914 node5929
theorem valid5930 : node5930.valid ![1,1,10,0,0,0,0,0] ![5,1,15,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5914,valid5929⟩
def node5931 : Tree := (.bad r2635)
theorem valid5931 : node5931.valid ![1,1,10,0,0,0,0,2] ![5,1,15,4,3,2,2,2]=true := by decide +kernel
def node5932 : Tree := .branch 7 2 node5930 node5931
theorem valid5932 : node5932.valid ![1,1,10,0,0,0,0,0] ![5,1,15,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5930,valid5931⟩
def node5933 : Tree := .branch 0 1 node5907 node5932
theorem valid5933 : node5933.valid ![0,1,10,0,0,0,0,0] ![5,1,15,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5907,valid5932⟩
def node5934 : Tree := (.bad r653)
theorem valid5934 : node5934.valid ![0,1,10,5,0,0,0,0] ![5,1,15,5,3,2,2,2]=true := by decide +kernel
def node5935 : Tree := .branch 3 5 node5933 node5934
theorem valid5935 : node5935.valid ![0,1,10,0,0,0,0,0] ![5,1,15,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5933,valid5934⟩
def node5936 : Tree := .branch 2 10 node5892 node5935
theorem valid5936 : node5936.valid ![0,1,9,0,0,0,0,0] ![5,1,15,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5892,valid5935⟩
def node5937 : Tree := (.bad r641)
theorem valid5937 : node5937.valid ![0,1,9,6,0,0,0,0] ![5,1,15,6,3,2,2,2]=true := by decide +kernel
def node5938 : Tree := .branch 3 6 node5936 node5937
theorem valid5938 : node5938.valid ![0,1,9,0,0,0,0,0] ![5,1,15,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5936,valid5937⟩
def node5939 : Tree := (.bad r633)
theorem valid5939 : node5939.valid ![0,1,9,0,4,0,0,0] ![5,1,15,6,4,2,2,2]=true := by decide +kernel

end
end Profile61

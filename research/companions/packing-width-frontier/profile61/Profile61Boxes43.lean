import Profile61Boxes42
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows25
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows38
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3870 : Tree := (.bad r289)
theorem valid3870 : node3870.valid ![0,3,3,0,1,0,4,0] ![5,3,3,0,6,5,4,3]=true := by decide +kernel
def node3871 : Tree := .branch 6 4 node3869 node3870
theorem valid3871 : node3871.valid ![0,3,3,0,1,0,0,0] ![5,3,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3869,valid3870⟩
def node3872 : Tree := .branch 4 1 node3852 node3871
theorem valid3872 : node3872.valid ![0,3,3,0,0,0,0,0] ![5,3,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3852,valid3871⟩
def node3873 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3873 : node3873.valid ![0,4,3,0,0,0,0,0] ![0,4,3,0,0,4,4,3]=true := by decide +kernel
def node3874 : Tree := (.branch 7 3 (.branch 6 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1126)) (.bad r1348))) (.bad r291)) (.bad r1125))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r1350))) (.bad r360)) (.bad r1349))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r363)) (.bad r918)) (.bad r1131))) (.bad r1130))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r296)) (.bad r364))) (.bad r919)) (.bad r1351))) (.bad r917)) (.bad r1129))) (.bad r361)) (.bad r1127))) (.bad r289)) (.bad r1347))
theorem valid3874 : node3874.valid ![0,4,3,0,1,0,0,0] ![0,4,3,0,5,4,4,3]=true := by decide +kernel
def node3875 : Tree := .branch 4 1 node3873 node3874
theorem valid3875 : node3875.valid ![0,4,3,0,0,0,0,0] ![0,4,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3873,valid3874⟩
def node3876 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3876 : node3876.valid ![1,4,3,0,0,0,0,0] ![1,4,3,0,0,4,4,3]=true := by decide +kernel
def node3877 : Tree := (.branch 6 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r1344)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3937))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r3938))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1345))) (.bad r3937))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 5 4 (.branch 6 1 .skip (.branch 0 4 (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288)) (.bad r5667))) (.bad r356))) (.bad r287)) (.bad r3938)))) (.bad r354))) (.bad r3936))
theorem valid3877 : node3877.valid ![2,4,3,0,0,0,0,0] ![5,4,3,0,0,4,4,3]=true := by decide +kernel
def node3878 : Tree := .branch 0 2 node3876 node3877
theorem valid3878 : node3878.valid ![1,4,3,0,0,0,0,0] ![5,4,3,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3876,valid3877⟩
def node3879 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r1126))) (.bad r1125))) (.bad r357))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1350)) (.bad r2866))) (.bad r360)) (.bad r1349))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r1130))) (.branch 5 1 (.branch 4 5 .skip (.bad r919)) (.bad r2868))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r918))) (.bad r1131)) (.bad r1351))) (.bad r917)) (.bad r1129)) (.bad r2867))) (.bad r1127)))
theorem valid3879 : node3879.valid ![1,4,3,0,1,0,0,0] ![1,4,3,0,5,3,3,2]=true := by decide +kernel
def node3880 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r1126))) (.bad r1125))) (.bad r357))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r211)) (.bad r3939)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r358))) (.branch 6 1 (.branch 7 1 .skip (.bad r1126)) (.bad r1348))) (.bad r291)) (.bad r1125))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r1126))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1126)) (.bad r6900)))) (.bad r5669))) (.bad r357))))
theorem valid3880 : node3880.valid ![2,4,3,0,1,0,0,0] ![5,4,3,0,1,3,3,2]=true := by decide +kernel
def node3881 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r216))) (.branch 5 2 (.branch 7 1 .skip (.bad r1128)) (.bad r2866))) (.bad r360)) (.bad r1349))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1130)) (.bad r2783)))) (.branch 5 1 (.branch 4 5 .skip (.bad r919)) (.bad r2868))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r918))) (.bad r1131)) (.bad r1351))) (.bad r917)) (.bad r1129)) (.bad r2867)))
theorem valid3881 : node3881.valid ![2,4,3,0,2,0,0,0] ![2,4,3,0,5,3,2,2]=true := by decide +kernel
def node3882 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5670))) (.bad r1350))) (.branch 5 2 (.branch 7 1 .skip (.bad r1128)) (.bad r2866))) (.bad r360)) (.bad r1349))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1130)) (.bad r2783)))) (.branch 5 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r919)) (.bad r5673))) (.bad r2868))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r918)) (.bad r5671))) (.bad r1131)) (.bad r1351))) (.bad r917)) (.bad r1129)) (.bad r2867)))
theorem valid3882 : node3882.valid ![3,4,3,0,2,0,0,0] ![5,4,3,0,5,3,2,2]=true := by decide +kernel
def node3883 : Tree := .branch 0 3 node3881 node3882
theorem valid3883 : node3883.valid ![2,4,3,0,2,0,0,0] ![5,4,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3881,valid3882⟩
def node3884 : Tree := (.bad r1127)
theorem valid3884 : node3884.valid ![2,4,3,0,2,0,3,0] ![5,4,3,0,5,3,3,2]=true := by decide +kernel
def node3885 : Tree := .branch 6 3 node3883 node3884
theorem valid3885 : node3885.valid ![2,4,3,0,2,0,0,0] ![5,4,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3883,valid3884⟩
def node3886 : Tree := .branch 4 2 node3880 node3885
theorem valid3886 : node3886.valid ![2,4,3,0,1,0,0,0] ![5,4,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3880,valid3885⟩
def node3887 : Tree := .branch 0 2 node3879 node3886
theorem valid3887 : node3887.valid ![1,4,3,0,1,0,0,0] ![5,4,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3879,valid3886⟩
def node3888 : Tree := (.bad r289)
theorem valid3888 : node3888.valid ![1,4,3,0,1,0,4,0] ![5,4,3,0,5,3,4,2]=true := by decide +kernel
def node3889 : Tree := .branch 6 4 node3887 node3888
theorem valid3889 : node3889.valid ![1,4,3,0,1,0,0,0] ![5,4,3,0,5,3,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3887,valid3888⟩
def node3890 : Tree := (.bad r2865)
theorem valid3890 : node3890.valid ![1,4,3,0,1,4,0,0] ![5,4,3,0,5,4,4,2]=true := by decide +kernel
def node3891 : Tree := .branch 5 4 node3889 node3890
theorem valid3891 : node3891.valid ![1,4,3,0,1,0,0,0] ![5,4,3,0,5,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3889,valid3890⟩
def node3892 : Tree := (.bad r1347)
theorem valid3892 : node3892.valid ![1,4,3,0,1,0,0,3] ![5,4,3,0,5,4,4,3]=true := by decide +kernel
def node3893 : Tree := .branch 7 3 node3891 node3892
theorem valid3893 : node3893.valid ![1,4,3,0,1,0,0,0] ![5,4,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3891,valid3892⟩
def node3894 : Tree := .branch 4 1 node3878 node3893
theorem valid3894 : node3894.valid ![1,4,3,0,0,0,0,0] ![5,4,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3878,valid3893⟩
def node3895 : Tree := .branch 0 1 node3875 node3894
theorem valid3895 : node3895.valid ![0,4,3,0,0,0,0,0] ![5,4,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3875,valid3894⟩
def node3896 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1554))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r1555))) (.bad r354)))
theorem valid3896 : node3896.valid ![0,5,3,0,0,0,0,0] ![0,5,3,0,0,4,3,3]=true := by decide +kernel
def node3897 : Tree := (.branch 7 3 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1126))) (.branch 5 3 (.branch 7 1 .skip (.bad r358)) (.bad r1348))) (.bad r291)) (.bad r1125))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r1128)) (.bad r1350))) (.bad r1349))) (.branch 7 2 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1558))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r918))) (.branch 5 1 (.branch 6 1 .skip (.bad r1131)) (.bad r1536))) (.bad r363)) (.bad r1130))) (.branch 4 4 (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r1351)) (.bad r1559))) (.bad r1129))) (.bad r1557)) (.bad r361)) (.bad r1127))) (.bad r1347))
theorem valid3897 : node3897.valid ![0,5,3,0,1,0,0,0] ![0,5,3,0,5,4,3,3]=true := by decide +kernel
def node3898 : Tree := .branch 4 1 node3896 node3897
theorem valid3898 : node3898.valid ![0,5,3,0,0,0,0,0] ![0,5,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3896,valid3897⟩
def node3899 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r1344)))) (.branch 7 3 (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1345))) (.bad r1554))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r1124))) (.bad r1752))) (.bad r1555)) (.bad r1751))) (.bad r354)))
theorem valid3899 : node3899.valid ![0,6,3,0,0,0,0,0] ![0,6,3,0,0,4,3,3]=true := by decide +kernel
def node3900 : Tree := (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r1344)))) (.branch 1 9 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r1344)))) (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2553))) (.bad r2385))) (.bad r2384)))))
theorem valid3900 : node3900.valid ![0,7,3,0,0,0,0,0] ![0,10,3,0,0,0,3,2]=true := by decide +kernel
def node3901 : Tree := (.branch 6 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r356))) (.branch 7 1 (.branch 5 4 .skip (.bad r1124)) (.bad r1942))) (.bad r1555)) (.bad r1751))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1942))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r2161))) (.bad r1555)) (.bad r1751))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r2161)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1554)) (.bad r1942))) (.bad r1752))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1752))) (.branch 7 1 (.branch 5 3 .skip (.bad r2161)) (.bad r2554))) (.bad r2555))) (.bad r2386))) (.bad r2162))) (.bad r1941))
theorem valid3901 : node3901.valid ![0,7,3,0,0,1,0,0] ![0,10,3,0,0,4,3,2]=true := by decide +kernel
def node3902 : Tree := .branch 5 1 node3900 node3901
theorem valid3902 : node3902.valid ![0,7,3,0,0,0,0,0] ![0,10,3,0,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3900,valid3901⟩
def node3903 : Tree := (.bad r1963)
theorem valid3903 : node3903.valid ![0,7,3,0,0,0,0,3] ![0,10,3,0,0,4,3,3]=true := by decide +kernel
def node3904 : Tree := .branch 7 3 node3902 node3903
theorem valid3904 : node3904.valid ![0,7,3,0,0,0,0,0] ![0,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3902,valid3903⟩
def node3905 : Tree := .branch 1 7 node3899 node3904
theorem valid3905 : node3905.valid ![0,6,3,0,0,0,0,0] ![0,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3899,valid3904⟩
def node3906 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r358))) (.branch 6 1 (.branch 7 1 .skip (.bad r1126)) (.bad r1348))) (.bad r291)) (.bad r1125)))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r1128))) (.bad r1350))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1130)) (.bad r1536)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1733)) (.bad r1559))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1131)) (.bad r1351)) (.bad r1558))) (.bad r1732))) (.bad r1557)) (.bad r1755)))
theorem valid3906 : node3906.valid ![0,6,3,0,1,0,0,0] ![0,6,3,0,5,3,2,2]=true := by decide +kernel
def node3907 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1556)) (.bad r1943)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1126)) (.bad r1754))) (.bad r1944))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2557)) (.bad r1556))) (.bad r1943))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2387))) (.bad r2164))) (.branch 5 2 (.branch 7 1 .skip (.bad r1754)) (.bad r2165))) (.bad r1944)) (.bad r2163))))
theorem valid3907 : node3907.valid ![0,7,3,0,1,0,0,0] ![0,10,3,0,1,3,2,2]=true := by decide +kernel
def node3908 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r1128))) (.bad r1350))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r1351)) (.bad r1965))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1733)) (.bad r1558)) (.bad r1966))) (.bad r1732)) (.bad r1964))) (.branch 6 2 (.branch 4 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2389))) (.branch 5 2 (.branch 1 10 .skip (.bad r2559)) (.bad r1964))) (.bad r1966))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1559)) (.bad r2390))) (.bad r2168))) (.branch 7 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2388))) (.branch 1 9 (.branch 5 1 .skip (.bad r1558)) (.bad r2391))) (.bad r1731)) (.bad r1965)) (.bad r2166))) (.bad r2169)) (.bad r2167))) (.bad r1557)) (.bad r1755))
theorem valid3908 : node3908.valid ![0,7,3,0,2,0,0,0] ![0,10,3,0,5,3,2,2]=true := by decide +kernel
def node3909 : Tree := .branch 4 2 node3907 node3908
theorem valid3909 : node3909.valid ![0,7,3,0,1,0,0,0] ![0,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3907,valid3908⟩
def node3910 : Tree := .branch 1 7 node3906 node3909
theorem valid3910 : node3910.valid ![0,6,3,0,1,0,0,0] ![0,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3906,valid3909⟩
def node3911 : Tree := (.bad r1730)
theorem valid3911 : node3911.valid ![0,6,3,0,1,4,0,0] ![0,10,3,0,5,4,2,2]=true := by decide +kernel
def node3912 : Tree := .branch 5 4 node3910 node3911
theorem valid3912 : node3912.valid ![0,6,3,0,1,0,0,0] ![0,10,3,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3910,valid3911⟩
def node3913 : Tree := (.bad r1347)
theorem valid3913 : node3913.valid ![0,6,3,0,1,0,0,3] ![0,10,3,0,5,4,2,3]=true := by decide +kernel
def node3914 : Tree := .branch 7 3 node3912 node3913
theorem valid3914 : node3914.valid ![0,6,3,0,1,0,0,0] ![0,10,3,0,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3912,valid3913⟩
def node3915 : Tree := (.bad r1753)
theorem valid3915 : node3915.valid ![0,6,3,0,1,0,3,0] ![0,10,3,0,5,4,3,3]=true := by decide +kernel
def node3916 : Tree := .branch 6 3 node3914 node3915
theorem valid3916 : node3916.valid ![0,6,3,0,1,0,0,0] ![0,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3914,valid3915⟩
def node3917 : Tree := .branch 4 1 node3905 node3916
theorem valid3917 : node3917.valid ![0,6,3,0,0,0,0,0] ![0,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3905,valid3916⟩
def node3918 : Tree := .branch 1 6 node3898 node3917
theorem valid3918 : node3918.valid ![0,5,3,0,0,0,0,0] ![0,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3898,valid3917⟩
def node3919 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1554))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r2966))) (.bad r1555))) (.bad r354)) (.bad r2965)))
theorem valid3919 : node3919.valid ![1,5,3,0,0,0,0,0] ![1,5,3,0,0,4,3,3]=true := by decide +kernel
def node3920 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r1344)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1345))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r2966))) (.bad r1555))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r355)) (.bad r5886))) (.bad r1124))) (.branch 6 1 (.branch 5 3 .skip (.branch 0 4 (.branch 5 4 .skip (.bad r356)) (.bad r5887))) (.bad r2966))) (.bad r1555)))) (.bad r354)) (.bad r2965)))
theorem valid3920 : node3920.valid ![2,5,3,0,0,0,0,0] ![5,5,3,0,0,4,3,3]=true := by decide +kernel
def node3921 : Tree := .branch 0 2 node3919 node3920
theorem valid3921 : node3921.valid ![1,5,3,0,0,0,0,0] ![5,5,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3919,valid3920⟩
def node3922 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2967))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r1126))) (.bad r357)) (.bad r2968))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r1128)) (.bad r1350))) (.bad r1349))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1130)) (.bad r1536)))) (.branch 4 4 (.branch 5 1 .skip (.bad r2868)) (.bad r1559))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1131)) (.bad r1351)) (.bad r1558))) (.bad r1129)) (.bad r2867))) (.bad r1127)) (.bad r1557)))
theorem valid3922 : node3922.valid ![1,5,3,0,1,0,0,0] ![1,5,3,0,5,3,3,2]=true := by decide +kernel
def node3923 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2967))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r1126))) (.bad r357)) (.bad r2968))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 6 3 .skip (.bad r5889))) (.bad r2967))) (.bad r1556))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358)) (.bad r5890))) (.bad r1126))) (.bad r357)) (.bad r2968))))
theorem valid3923 : node3923.valid ![2,5,3,0,1,0,0,0] ![5,5,3,0,1,3,3,2]=true := by decide +kernel
def node3924 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1128))) (.branch 6 1 (.branch 7 1 .skip (.bad r1350)) (.bad r2866))) (.bad r360)) (.bad r1349))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1130)) (.bad r1536)))) (.branch 4 4 (.branch 5 1 .skip (.bad r2868)) (.bad r1559))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1131)) (.bad r1351)) (.bad r1558))) (.bad r1129)) (.bad r2867)))
theorem valid3924 : node3924.valid ![2,5,3,0,2,0,0,0] ![2,5,3,0,5,2,2,2]=true := by decide +kernel
def node3925 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1128))) (.branch 6 1 (.branch 7 1 .skip (.bad r1350)) (.bad r2866))) (.bad r360)) (.bad r1349))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r2866)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1350)) (.bad r5894))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2866))) (.bad r7024))) (.bad r7023))) (.bad r5893))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r1351)) (.bad r4793))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r1536)) (.bad r5895))) (.bad r2868)) (.bad r1558))) (.bad r1129)) (.bad r2867)) (.bad r4792)))
theorem valid3925 : node3925.valid ![3,5,3,0,2,0,0,0] ![5,5,3,0,5,2,2,2]=true := by decide +kernel
def node3926 : Tree := .branch 0 3 node3924 node3925
theorem valid3926 : node3926.valid ![2,5,3,0,2,0,0,0] ![5,5,3,0,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3924,valid3925⟩
def node3927 : Tree := (.bad r1127)
theorem valid3927 : node3927.valid ![2,5,3,0,2,0,3,0] ![5,5,3,0,5,2,3,2]=true := by decide +kernel
def node3928 : Tree := .branch 6 3 node3926 node3927
theorem valid3928 : node3928.valid ![2,5,3,0,2,0,0,0] ![5,5,3,0,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3926,valid3927⟩
def node3929 : Tree := (.bad r1557)
theorem valid3929 : node3929.valid ![2,5,3,0,2,3,0,0] ![5,5,3,0,5,3,3,2]=true := by decide +kernel
def node3930 : Tree := .branch 5 3 node3928 node3929
theorem valid3930 : node3930.valid ![2,5,3,0,2,0,0,0] ![5,5,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3928,valid3929⟩
def node3931 : Tree := .branch 4 2 node3923 node3930
theorem valid3931 : node3931.valid ![2,5,3,0,1,0,0,0] ![5,5,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3923,valid3930⟩
def node3932 : Tree := .branch 0 2 node3922 node3931
theorem valid3932 : node3932.valid ![1,5,3,0,1,0,0,0] ![5,5,3,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3922,valid3931⟩
def node3933 : Tree := (.bad r2865)
theorem valid3933 : node3933.valid ![1,5,3,0,1,4,0,0] ![5,5,3,0,5,4,3,2]=true := by decide +kernel
def node3934 : Tree := .branch 5 4 node3932 node3933
theorem valid3934 : node3934.valid ![1,5,3,0,1,0,0,0] ![5,5,3,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3932,valid3933⟩
def node3935 : Tree := (.bad r1347)
theorem valid3935 : node3935.valid ![1,5,3,0,1,0,0,3] ![5,5,3,0,5,4,3,3]=true := by decide +kernel
def node3936 : Tree := .branch 7 3 node3934 node3935
theorem valid3936 : node3936.valid ![1,5,3,0,1,0,0,0] ![5,5,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3934,valid3935⟩
def node3937 : Tree := .branch 4 1 node3921 node3936
theorem valid3937 : node3937.valid ![1,5,3,0,0,0,0,0] ![5,5,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3921,valid3936⟩
def node3938 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r1344)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r1124))) (.bad r1752))) (.bad r1555)) (.bad r1751))) (.bad r354)) (.bad r2965)))
theorem valid3938 : node3938.valid ![1,6,3,0,0,0,0,0] ![1,6,3,0,0,4,3,3]=true := by decide +kernel
def node3939 : Tree := (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r1344)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2385))) (.branch 1 9 (.branch 7 1 .skip (.bad r1344)) (.bad r3446)))) (.bad r3356))))
theorem valid3939 : node3939.valid ![1,7,3,0,0,0,0,0] ![1,10,3,0,0,0,3,2]=true := by decide +kernel
def node3940 : Tree := (.branch 6 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1752))) (.branch 5 3 (.branch 7 1 .skip (.bad r1942)) (.bad r3236))) (.bad r1555)) (.bad r1751))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1942))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r2161))) (.bad r1555)) (.bad r1751))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r2161)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1752)) (.bad r3447))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2556))) (.branch 5 2 (.branch 7 1 .skip (.bad r2554)) (.bad r3519))) (.bad r2555))) (.bad r2386))) (.bad r2162))) (.bad r1941))
theorem valid3940 : node3940.valid ![1,7,3,0,0,1,0,0] ![1,10,3,0,0,4,3,2]=true := by decide +kernel
def node3941 : Tree := .branch 5 1 node3939 node3940
theorem valid3941 : node3941.valid ![1,7,3,0,0,0,0,0] ![1,10,3,0,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3939,valid3940⟩
def node3942 : Tree := (.bad r1963)
theorem valid3942 : node3942.valid ![1,7,3,0,0,0,0,3] ![1,10,3,0,0,4,3,3]=true := by decide +kernel
def node3943 : Tree := .branch 7 3 node3941 node3942
theorem valid3943 : node3943.valid ![1,7,3,0,0,0,0,0] ![1,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3941,valid3942⟩
def node3944 : Tree := .branch 1 7 node3938 node3943
theorem valid3944 : node3944.valid ![1,6,3,0,0,0,0,0] ![1,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3938,valid3943⟩
def node3945 : Tree := (.branch 0 3 (.branch 1 7 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r1344)))) (.branch 7 3 (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r1344)))) (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 6 3 .skip (.bad r3446))) (.bad r4255))) (.bad r3356)))) (.bad r1963))) (.branch 1 9 (.branch 6 1 (.branch 7 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1963)) (.bad r6095))) (.branch 7 3 (.branch 0 4 (.branch 7 1 .skip (.branch 6 3 (.branch 6 2 (.branch 1 8 .skip (.branch 7 2 .skip (.bad r3356))) (.branch 7 2 (.branch 1 8 .skip (.bad r4255)) (.bad r353))) (.bad r1344))) (.branch 1 8 (.branch 7 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 0 5 (.branch 6 3 .skip (.bad r1344)) (.bad r7102))) (.bad r6096))) .skip)) (.bad r286))) .skip))
theorem valid3945 : node3945.valid ![2,6,3,0,0,0,0,0] ![5,9,3,0,0,0,3,3]=true := by decide +kernel
def node3946 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r356))) (.branch 7 1 (.branch 5 4 .skip (.bad r1124)) (.bad r2966))) (.bad r1555)) (.bad r1751))) (.branch 5 4 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1345)) (.bad r1554)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1942))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r3236))) (.bad r1555)) (.bad r1751))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r2161)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1554)) (.bad r1942))) (.bad r1752))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1752))) (.branch 7 1 (.branch 5 3 .skip (.bad r2161)) (.bad r3447))) (.bad r4331))) (.bad r4256))) (.bad r4178)))
theorem valid3946 : node3946.valid ![2,6,3,0,0,1,0,0] ![2,9,3,0,0,4,2,2]=true := by decide +kernel
def node3947 : Tree := (.branch 1 9 (.branch 5 2 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r4256)) (.bad r1345))) (.bad r1554))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r1345)) (.bad r7103))) (.bad r1554))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4178)) (.bad r6097))) (.branch 5 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1752))) (.branch 5 3 (.branch 7 1 .skip (.bad r2966)) (.bad r4879))) (.bad r1555)) (.bad r1751))) .skip)
theorem valid3947 : node3947.valid ![3,6,3,0,0,1,0,0] ![5,9,3,0,0,4,2,2]=true := by decide +kernel
def node3948 : Tree := .branch 0 3 node3946 node3947
theorem valid3948 : node3948.valid ![2,6,3,0,0,1,0,0] ![5,9,3,0,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3946,valid3947⟩
def node3949 : Tree := (.bad r354)
theorem valid3949 : node3949.valid ![2,6,3,0,0,1,0,3] ![5,9,3,0,0,4,2,3]=true := by decide +kernel
def node3950 : Tree := .branch 7 3 node3948 node3949
theorem valid3950 : node3950.valid ![2,6,3,0,0,1,0,0] ![5,9,3,0,0,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3948,valid3949⟩
def node3951 : Tree := (.bad r2965)
theorem valid3951 : node3951.valid ![2,6,3,0,0,1,3,0] ![5,9,3,0,0,4,3,3]=true := by decide +kernel
def node3952 : Tree := .branch 6 3 node3950 node3951
theorem valid3952 : node3952.valid ![2,6,3,0,0,1,0,0] ![5,9,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3950,valid3951⟩
def node3953 : Tree := .branch 5 1 node3945 node3952
theorem valid3953 : node3953.valid ![2,6,3,0,0,0,0,0] ![5,9,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3945,valid3952⟩
def node3954 : Tree := .skip
theorem valid3954 : node3954.valid ![2,10,3,0,0,0,0,0] ![5,10,3,0,0,4,3,3]=true := by decide +kernel
def node3955 : Tree := .branch 1 10 node3953 node3954
theorem valid3955 : node3955.valid ![2,6,3,0,0,0,0,0] ![5,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3953,valid3954⟩
def node3956 : Tree := .branch 0 2 node3944 node3955
theorem valid3956 : node3956.valid ![1,6,3,0,0,0,0,0] ![5,10,3,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3944,valid3955⟩
def node3957 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1556))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1126)) (.bad r1754))) (.bad r2968))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r1128))) (.bad r1350))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r1351)) (.bad r3112))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1536)) (.bad r1733)) (.bad r1558))) (.bad r1732)) (.bad r3111))) (.bad r1557)) (.bad r1755)))
theorem valid3957 : node3957.valid ![1,6,3,0,1,0,0,0] ![1,6,3,0,5,3,2,2]=true := by decide +kernel
def node3958 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1556)) (.bad r1943)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1126))) (.branch 7 1 (.branch 5 3 .skip (.bad r1348)) (.bad r1754))) (.bad r1944)) (.bad r3237))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1558))) (.branch 5 1 (.branch 6 1 .skip (.bad r1965)) (.bad r1966))) (.bad r1732)) (.bad r1964))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1350)) (.bad r1733))) (.bad r1559)) (.bad r3239))) (.bad r1557)) (.bad r1755)))
theorem valid3958 : node3958.valid ![1,7,3,0,1,0,0,0] ![1,7,3,0,4,3,2,2]=true := by decide +kernel
def node3959 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1556)) (.bad r1943)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 1 (.branch 7 1 .skip (.bad r2164)) (.bad r2165))) (.bad r1944)) (.bad r2163))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2163)) (.bad r2165)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1943)) (.bad r1754))) (.bad r2164))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r2164))) (.branch 7 1 (.branch 5 2 .skip (.bad r2165)) (.bad r2558))) (.bad r3520))) (.bad r3448))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1964)) (.bad r1966)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r2560))) (.bad r3449))) (.bad r2389))) (.branch 4 3 (.branch 5 1 .skip (.bad r2168)) (.bad r3359))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1965)) (.bad r2391))) (.bad r2166)) (.bad r3358))) (.bad r1755)) (.bad r2167))) (.bad r3357))
theorem valid3959 : node3959.valid ![1,8,3,0,1,0,0,0] ![1,10,3,0,4,3,2,2]=true := by decide +kernel

end
end Profile61

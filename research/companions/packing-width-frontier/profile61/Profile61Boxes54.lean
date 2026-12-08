import Profile61Boxes53
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows3
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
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
def node4860 : Tree := .branch 5 4 node4858 node4859
theorem valid4860 : node4860.valid ![0,5,4,1,0,0,0,0] ![5,10,4,1,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4858,valid4859⟩
def node4861 : Tree := (.bad r1576)
theorem valid4861 : node4861.valid ![0,5,4,1,0,0,3,0] ![5,10,4,1,4,4,3,2]=true := by decide +kernel
def node4862 : Tree := .branch 6 3 node4860 node4861
theorem valid4862 : node4862.valid ![0,5,4,1,0,0,0,0] ![5,10,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4860,valid4861⟩
def node4863 : Tree := .branch 1 5 node4811 node4862
theorem valid4863 : node4863.valid ![0,4,4,1,0,0,0,0] ![5,10,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4811,valid4862⟩
def node4864 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1378))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r1168))) (.bad r956))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r745))) (.bad r1380))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r959))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r1362))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r747)) (.bad r958)) (.bad r1170))) (.bad r1361))) (.bad r957)) (.bad r1169)) (.bad r1379)))
theorem valid4864 : node4864.valid ![0,4,4,2,0,0,0,0] ![0,4,4,2,4,3,2,2]=true := by decide +kernel
def node4865 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r379))) (.branch 5 2 (.branch 7 1 .skip (.bad r1168)) (.bad r1378))) (.bad r956)) (.bad r2800))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r745))) (.bad r1380))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r959))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r1362))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r747)) (.bad r958)) (.bad r1170))) (.bad r1361))) (.bad r957)) (.bad r1169)) (.bad r1379)))
theorem valid4865 : node4865.valid ![1,4,4,2,0,0,0,0] ![1,4,4,2,4,3,2,2]=true := by decide +kernel
def node4866 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2801))) (.branch 5 2 (.branch 7 1 .skip (.bad r1168)) (.bad r1378))) (.bad r956)) (.bad r2800))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1170)))) (.branch 5 1 (.branch 4 3 .skip (.bad r959)) (.bad r1380))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r745)) (.bad r958))) (.bad r1362)) (.bad r2802))) (.bad r957)) (.bad r1169)) (.bad r1379)))
theorem valid4866 : node4866.valid ![2,4,4,2,0,0,0,0] ![2,4,4,2,3,3,2,2]=true := by decide +kernel
def node4867 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1168))) (.branch 6 1 (.branch 7 1 .skip (.bad r2801)) (.bad r1378))) (.bad r956)) (.bad r2800))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2800)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r955)) (.bad r1168))) (.bad r2801))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2800)) (.bad r1378)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2801)) (.bad r6920)))) (.bad r5717))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1361)) (.bad r5718))) (.bad r1170))) (.branch 4 2 (.branch 5 1 .skip (.bad r1380)) (.bad r4731))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1362)) (.bad r5719))) (.bad r2802)) (.bad r4730))) (.bad r1169)) (.bad r1379))) (.bad r4729))
theorem valid4867 : node4867.valid ![3,4,4,2,0,0,0,0] ![5,4,4,2,3,3,2,2]=true := by decide +kernel
def node4868 : Tree := .branch 0 3 node4866 node4867
theorem valid4868 : node4868.valid ![2,4,4,2,0,0,0,0] ![5,4,4,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4866,valid4867⟩
def node4869 : Tree := (.bad r3946)
theorem valid4869 : node4869.valid ![2,4,4,2,4,0,0,0] ![5,4,4,2,4,3,2,2]=true := by decide +kernel
def node4870 : Tree := .branch 4 4 node4868 node4869
theorem valid4870 : node4870.valid ![2,4,4,2,0,0,0,0] ![5,4,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4868,valid4869⟩
def node4871 : Tree := .branch 0 2 node4865 node4870
theorem valid4871 : node4871.valid ![1,4,4,2,0,0,0,0] ![5,4,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4865,valid4870⟩
def node4872 : Tree := .branch 0 1 node4864 node4871
theorem valid4872 : node4872.valid ![0,4,4,2,0,0,0,0] ![5,4,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4864,valid4871⟩
def node4873 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1381))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r448))) (.branch 6 1 (.branch 7 1 .skip (.bad r750)) (.bad r960))) (.bad r388)) (.bad r749))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r752)) (.bad r962)) (.bad r1364))) (.bad r449)) (.bad r961)) (.bad r1171)))
theorem valid4873 : node4873.valid ![0,4,4,3,0,0,0,0] ![0,4,4,3,3,2,2,2]=true := by decide +kernel
def node4874 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r1149)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1367)) (.bad r1174))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r755)) (.bad r963)) (.bad r1173))) (.branch 4 2 (.branch 5 2 (.branch 3 6 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r462))) (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r757)) (.bad r1151)) (.bad r965))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 (.branch 3 8 .skip (.row 11)) (.bad r758))) (.bad r1152)) (.bad r966)) (.bad r1383))) (.bad r1150)) (.bad r1382))) (.bad r964)) (.bad r753)) (.bad r1366))
theorem valid4874 : node4874.valid ![0,4,4,4,0,0,0,0] ![0,4,4,8,3,2,2,2]=true := by decide +kernel
def node4875 : Tree := .branch 3 4 node4873 node4874
theorem valid4875 : node4875.valid ![0,4,4,3,0,0,0,0] ![0,4,4,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4873,valid4874⟩
def node4876 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 6 1 (.branch 5 2 .skip (.bad r750)) (.bad r1381))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r752)) (.bad r962)) (.bad r1364))) (.bad r961)) (.bad r1171))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r1149)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1367)) (.bad r1174))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r755)) (.bad r963)) (.bad r1173))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1152))) (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r966))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756)) (.bad r1383))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r757)) (.bad r1151)) (.bad r965)) (.bad r2885))) (.bad r1150)) (.bad r1382))) (.bad r964)) (.bad r1366)))
theorem valid4876 : node4876.valid ![1,4,4,3,0,0,0,0] ![1,4,4,7,3,2,2,1]=true := by decide +kernel
def node4877 : Tree := (.branch 3 4 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1364))) (.branch 5 1 (.branch 6 1 .skip (.bad r1172)) (.bad r3947))) (.bad r961)) (.bad r1171))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r750)) (.bad r962))) (.bad r1365)) (.bad r1381))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1382)) (.bad r2885)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1174)) (.bad r3952))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r963)) (.bad r3950)) (.bad r3953))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1383)) (.bad r1367)) (.bad r1173)) (.bad r3951))) (.bad r1366)) (.bad r3949)))
theorem valid4877 : node4877.valid ![2,4,4,3,0,0,0,0] ![2,4,4,6,2,2,2,1]=true := by decide +kernel
def node4878 : Tree := (.branch 6 2 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r3947)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1365)) (.bad r5723))) (.bad r4733))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r960)) (.bad r1364)) (.bad r5721))) (.bad r1172)) (.bad r1381))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 6 (.branch 3 5 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5509))) (.branch 4 2 (.branch 0 5 .skip (.bad r6921)) (.bad r1382))) (.bad r2885))) (.branch 0 4 (.branch 3 5 (.branch 4 1 .skip (.bad r1174)) (.bad r3952)) (.bad r5725))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r963)) (.bad r3950)) (.bad r3953))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r1383)) (.bad r5511))) (.bad r1367)) (.bad r1173)) (.bad r3951))) (.bad r3949))) (.bad r4732))
theorem valid4878 : node4878.valid ![3,4,4,3,0,0,0,0] ![5,4,4,6,2,2,2,1]=true := by decide +kernel
def node4879 : Tree := .branch 0 3 node4877 node4878
theorem valid4879 : node4879.valid ![2,4,4,3,0,0,0,0] ![5,4,4,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4877,valid4878⟩
def node4880 : Tree := (.bad r3954)
theorem valid4880 : node4880.valid ![2,4,4,7,0,0,0,0] ![5,4,4,7,2,2,2,1]=true := by decide +kernel
def node4881 : Tree := .branch 3 7 node4879 node4880
theorem valid4881 : node4881.valid ![2,4,4,3,0,0,0,0] ![5,4,4,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4879,valid4880⟩
def node4882 : Tree := (.bad r3948)
theorem valid4882 : node4882.valid ![2,4,4,3,3,0,0,0] ![5,4,4,7,3,2,2,1]=true := by decide +kernel
def node4883 : Tree := .branch 4 3 node4881 node4882
theorem valid4883 : node4883.valid ![2,4,4,3,0,0,0,0] ![5,4,4,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4881,valid4882⟩
def node4884 : Tree := .branch 0 2 node4876 node4883
theorem valid4884 : node4884.valid ![1,4,4,3,0,0,0,0] ![5,4,4,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4876,valid4883⟩
def node4885 : Tree := (.bad r2877)
theorem valid4885 : node4885.valid ![1,4,4,8,0,0,0,0] ![5,4,4,8,3,2,2,1]=true := by decide +kernel
def node4886 : Tree := .branch 3 8 node4884 node4885
theorem valid4886 : node4886.valid ![1,4,4,3,0,0,0,0] ![5,4,4,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4884,valid4885⟩
def node4887 : Tree := (.bad r2803)
theorem valid4887 : node4887.valid ![1,4,4,3,0,0,0,2] ![5,4,4,8,3,2,2,2]=true := by decide +kernel
def node4888 : Tree := .branch 7 2 node4886 node4887
theorem valid4888 : node4888.valid ![1,4,4,3,0,0,0,0] ![5,4,4,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4886,valid4887⟩
def node4889 : Tree := .branch 0 1 node4875 node4888
theorem valid4889 : node4889.valid ![0,4,4,3,0,0,0,0] ![5,4,4,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4875,valid4888⟩
def node4890 : Tree := (.bad r1147)
theorem valid4890 : node4890.valid ![0,4,4,3,4,0,0,0] ![5,4,4,8,4,2,2,2]=true := by decide +kernel
def node4891 : Tree := .branch 4 4 node4889 node4890
theorem valid4891 : node4891.valid ![0,4,4,3,0,0,0,0] ![5,4,4,8,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4889,valid4890⟩
def node4892 : Tree := (.bad r1363)
theorem valid4892 : node4892.valid ![0,4,4,3,0,3,0,0] ![5,4,4,8,4,3,2,2]=true := by decide +kernel
def node4893 : Tree := .branch 5 3 node4891 node4892
theorem valid4893 : node4893.valid ![0,4,4,3,0,0,0,0] ![5,4,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4891,valid4892⟩
def node4894 : Tree := .branch 3 3 node4872 node4893
theorem valid4894 : node4894.valid ![0,4,4,2,0,0,0,0] ![5,4,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4872,valid4893⟩
def node4895 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1566))) (.branch 5 2 (.branch 7 1 .skip (.bad r1168)) (.bad r1378))) (.bad r956)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1170)))) (.branch 5 1 (.branch 4 3 .skip (.bad r959)) (.bad r1380))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r745)) (.bad r958))) (.bad r1362)) (.bad r1567))) (.bad r957)) (.bad r1169)) (.bad r1379)))
theorem valid4895 : node4895.valid ![0,5,4,2,0,0,0,0] ![0,5,4,2,3,3,2,2]=true := by decide +kernel
def node4896 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 6 1 (.branch 5 2 .skip (.bad r750)) (.bad r1381))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r962)) (.bad r1364)) (.bad r1580))) (.bad r961)) (.bad r1171))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1382)) (.bad r1584)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1174)) (.bad r1583))) (.branch 4 1 (.branch 7 1 (.branch 3 6 .skip (.bad r966)) (.bad r963)) (.bad r1582))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1149)) (.bad r965))) (.bad r1383)) (.bad r1367)) (.bad r1173))) (.bad r964)) (.bad r1366)) (.bad r1581))) (.bad r1363)) (.bad r1568))
theorem valid4896 : node4896.valid ![0,5,4,3,0,0,0,0] ![0,5,4,6,3,3,2,2]=true := by decide +kernel
def node4897 : Tree := .branch 3 3 node4895 node4896
theorem valid4897 : node4897.valid ![0,5,4,2,0,0,0,0] ![0,5,4,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4895,valid4896⟩
def node4898 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1168))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r1378))) (.bad r956)) (.bad r1565))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1781))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r1782))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1170)) (.bad r1380)) (.bad r1779))) (.bad r1169)) (.bad r1379)) (.bad r1780)))
theorem valid4898 : node4898.valid ![0,6,4,2,0,0,0,0] ![0,6,4,2,3,2,2,2]=true := by decide +kernel
def node4899 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r1580)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1784)) (.bad r1786))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1172)) (.bad r1381)) (.bad r1785))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r1583))) (.branch 3 5 (.branch 7 1 .skip (.bad r963)) (.bad r1790))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1367)) (.bad r1173)) (.bad r1791))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1584)) (.bad r1174)) (.bad r1582)) (.bad r1788))) (.bad r1581)) (.bad r1789))) (.bad r1787)) (.bad r1568)) (.bad r1783))
theorem valid4899 : node4899.valid ![0,6,4,3,0,0,0,0] ![0,6,4,6,3,2,2,2]=true := by decide +kernel
def node4900 : Tree := .branch 3 3 node4898 node4899
theorem valid4900 : node4900.valid ![0,6,4,2,0,0,0,0] ![0,6,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4898,valid4899⟩
def node4901 : Tree := (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1378)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1566)) (.bad r2000))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1781))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r1782))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1380)) (.bad r1779)) (.bad r2001))) (.bad r1379)) (.bad r1780))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1789)) (.bad r2005)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1786)) (.bad r2004))) (.branch 4 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1790)) (.bad r1381)) (.bad r2003))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1580)) (.bad r1788))) (.bad r1791)) (.bad r1784)) (.bad r1785))) (.bad r1787)) (.bad r1783)) (.bad r2002)))
theorem valid4901 : node4901.valid ![0,7,4,2,0,0,0,0] ![0,7,4,5,3,2,2,1]=true := by decide +kernel
def node4902 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1780)) (.bad r2001)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2581))) (.bad r2419))) (.bad r2417))) (.branch 4 1 (.branch 5 1 .skip (.bad r2205)) (.bad r2207))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1782)) (.bad r2418))) (.bad r2000)) (.bad r2206))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 1 9 .skip (.bad r2422))) (.branch 1 9 (.branch 3 4 .skip (.bad r2004)) (.bad r2420))) (.branch 1 9 (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r2211)) (.bad r2421))) (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.bad r2582)) (.bad r1784)) (.bad r1785)) (.bad r2212))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1786)) (.bad r2003)) (.bad r2209)) (.bad r2213))) (.bad r2002)) (.bad r2210))) (.bad r2208)) (.bad r2204))
theorem valid4902 : node4902.valid ![0,8,4,2,0,0,0,0] ![0,10,4,5,3,2,2,1]=true := by decide +kernel
def node4903 : Tree := .branch 1 8 node4901 node4902
theorem valid4903 : node4903.valid ![0,7,4,2,0,0,0,0] ![0,10,4,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4901,valid4902⟩
def node4904 : Tree := (.bad r2006)
theorem valid4904 : node4904.valid ![0,7,4,6,0,0,0,0] ![0,10,4,6,3,2,2,1]=true := by decide +kernel
def node4905 : Tree := .branch 3 6 node4903 node4904
theorem valid4905 : node4905.valid ![0,7,4,2,0,0,0,0] ![0,10,4,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4903,valid4904⟩
def node4906 : Tree := (.bad r1999)
theorem valid4906 : node4906.valid ![0,7,4,2,0,0,0,2] ![0,10,4,6,3,2,2,2]=true := by decide +kernel
def node4907 : Tree := .branch 7 2 node4905 node4906
theorem valid4907 : node4907.valid ![0,7,4,2,0,0,0,0] ![0,10,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4905,valid4906⟩
def node4908 : Tree := .branch 1 7 node4900 node4907
theorem valid4908 : node4908.valid ![0,6,4,2,0,0,0,0] ![0,10,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4900,valid4907⟩
def node4909 : Tree := (.bad r1778)
theorem valid4909 : node4909.valid ![0,6,4,2,0,3,0,0] ![0,10,4,6,3,3,2,2]=true := by decide +kernel
def node4910 : Tree := .branch 5 3 node4908 node4909
theorem valid4910 : node4910.valid ![0,6,4,2,0,0,0,0] ![0,10,4,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4908,valid4909⟩
def node4911 : Tree := .branch 1 6 node4897 node4910
theorem valid4911 : node4911.valid ![0,5,4,2,0,0,0,0] ![0,10,4,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4897,valid4910⟩
def node4912 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1168))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r1378))) (.bad r956)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1170)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1380)) (.bad r2985))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1362)) (.bad r1567)) (.bad r2984))) (.bad r1169)) (.bad r1379)))
theorem valid4912 : node4912.valid ![1,5,4,2,0,0,0,0] ![1,5,4,2,3,2,2,2]=true := by decide +kernel
def node4913 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r1580)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1365)) (.bad r2987))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r960)) (.bad r1364))) (.bad r1172)) (.bad r1381))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r1583))) (.branch 3 5 (.branch 7 1 .skip (.bad r963)) (.bad r2991))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1367)) (.bad r1173)) (.bad r2992))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1584)) (.bad r1174)) (.bad r1582)) (.bad r2989))) (.bad r1581)) (.bad r2990))) (.bad r2988)) (.bad r1568)) (.bad r2986))
theorem valid4913 : node4913.valid ![1,5,4,3,0,0,0,0] ![1,5,4,6,3,2,2,2]=true := by decide +kernel
def node4914 : Tree := .branch 3 3 node4912 node4913
theorem valid4914 : node4914.valid ![1,5,4,2,0,0,0,0] ![1,5,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4912,valid4913⟩
def node4915 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1168))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r1378))) (.bad r956)) (.bad r1565))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2985))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r4052))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1170)) (.bad r1380)) (.bad r2984))) (.bad r1169)) (.bad r1379)) (.bad r4051))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r955)) (.bad r1168)) (.bad r5930))) (.bad r1566))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5933))) (.bad r2985))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r4052))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1380)) (.bad r2984)) (.bad r4813))) (.bad r1379)) (.bad r4051))) (.bad r4812)))
theorem valid4915 : node4915.valid ![2,5,4,2,0,0,0,0] ![5,5,4,2,3,2,2,2]=true := by decide +kernel
def node4916 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r1580)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2987)) (.bad r4054))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1172)) (.bad r1381)) (.bad r4053))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r1583))) (.branch 3 5 (.branch 7 1 .skip (.bad r963)) (.bad r2991))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1367)) (.bad r1173)) (.bad r2992))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1174)) (.bad r1582)) (.bad r2989)) (.bad r4055))) (.bad r1581)) (.bad r2990)))
theorem valid4916 : node4916.valid ![2,5,4,3,0,0,0,0] ![2,5,4,6,2,2,1,1]=true := by decide +kernel
def node4917 : Tree := (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r4054))) (.branch 4 1 (.branch 7 1 .skip (.bad r1381)) (.bad r4815))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1580)) (.bad r5934))) (.bad r2987)) (.bad r4053))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 0 4 .skip (.bad r5936))) (.branch 0 4 (.branch 3 5 .skip (.bad r2991)) (.bad r5935))) (.branch 3 5 (.branch 6 1 .skip (.bad r1173)) (.bad r2992))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r1582)) (.bad r2989)) (.bad r4055))) (.bad r2990)) (.bad r4816))) (.bad r4814))
theorem valid4917 : node4917.valid ![3,5,4,3,0,0,0,0] ![5,5,4,6,2,2,1,1]=true := by decide +kernel
def node4918 : Tree := .branch 0 3 node4916 node4917
theorem valid4918 : node4918.valid ![2,5,4,3,0,0,0,0] ![5,5,4,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4916,valid4917⟩
def node4919 : Tree := (.bad r2988)
theorem valid4919 : node4919.valid ![2,5,4,3,3,0,0,0] ![5,5,4,6,3,2,1,1]=true := by decide +kernel
def node4920 : Tree := .branch 4 3 node4918 node4919
theorem valid4920 : node4920.valid ![2,5,4,3,0,0,0,0] ![5,5,4,6,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4918,valid4919⟩
def node4921 : Tree := (.bad r1568)
theorem valid4921 : node4921.valid ![2,5,4,3,0,0,0,2] ![5,5,4,6,3,2,1,2]=true := by decide +kernel
def node4922 : Tree := .branch 7 2 node4920 node4921
theorem valid4922 : node4922.valid ![2,5,4,3,0,0,0,0] ![5,5,4,6,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4920,valid4921⟩
def node4923 : Tree := (.bad r2986)
theorem valid4923 : node4923.valid ![2,5,4,3,0,0,2,0] ![5,5,4,6,3,2,2,2]=true := by decide +kernel
def node4924 : Tree := .branch 6 2 node4922 node4923
theorem valid4924 : node4924.valid ![2,5,4,3,0,0,0,0] ![5,5,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4922,valid4923⟩
def node4925 : Tree := .branch 3 3 node4915 node4924
theorem valid4925 : node4925.valid ![2,5,4,2,0,0,0,0] ![5,5,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4915,valid4924⟩
def node4926 : Tree := .branch 0 2 node4914 node4925
theorem valid4926 : node4926.valid ![1,5,4,2,0,0,0,0] ![5,5,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4914,valid4925⟩
def node4927 : Tree := (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r955)) (.bad r1168))) (.bad r1566))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1781))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r1782))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1380)) (.bad r1779)) (.bad r3133))) (.bad r1379)) (.bad r1780))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1789)) (.bad r3137)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1786)) (.bad r3136))) (.branch 4 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1790)) (.bad r1381)) (.bad r3135))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1580)) (.bad r1788))) (.bad r1791)) (.bad r1784)) (.bad r1785))) (.bad r1787)) (.bad r1783)) (.bad r3134)))
theorem valid4927 : node4927.valid ![1,6,4,2,0,0,0,0] ![1,6,4,5,3,2,2,1]=true := by decide +kernel
def node4928 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1780)) (.bad r2001)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1781)) (.bad r3260))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1378)) (.bad r1779))) (.bad r1782)) (.bad r2000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r2004))) (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r3264))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1784)) (.bad r1785)) (.bad r3265))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r2005)) (.bad r1786)) (.bad r2003)) (.bad r3262))) (.bad r2002)) (.bad r3263)))
theorem valid4928 : node4928.valid ![1,7,4,2,0,0,0,0] ![1,7,4,5,2,2,1,1]=true := by decide +kernel
def node4929 : Tree := (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 4 (.branch 3 3 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2581))) (.branch 4 2 (.branch 1 10 .skip (.bad r2583)) (.bad r2210))) (.bad r2213))) (.branch 3 3 (.branch 4 1 .skip (.bad r2207)) (.bad r3375))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.branch 1 9 (.branch 3 4 .skip (.bad r2211)) (.bad r2421))) (.bad r2000)) (.bad r3374))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 2 (.branch 3 3 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r2419))) (.branch 1 9 (.branch 4 1 .skip (.bad r2209)) (.bad r3461))) (.bad r2001)) (.bad r2212)) (.bad r2205)) (.bad r2206))) (.bad r3376)) (.bad r3373))
theorem valid4929 : node4929.valid ![1,8,4,2,0,0,0,0] ![1,10,4,5,2,2,1,1]=true := by decide +kernel
def node4930 : Tree := .branch 1 8 node4928 node4929
theorem valid4930 : node4930.valid ![1,7,4,2,0,0,0,0] ![1,10,4,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4928,valid4929⟩
def node4931 : Tree := (.bad r3261)
theorem valid4931 : node4931.valid ![1,7,4,2,3,0,0,0] ![1,10,4,5,3,2,1,1]=true := by decide +kernel
def node4932 : Tree := .branch 4 3 node4930 node4931
theorem valid4932 : node4932.valid ![1,7,4,2,0,0,0,0] ![1,10,4,5,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4930,valid4931⟩
def node4933 : Tree := (.bad r3259)
theorem valid4933 : node4933.valid ![1,7,4,2,0,0,2,0] ![1,10,4,5,3,2,2,1]=true := by decide +kernel
def node4934 : Tree := .branch 6 2 node4932 node4933
theorem valid4934 : node4934.valid ![1,7,4,2,0,0,0,0] ![1,10,4,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4932,valid4933⟩
def node4935 : Tree := .branch 1 7 node4927 node4934
theorem valid4935 : node4935.valid ![1,6,4,2,0,0,0,0] ![1,10,4,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4927,valid4934⟩
def node4936 : Tree := (.branch 3 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1378)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1779))) (.branch 5 1 (.branch 6 1 .skip (.bad r1782)) (.bad r3133))) (.bad r1379)) (.bad r1780))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1566)) (.bad r1380))) (.bad r1781)) (.bad r4124))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1789)) (.bad r3137)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1786)) (.bad r3136))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r1381)) (.bad r3135)) (.bad r4127))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1791)) (.bad r1784)) (.bad r1785)) (.bad r4126))) (.bad r1783)) (.bad r3134)))
theorem valid4936 : node4936.valid ![2,6,4,2,0,0,0,0] ![2,6,4,5,2,2,2,1]=true := by decide +kernel
def node4937 : Tree := (.branch 6 2 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1780)) (.bad r2001)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r3460))) (.bad r4271))) (.bad r3373))) (.branch 4 1 (.branch 5 1 .skip (.bad r3260)) (.bad r4198))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1782)) (.bad r3374))) (.bad r2000)) (.bad r4197))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 1 8 .skip (.bad r3376))) (.branch 1 8 (.branch 3 4 .skip (.bad r2004)) (.bad r3375))) (.branch 1 8 (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r3264)) (.bad r4272))) (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 1 9 .skip (.bad r3461)) (.bad r1784)) (.bad r1785)) (.bad r3265))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 4 .skip (.branch 1 8 (.branch 3 5 .skip (.bad r2005)) (.bad r2213))) (.bad r4345)) (.bad r1786)) (.bad r2003)) (.bad r3262))) (.bad r2002)) (.bad r3263))) (.bad r3259))
theorem valid4937 : node4937.valid ![2,7,4,2,0,0,0,0] ![2,9,4,5,2,2,2,1]=true := by decide +kernel
def node4938 : Tree := .branch 1 7 node4936 node4937
theorem valid4938 : node4938.valid ![2,6,4,2,0,0,0,0] ![2,9,4,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4936,valid4937⟩
def node4939 : Tree := (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3373))) (.branch 5 2 (.branch 1 8 .skip (.bad r4271)) (.bad r1780))) (.bad r3133))) (.branch 1 8 (.branch 5 1 .skip (.branch 4 2 (.branch 0 5 (.branch 5 2 .skip (.branch 1 7 (.branch 4 1 .skip (.bad r1780)) (.bad r4999))) (.branch 1 7 (.branch 5 2 .skip (.bad r7109)) .skip)) (.bad r3133))) .skip)) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1781)) (.bad r4198)) (.bad r6129))) (.bad r4901))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4197)) (.bad r6128))) (.branch 1 7 (.branch 5 1 .skip (.bad r1779)) (.bad r5000))) (.bad r1378)) (.bad r1782)) (.bad r4124)))
theorem valid4939 : node4939.valid ![3,6,4,2,0,0,0,0] ![5,8,4,2,2,2,1,1]=true := by decide +kernel
def node4940 : Tree := (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3376)) (.bad r6278))) (.bad r7112))) (.branch 1 7 (.branch 3 4 .skip (.bad r3136)) (.bad r5001))) (.branch 3 4 (.branch 7 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4272)) (.bad r6277))) (.bad r1381)) (.bad r4127))) (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 1 8 .skip (.bad r5091)) (.bad r1784)) (.bad r1785)) (.bad r4903))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 3 4 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r5002)) (.bad r6130))) (.bad r3137)) (.bad r1786)) (.bad r3135)) (.bad r4126))) (.bad r3134)) (.bad r4902))
theorem valid4940 : node4940.valid ![3,6,4,3,0,0,0,0] ![5,8,4,5,2,2,1,1]=true := by decide +kernel
def node4941 : Tree := .branch 3 3 node4939 node4940
theorem valid4941 : node4941.valid ![3,6,4,2,0,0,0,0] ![5,8,4,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4939,valid4940⟩
def node4942 : Tree := .skip
theorem valid4942 : node4942.valid ![3,9,4,2,0,0,0,0] ![5,9,4,5,2,2,1,1]=true := by decide +kernel
def node4943 : Tree := .branch 1 9 node4941 node4942
theorem valid4943 : node4943.valid ![3,6,4,2,0,0,0,0] ![5,9,4,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4941,valid4942⟩
def node4944 : Tree := (.bad r4900)
theorem valid4944 : node4944.valid ![3,6,4,2,0,0,2,0] ![5,9,4,5,2,2,2,1]=true := by decide +kernel
def node4945 : Tree := .branch 6 2 node4943 node4944
theorem valid4945 : node4945.valid ![3,6,4,2,0,0,0,0] ![5,9,4,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4943,valid4944⟩
def node4946 : Tree := .branch 0 3 node4938 node4945
theorem valid4946 : node4946.valid ![2,6,4,2,0,0,0,0] ![5,9,4,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4938,valid4945⟩
def node4947 : Tree := .skip
theorem valid4947 : node4947.valid ![2,10,4,2,0,0,0,0] ![5,10,4,5,2,2,2,1]=true := by decide +kernel
def node4948 : Tree := .branch 1 10 node4946 node4947
theorem valid4948 : node4948.valid ![2,6,4,2,0,0,0,0] ![5,10,4,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4946,valid4947⟩
def node4949 : Tree := (.bad r4125)
theorem valid4949 : node4949.valid ![2,6,4,2,3,0,0,0] ![5,10,4,5,3,2,2,1]=true := by decide +kernel

end
end Profile61

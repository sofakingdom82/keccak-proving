import Profile61Boxes66
import Profile61Rows10
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows25
import Profile61Rows26
import Profile61Rows3
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows38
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
def node6030 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2741))) (.branch 5 2 (.branch 7 1 .skip (.bad r995)) (.bad r1194))) (.bad r789)) (.bad r2740))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r997)))) (.branch 5 1 (.branch 4 3 .skip (.bad r792)) (.bad r1196))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r791))) (.bad r1184)) (.bad r2742))) (.bad r790)) (.bad r996)) (.bad r1195)))
theorem valid6030 : node6030.valid ![2,3,6,1,0,0,0,0] ![2,3,6,1,3,3,2,2]=true := by decide +kernel
def node6031 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r995))) (.branch 6 1 (.branch 7 1 .skip (.bad r2741)) (.bad r1194))) (.bad r789)) (.bad r2740))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2740)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r788)) (.bad r995))) (.bad r2741))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2740)) (.bad r1194)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2741)) (.bad r6803)))) (.bad r5544))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1183)) (.bad r5545))) (.bad r997))) (.branch 4 2 (.branch 5 1 .skip (.bad r1196)) (.bad r4663))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1184)) (.bad r5546))) (.bad r2742)) (.bad r4662))) (.bad r996)) (.bad r1195))) (.bad r4661))
theorem valid6031 : node6031.valid ![3,3,6,1,0,0,0,0] ![5,3,6,1,3,3,2,2]=true := by decide +kernel
def node6032 : Tree := .branch 0 3 node6030 node6031
theorem valid6032 : node6032.valid ![2,3,6,1,0,0,0,0] ![5,3,6,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6030,valid6031⟩
def node6033 : Tree := (.bad r3844)
theorem valid6033 : node6033.valid ![2,3,6,1,4,0,0,0] ![5,3,6,1,4,3,2,2]=true := by decide +kernel
def node6034 : Tree := .branch 4 4 node6032 node6033
theorem valid6034 : node6034.valid ![2,3,6,1,0,0,0,0] ![5,3,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6032,valid6033⟩
def node6035 : Tree := .branch 0 2 node6029 node6034
theorem valid6035 : node6035.valid ![1,3,6,1,0,0,0,0] ![5,3,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6029,valid6034⟩
def node6036 : Tree := (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r1197))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r795)) (.bad r1186))) (.bad r794)) (.bad r998))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r984)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1189)) (.bad r1001))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r796)) (.bad r1000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r799))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r1199))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r566)) (.bad r986)) (.bad r798)) (.bad r2814))) (.bad r985)) (.bad r1198))) (.bad r797)) (.bad r1188)))
theorem valid6036 : node6036.valid ![1,3,6,2,0,0,0,0] ![1,3,6,6,3,2,2,1]=true := by decide +kernel
def node6037 : Tree := (.branch 0 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1186))) (.branch 5 1 (.branch 6 1 .skip (.bad r999)) (.bad r3845))) (.bad r794)) (.bad r998))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r551)) (.bad r795))) (.bad r1187)) (.bad r1197))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r3845)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1187)) (.bad r5550))) (.bad r4665))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r793)) (.bad r1186)) (.bad r5548))) (.bad r999)) (.bad r1197))) (.bad r4664)))
theorem valid6037 : node6037.valid ![2,3,6,2,0,0,0,0] ![5,3,6,2,2,2,2,1]=true := by decide +kernel
def node6038 : Tree := (.branch 5 2 (.branch 6 2 (.branch 0 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1001))) (.branch 4 1 (.branch 7 1 .skip (.bad r796)) (.bad r3848))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1000)) (.bad r3849))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 5 .skip (.branch 5 1 (.branch 3 6 .skip (.row 25)) (.bad r1199))) (.branch 3 5 (.branch 5 1 .skip (.bad r798)) (.bad r2814))) (.bad r1198)) (.bad r3850)) (.bad r3851))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 5 (.branch 3 4 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5370))) (.branch 4 2 (.branch 0 5 .skip (.bad r6804)) (.bad r1198))) (.bad r2814))) (.branch 0 4 (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r3850)) (.bad r5552))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r796)) (.bad r3848)) (.bad r3851))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r1199)) (.bad r5371))) (.bad r1189)) (.bad r1000)) (.bad r3849))) (.bad r4666))) (.bad r1188)) (.bad r3847))
theorem valid6038 : node6038.valid ![2,3,6,3,0,0,0,0] ![5,3,6,6,2,2,2,1]=true := by decide +kernel
def node6039 : Tree := .branch 3 3 node6037 node6038
theorem valid6039 : node6039.valid ![2,3,6,2,0,0,0,0] ![5,3,6,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6037,valid6038⟩
def node6040 : Tree := (.bad r3846)
theorem valid6040 : node6040.valid ![2,3,6,2,3,0,0,0] ![5,3,6,6,3,2,2,1]=true := by decide +kernel
def node6041 : Tree := .branch 4 3 node6039 node6040
theorem valid6041 : node6041.valid ![2,3,6,2,0,0,0,0] ![5,3,6,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6039,valid6040⟩
def node6042 : Tree := .branch 0 2 node6036 node6041
theorem valid6042 : node6042.valid ![1,3,6,2,0,0,0,0] ![5,3,6,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6036,valid6041⟩
def node6043 : Tree := (.bad r982)
theorem valid6043 : node6043.valid ![1,3,6,2,4,0,0,0] ![5,3,6,6,4,2,2,1]=true := by decide +kernel
def node6044 : Tree := .branch 4 4 node6042 node6043
theorem valid6044 : node6044.valid ![1,3,6,2,0,0,0,0] ![5,3,6,6,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6042,valid6043⟩
def node6045 : Tree := (.bad r1185)
theorem valid6045 : node6045.valid ![1,3,6,2,0,3,0,0] ![5,3,6,6,4,3,2,1]=true := by decide +kernel
def node6046 : Tree := .branch 5 3 node6044 node6045
theorem valid6046 : node6046.valid ![1,3,6,2,0,0,0,0] ![5,3,6,6,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6044,valid6045⟩
def node6047 : Tree := (.bad r2743)
theorem valid6047 : node6047.valid ![1,3,6,2,0,0,0,2] ![5,3,6,6,4,3,2,2]=true := by decide +kernel
def node6048 : Tree := .branch 7 2 node6046 node6047
theorem valid6048 : node6048.valid ![1,3,6,2,0,0,0,0] ![5,3,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6046,valid6047⟩
def node6049 : Tree := .branch 3 2 node6035 node6048
theorem valid6049 : node6049.valid ![1,3,6,1,0,0,0,0] ![5,3,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6035,valid6048⟩
def node6050 : Tree := .branch 0 1 node6028 node6049
theorem valid6050 : node6050.valid ![0,3,6,1,0,0,0,0] ![5,3,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6028,valid6049⟩
def node6051 : Tree := (.bad r539)
theorem valid6051 : node6051.valid ![0,3,6,1,0,4,0,0] ![5,3,6,6,4,4,2,2]=true := by decide +kernel
def node6052 : Tree := .branch 5 4 node6050 node6051
theorem valid6052 : node6052.valid ![0,3,6,1,0,0,0,0] ![5,3,6,6,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6050,valid6051⟩
def node6053 : Tree := (.bad r994)
theorem valid6053 : node6053.valid ![0,3,6,1,0,0,3,0] ![5,3,6,6,4,4,3,2]=true := by decide +kernel
def node6054 : Tree := .branch 6 3 node6052 node6053
theorem valid6054 : node6054.valid ![0,3,6,1,0,0,0,0] ![5,3,6,6,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6052,valid6053⟩
def node6055 : Tree := .branch 3 1 node6019 node6054
theorem valid6055 : node6055.valid ![0,3,6,0,0,0,0,0] ![5,3,6,6,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6019,valid6054⟩
def node6056 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r526))) (.branch 6 1 (.branch 7 1 .skip (.bad r782)) (.bad r989))) (.bad r475)) (.bad r781)))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r784))) (.bad r991))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r1180)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1388)) (.bad r1193))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r787)) (.bad r992)) (.bad r1192))) (.bad r1387))) (.bad r1191)) (.bad r1399)))
theorem valid6056 : node6056.valid ![0,4,6,0,0,0,0,0] ![0,4,6,0,4,3,2,2]=true := by decide +kernel
def node6057 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1390))) (.branch 5 2 (.branch 7 1 .skip (.bad r995)) (.bad r1194))) (.bad r789)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r997)))) (.branch 5 1 (.branch 4 3 .skip (.bad r792)) (.bad r1196))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r791))) (.bad r1184)) (.bad r1391))) (.bad r790)) (.bad r996)) (.bad r1195)))
theorem valid6057 : node6057.valid ![0,4,6,1,0,0,0,0] ![0,4,6,1,3,3,2,2]=true := by decide +kernel
def node6058 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 6 1 (.branch 5 2 .skip (.bad r551)) (.bad r1197))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r795)) (.bad r1186)) (.bad r1401))) (.bad r794)) (.bad r998))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1198)) (.bad r1405)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r1404))) (.branch 4 1 (.branch 7 1 (.branch 3 5 .skip (.bad r799)) (.bad r796)) (.bad r1403))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r984)) (.bad r798))) (.bad r1199)) (.bad r1189)) (.bad r1000))) (.bad r797)) (.bad r1188)) (.bad r1402))) (.bad r1185)) (.bad r1392))
theorem valid6058 : node6058.valid ![0,4,6,2,0,0,0,0] ![0,4,6,5,3,3,2,2]=true := by decide +kernel
def node6059 : Tree := .branch 3 2 node6057 node6058
theorem valid6059 : node6059.valid ![0,4,6,1,0,0,0,0] ![0,4,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6057,valid6058⟩
def node6060 : Tree := (.bad r1400)
theorem valid6060 : node6060.valid ![0,4,6,1,4,0,0,0] ![0,4,6,5,4,3,2,2]=true := by decide +kernel
def node6061 : Tree := .branch 4 4 node6059 node6060
theorem valid6061 : node6061.valid ![0,4,6,1,0,0,0,0] ![0,4,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6059,valid6060⟩
def node6062 : Tree := .branch 3 1 node6056 node6061
theorem valid6062 : node6062.valid ![0,4,6,0,0,0,0,0] ![0,4,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6056,valid6061⟩
def node6063 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1190))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 6 1 (.branch 5 3 .skip (.bad r782)) (.bad r1398))) (.bad r2813))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r784))) (.bad r991))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r1180)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1388)) (.bad r1193))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r787)) (.bad r992)) (.bad r1192))) (.bad r1387))) (.bad r1191)) (.bad r1399)))
theorem valid6063 : node6063.valid ![1,4,6,0,0,0,0,0] ![1,4,6,0,4,3,2,2]=true := by decide +kernel
def node6064 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r2812)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 6 1 (.branch 5 3 .skip (.bad r782)) (.bad r1398))) (.bad r2813))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r2812)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r4743))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r989)) (.bad r5743))) (.bad r1398))) (.bad r2813)) (.bad r4742))))
theorem valid6064 : node6064.valid ![2,4,6,0,0,0,0,0] ![5,4,6,0,0,3,2,2]=true := by decide +kernel
def node6065 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r784))) (.bad r991))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r992)) (.bad r3968))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1388)) (.bad r1192)) (.bad r3969))) (.bad r1387)) (.bad r3967))) (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r990)) (.bad r5745))) (.bad r1386))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r991)) (.bad r5746))) (.bad r4744))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 .skip (.bad r5543))) (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r992)) (.bad r3968))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1388)) (.bad r1192)) (.bad r3969))) (.bad r1387)) (.bad r3967)))) (.bad r1191)) (.bad r1399))
theorem valid6065 : node6065.valid ![2,4,6,0,1,0,0,0] ![5,4,6,0,4,3,2,2]=true := by decide +kernel
def node6066 : Tree := .branch 4 1 node6064 node6065
theorem valid6066 : node6066.valid ![2,4,6,0,0,0,0,0] ![5,4,6,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6064,valid6065⟩
def node6067 : Tree := .branch 0 2 node6063 node6066
theorem valid6067 : node6067.valid ![1,4,6,0,0,0,0,0] ![5,4,6,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6063,valid6066⟩
def node6068 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1390))) (.branch 5 2 (.branch 7 1 .skip (.bad r995)) (.bad r1194))) (.bad r789)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r997)))) (.branch 5 1 (.branch 4 3 .skip (.bad r792)) (.bad r1196))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r791))) (.bad r1184)) (.bad r1391))) (.bad r790)) (.bad r996)) (.bad r1195)))
theorem valid6068 : node6068.valid ![1,4,6,1,0,0,0,0] ![1,4,6,1,3,3,2,2]=true := by decide +kernel
def node6069 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1186))) (.branch 5 1 (.branch 6 1 .skip (.bad r999)) (.bad r1401))) (.bad r794)) (.bad r998))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r551)) (.bad r795))) (.bad r1187)) (.bad r1197))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1198)) (.bad r1405)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r1404))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r796)) (.bad r1403)) (.bad r2891))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1199)) (.bad r1189)) (.bad r1000)) (.bad r2890))) (.bad r1188)) (.bad r1402))) (.bad r1185)) (.bad r2889)) (.bad r1392))
theorem valid6069 : node6069.valid ![1,4,6,2,0,0,0,0] ![1,4,6,5,3,3,2,2]=true := by decide +kernel
def node6070 : Tree := .branch 3 2 node6068 node6069
theorem valid6070 : node6070.valid ![1,4,6,1,0,0,0,0] ![1,4,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6068,valid6069⟩
def node6071 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r995))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r1194))) (.bad r789)) (.bad r1389))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3973))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r3974))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r997)) (.bad r1196)) (.bad r3971))) (.bad r996)) (.bad r1195)) (.bad r3972))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r788)) (.bad r995)) (.bad r5749))) (.bad r1390))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6930))) (.bad r3973))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r3974))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r997)) (.bad r5547))) (.bad r1196)) (.bad r3971))) (.bad r1195)) (.bad r3972))) (.bad r4745)))
theorem valid6071 : node6071.valid ![2,4,6,1,0,0,0,0] ![5,4,6,1,3,2,2,2]=true := by decide +kernel
def node6072 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r1401)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3976)) (.bad r3978))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r999)) (.bad r1197)) (.bad r3977))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r1404))) (.branch 3 4 (.branch 7 1 .skip (.bad r796)) (.bad r2891))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1000)) (.bad r3980))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1405)) (.bad r1001)) (.bad r1403)) (.bad r2890))) (.bad r1402)) (.bad r3979)))
theorem valid6072 : node6072.valid ![2,4,6,2,0,0,0,0] ![2,4,6,5,2,2,1,1]=true := by decide +kernel
def node6073 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5549))) (.branch 5 2 (.branch 0 5 .skip (.bad r6931)) (.bad r998))) (.bad r1401))) (.branch 4 1 (.branch 5 1 .skip (.bad r3976)) (.bad r3978))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r999)) (.bad r5551))) (.bad r1197)) (.bad r3977))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 .skip (.bad r5752))) (.branch 0 4 (.branch 3 4 .skip (.bad r1404)) (.bad r5552))) (.branch 3 4 (.branch 7 1 (.branch 0 5 .skip (.bad r6933)) (.bad r796)) (.bad r2891))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1000)) (.bad r3980))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1001)) (.bad r1403)) (.bad r2890)) (.bad r4746))) (.bad r1402)) (.bad r3979)))
theorem valid6073 : node6073.valid ![3,4,6,2,0,0,0,0] ![5,4,6,5,2,2,1,1]=true := by decide +kernel
def node6074 : Tree := .branch 0 3 node6072 node6073
theorem valid6074 : node6074.valid ![2,4,6,2,0,0,0,0] ![5,4,6,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6072,valid6073⟩
def node6075 : Tree := (.bad r2889)
theorem valid6075 : node6075.valid ![2,4,6,2,3,0,0,0] ![5,4,6,5,3,2,1,1]=true := by decide +kernel
def node6076 : Tree := .branch 4 3 node6074 node6075
theorem valid6076 : node6076.valid ![2,4,6,2,0,0,0,0] ![5,4,6,5,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6074,valid6075⟩
def node6077 : Tree := (.bad r1392)
theorem valid6077 : node6077.valid ![2,4,6,2,0,0,0,2] ![5,4,6,5,3,2,1,2]=true := by decide +kernel
def node6078 : Tree := .branch 7 2 node6076 node6077
theorem valid6078 : node6078.valid ![2,4,6,2,0,0,0,0] ![5,4,6,5,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6076,valid6077⟩
def node6079 : Tree := (.bad r3975)
theorem valid6079 : node6079.valid ![2,4,6,2,0,0,2,0] ![5,4,6,5,3,2,2,2]=true := by decide +kernel
def node6080 : Tree := .branch 6 2 node6078 node6079
theorem valid6080 : node6080.valid ![2,4,6,2,0,0,0,0] ![5,4,6,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6078,valid6079⟩
def node6081 : Tree := .branch 3 2 node6071 node6080
theorem valid6081 : node6081.valid ![2,4,6,1,0,0,0,0] ![5,4,6,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6071,valid6080⟩
def node6082 : Tree := (.bad r3970)
theorem valid6082 : node6082.valid ![2,4,6,1,0,3,0,0] ![5,4,6,5,3,3,2,2]=true := by decide +kernel
def node6083 : Tree := .branch 5 3 node6081 node6082
theorem valid6083 : node6083.valid ![2,4,6,1,0,0,0,0] ![5,4,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6081,valid6082⟩
def node6084 : Tree := .branch 0 2 node6070 node6083
theorem valid6084 : node6084.valid ![1,4,6,1,0,0,0,0] ![5,4,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6070,valid6083⟩
def node6085 : Tree := (.bad r1400)
theorem valid6085 : node6085.valid ![1,4,6,1,4,0,0,0] ![5,4,6,5,4,3,2,2]=true := by decide +kernel
def node6086 : Tree := .branch 4 4 node6084 node6085
theorem valid6086 : node6086.valid ![1,4,6,1,0,0,0,0] ![5,4,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6084,valid6085⟩
def node6087 : Tree := .branch 3 1 node6067 node6086
theorem valid6087 : node6087.valid ![1,4,6,0,0,0,0,0] ![5,4,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6067,valid6086⟩
def node6088 : Tree := .branch 0 1 node6062 node6087
theorem valid6088 : node6088.valid ![0,4,6,0,0,0,0,0] ![5,4,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6062,valid6087⟩
def node6089 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 6 1 (.branch 5 3 .skip (.bad r782)) (.bad r1398))) (.bad r1587))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r784))) (.bad r991))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r992)) (.bad r1598))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1180)) (.bad r1388)) (.bad r1192))) (.bad r1387)) (.bad r1597))) (.bad r1191)) (.bad r1399)))
theorem valid6089 : node6089.valid ![0,5,6,0,0,0,0,0] ![0,5,6,0,4,3,2,2]=true := by decide +kernel
def node6090 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r995))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r1194))) (.bad r789)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r997)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1196)) (.bad r1601))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1184)) (.bad r1391)) (.bad r1600))) (.bad r996)) (.bad r1195)))
theorem valid6090 : node6090.valid ![0,5,6,1,0,0,0,0] ![0,5,6,1,3,2,2,2]=true := by decide +kernel
def node6091 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r1401)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1187)) (.bad r1603))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r793)) (.bad r1186))) (.bad r999)) (.bad r1197))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r1404))) (.branch 3 4 (.branch 7 1 .skip (.bad r796)) (.bad r1607))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1000)) (.bad r1608))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1405)) (.bad r1001)) (.bad r1403)) (.bad r1605))) (.bad r1402)) (.bad r1606))) (.bad r1604)) (.bad r1392)) (.bad r1602))
theorem valid6091 : node6091.valid ![0,5,6,2,0,0,0,0] ![0,5,6,5,3,2,2,2]=true := by decide +kernel
def node6092 : Tree := .branch 3 2 node6090 node6091
theorem valid6092 : node6092.valid ![0,5,6,1,0,0,0,0] ![0,5,6,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6090,valid6091⟩
def node6093 : Tree := (.bad r1400)
theorem valid6093 : node6093.valid ![0,5,6,1,4,0,0,0] ![0,5,6,5,4,2,2,2]=true := by decide +kernel
def node6094 : Tree := .branch 4 4 node6092 node6093
theorem valid6094 : node6094.valid ![0,5,6,1,0,0,0,0] ![0,5,6,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6092,valid6093⟩
def node6095 : Tree := (.bad r1599)
theorem valid6095 : node6095.valid ![0,5,6,1,0,3,0,0] ![0,5,6,5,4,3,2,2]=true := by decide +kernel
def node6096 : Tree := .branch 5 3 node6094 node6095
theorem valid6096 : node6096.valid ![0,5,6,1,0,0,0,0] ![0,5,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6094,valid6095⟩
def node6097 : Tree := .branch 3 1 node6089 node6096
theorem valid6097 : node6097.valid ![0,5,6,0,0,0,0,0] ![0,5,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6089,valid6096⟩
def node6098 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1816))) (.branch 5 2 (.branch 7 1 .skip (.bad r1398)) (.bad r1817))) (.bad r1587)) (.bad r1815))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1597)) (.bad r1821)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1193)) (.bad r1820))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1386)) (.bad r1192))) (.bad r1598)) (.bad r1818))) (.bad r1191)) (.bad r1399)) (.bad r1819)))
theorem valid6098 : node6098.valid ![0,6,6,0,0,0,0,0] ![0,6,6,0,3,3,2,2]=true := by decide +kernel
def node6099 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1194)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1390)) (.bad r1824))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1601))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r1826))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1196)) (.bad r1600)) (.bad r1827))) (.bad r1195)) (.bad r1825))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1606)) (.bad r1833)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1830)) (.bad r1832))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1607)) (.bad r1197)) (.bad r1831))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1401)) (.bad r1605))) (.bad r1608)) (.bad r1603)) (.bad r1828))) (.bad r1604)) (.bad r1602)) (.bad r1829))) (.bad r1599)) (.bad r1823))
theorem valid6099 : node6099.valid ![0,6,6,1,0,0,0,0] ![0,6,6,4,3,3,2,2]=true := by decide +kernel
def node6100 : Tree := .branch 3 1 node6098 node6099
theorem valid6100 : node6100.valid ![0,6,6,0,0,0,0,0] ![0,6,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6098,valid6099⟩
def node6101 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1816)) (.bad r1817))) (.bad r1587)) (.bad r1815))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1597)) (.bad r1821)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1820)) (.bad r2024))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1598)) (.bad r1818)) (.bad r2023))) (.bad r1399)) (.bad r1819)))
theorem valid6101 : node6101.valid ![0,7,6,0,0,0,0,0] ![0,7,6,0,3,2,2,2]=true := by decide +kernel
def node6102 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1815)) (.bad r1817)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r2023))) (.branch 5 1 (.branch 6 1 .skip (.bad r2237)) (.bad r2238))) (.bad r1819)) (.bad r2236))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2236)) (.bad r2238)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2237)) (.bad r2436))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2593))) (.branch 4 1 (.branch 6 1 .skip (.bad r2436)) (.bad r2594))) (.bad r2592))) (.bad r2434))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2435))) (.branch 1 9 (.branch 5 1 .skip (.bad r1820)) (.bad r2437))) (.bad r1816)) (.bad r2024)) (.bad r2235))) (.bad r2239)) (.bad r2234))
theorem valid6102 : node6102.valid ![0,8,6,0,0,0,0,0] ![0,10,6,0,3,2,2,2]=true := by decide +kernel
def node6103 : Tree := .branch 1 8 node6101 node6102
theorem valid6103 : node6103.valid ![0,7,6,0,0,0,0,0] ![0,10,6,0,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6101,valid6102⟩
def node6104 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1825)) (.bad r1827)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1601)) (.bad r2026))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1194)) (.bad r1600))) (.bad r1826)) (.bad r1824))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1832))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r2030))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1603)) (.bad r1828)) (.bad r2031))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1833)) (.bad r1830)) (.bad r1831)) (.bad r2028))) (.bad r1829)) (.bad r2029)))
theorem valid6104 : node6104.valid ![0,7,6,1,0,0,0,0] ![0,7,6,4,2,2,1,1]=true := by decide +kernel
def node6105 : Tree := (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r2029)) (.bad r2247)))) (.branch 4 2 (.branch 3 2 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 3 .skip (.bad r2597))) (.bad r2440))) (.bad r2438))) (.branch 3 2 (.branch 4 1 (.branch 1 10 .skip (.bad r2595)) (.bad r2242)) (.bad r2245))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r1824)) (.bad r2243)) (.bad r2246))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 1 9 (.branch 3 3 .skip (.bad r2031)) (.bad r2439))) (.bad r2026)) (.bad r2240)) (.bad r2244))) (.bad r2248)) (.bad r2241))
theorem valid6105 : node6105.valid ![0,8,6,1,0,0,0,0] ![0,10,6,4,2,2,1,1]=true := by decide +kernel
def node6106 : Tree := .branch 1 8 node6104 node6105
theorem valid6106 : node6106.valid ![0,7,6,1,0,0,0,0] ![0,10,6,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6104,valid6105⟩
def node6107 : Tree := (.bad r2027)
theorem valid6107 : node6107.valid ![0,7,6,1,3,0,0,0] ![0,10,6,4,3,2,1,1]=true := by decide +kernel
def node6108 : Tree := .branch 4 3 node6106 node6107
theorem valid6108 : node6108.valid ![0,7,6,1,0,0,0,0] ![0,10,6,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6106,valid6107⟩
def node6109 : Tree := (.bad r1823)
theorem valid6109 : node6109.valid ![0,7,6,1,0,0,0,2] ![0,10,6,4,3,2,1,2]=true := by decide +kernel
def node6110 : Tree := .branch 7 2 node6108 node6109
theorem valid6110 : node6110.valid ![0,7,6,1,0,0,0,0] ![0,10,6,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6108,valid6109⟩
def node6111 : Tree := (.bad r2025)
theorem valid6111 : node6111.valid ![0,7,6,1,0,0,2,0] ![0,10,6,4,3,2,2,2]=true := by decide +kernel
def node6112 : Tree := .branch 6 2 node6110 node6111
theorem valid6112 : node6112.valid ![0,7,6,1,0,0,0,0] ![0,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6110,valid6111⟩
def node6113 : Tree := .branch 3 1 node6103 node6112
theorem valid6113 : node6113.valid ![0,7,6,0,0,0,0,0] ![0,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6103,valid6112⟩
def node6114 : Tree := (.bad r2022)
theorem valid6114 : node6114.valid ![0,7,6,0,0,3,0,0] ![0,10,6,4,3,3,2,2]=true := by decide +kernel
def node6115 : Tree := .branch 5 3 node6113 node6114
theorem valid6115 : node6115.valid ![0,7,6,0,0,0,0,0] ![0,10,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6113,valid6114⟩
def node6116 : Tree := .branch 1 7 node6100 node6115
theorem valid6116 : node6116.valid ![0,6,6,0,0,0,0,0] ![0,10,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6100,valid6115⟩
def node6117 : Tree := (.bad r1834)
theorem valid6117 : node6117.valid ![0,6,6,5,0,0,0,0] ![0,10,6,5,3,3,2,2]=true := by decide +kernel
def node6118 : Tree := .branch 3 5 node6116 node6117
theorem valid6118 : node6118.valid ![0,6,6,0,0,0,0,0] ![0,10,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6116,valid6117⟩
def node6119 : Tree := (.bad r1822)
theorem valid6119 : node6119.valid ![0,6,6,0,4,0,0,0] ![0,10,6,5,4,3,2,2]=true := by decide +kernel

end
end Profile61

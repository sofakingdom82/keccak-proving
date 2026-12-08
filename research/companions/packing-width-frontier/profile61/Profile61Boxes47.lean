import Profile61Boxes41
import Profile61Boxes42
import Profile61Boxes44
import Profile61Boxes45
import Profile61Boxes46
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4230 : Tree := (.bad r2873)
theorem valid4230 : node4230.valid ![1,5,3,2,0,0,3,0] ![5,10,3,2,4,3,3,2]=true := by decide +kernel
def node4231 : Tree := .branch 6 3 node4229 node4230
theorem valid4231 : node4231.valid ![1,5,3,2,0,0,0,0] ![5,10,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4229,valid4230⟩
def node4232 : Tree := .branch 0 1 node4198 node4231
theorem valid4232 : node4232.valid ![0,5,3,2,0,0,0,0] ![5,10,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4198,valid4231⟩
def node4233 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r931))) (.bad r1145))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r933)) (.bad r1339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1549)) (.bad r1365))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r934)) (.bad r1146)) (.bad r1364))) (.bad r1548)))
theorem valid4233 : node4233.valid ![0,5,3,3,0,0,0,0] ![0,5,3,3,3,2,2,1]=true := by decide +kernel
def node4234 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1149)))) (.branch 5 1 (.branch 4 2 .skip (.bad r937)) (.bad r1367))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r729)) (.bad r936))) (.bad r1341)) (.bad r1550))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1343))) (.branch 4 1 (.branch 7 1 .skip (.bad r733)) (.bad r1151))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r939)) (.bad r1342)) (.bad r1570))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 7 .skip (.branch 5 1 (.branch 3 8 .skip (.row 17)) (.bad r941))) (.branch 5 1 (.branch 3 7 .skip (.branch 3 8 (.row 16) (.bad r916))) (.bad r1122))) (.bad r940)) (.bad r1152)) (.bad r1571))) (.bad r1150))) (.bad r1569)) (.bad r1366))
theorem valid4234 : node4234.valid ![0,5,3,4,0,0,0,0] ![0,5,3,8,3,2,2,1]=true := by decide +kernel
def node4235 : Tree := .branch 3 4 node4233 node4234
theorem valid4235 : node4235.valid ![0,5,3,3,0,0,0,0] ![0,5,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4233,valid4234⟩
def node4236 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r931))) (.bad r1145))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r1146)) (.bad r1762))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1549)) (.bad r1364)) (.bad r1763))) (.bad r1548)) (.bad r1761))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1766))) (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r1767))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1149)) (.bad r1367)) (.bad r1764))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r1571))) (.branch 3 6 (.branch 6 1 .skip (.bad r1342)) (.bad r1770))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r1151)) (.bad r1570)) (.bad r1771))) (.bad r1769)) (.bad r1768))) (.bad r1569)) (.bad r1366)) (.bad r1765)))
theorem valid4236 : node4236.valid ![0,6,3,3,0,0,0,0] ![0,6,3,7,3,2,2,1]=true := by decide +kernel
def node4237 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1761)) (.bad r1763)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1365)) (.bad r1980))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1547)) (.bad r1364))) (.bad r1762)) (.bad r1978))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1769)) (.bad r1771)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1766)) (.bad r1768))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r1767)) (.bad r1983))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1770)) (.bad r1367)) (.bad r1764)) (.bad r1982))) (.bad r1765)))
theorem valid4237 : node4237.valid ![0,7,3,3,0,0,0,0] ![0,7,3,6,2,2,1,1]=true := by decide +kernel
def node4238 : Tree := (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 5 (.branch 3 4 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2403))) (.branch 4 2 (.branch 1 10 .skip (.bad r2570)) (.bad r2187))) (.bad r2189))) (.branch 3 4 (.branch 4 1 .skip (.bad r2184)) (.bad r2186))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.branch 1 9 (.branch 3 5 .skip (.bad r1983)) (.bad r2404))) (.bad r1978)) (.bad r2185))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 2 (.branch 3 4 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r2402))) (.branch 1 9 (.branch 4 1 .skip (.bad r1982)) (.bad r2405))) (.bad r1763)) (.bad r2188)) (.bad r1980)) (.bad r2182))) (.bad r2190)) (.bad r2183))
theorem valid4238 : node4238.valid ![0,8,3,3,0,0,0,0] ![0,10,3,6,2,2,1,1]=true := by decide +kernel
def node4239 : Tree := .branch 1 8 node4237 node4238
theorem valid4239 : node4239.valid ![0,7,3,3,0,0,0,0] ![0,10,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4237,valid4238⟩
def node4240 : Tree := (.bad r1984)
theorem valid4240 : node4240.valid ![0,7,3,7,0,0,0,0] ![0,10,3,7,2,2,1,1]=true := by decide +kernel
def node4241 : Tree := .branch 3 7 node4239 node4240
theorem valid4241 : node4241.valid ![0,7,3,3,0,0,0,0] ![0,10,3,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4239,valid4240⟩
def node4242 : Tree := (.bad r1981)
theorem valid4242 : node4242.valid ![0,7,3,3,3,0,0,0] ![0,10,3,7,3,2,1,1]=true := by decide +kernel
def node4243 : Tree := .branch 4 3 node4241 node4242
theorem valid4243 : node4243.valid ![0,7,3,3,0,0,0,0] ![0,10,3,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4241,valid4242⟩
def node4244 : Tree := (.bad r1979)
theorem valid4244 : node4244.valid ![0,7,3,3,0,0,2,0] ![0,10,3,7,3,2,2,1]=true := by decide +kernel
def node4245 : Tree := .branch 6 2 node4243 node4244
theorem valid4245 : node4245.valid ![0,7,3,3,0,0,0,0] ![0,10,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4243,valid4244⟩
def node4246 : Tree := .branch 1 7 node4236 node4245
theorem valid4246 : node4246.valid ![0,6,3,3,0,0,0,0] ![0,10,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4236,valid4245⟩
def node4247 : Tree := (.bad r1750)
theorem valid4247 : node4247.valid ![0,6,3,8,0,0,0,0] ![0,10,3,8,3,2,2,1]=true := by decide +kernel
def node4248 : Tree := .branch 3 8 node4246 node4247
theorem valid4248 : node4248.valid ![0,6,3,3,0,0,0,0] ![0,10,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4246,valid4247⟩
def node4249 : Tree := .branch 1 6 node4235 node4248
theorem valid4249 : node4249.valid ![0,5,3,3,0,0,0,0] ![0,10,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4235,valid4248⟩
def node4250 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r931))) (.bad r1145))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r1146)) (.bad r2973))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1339)) (.bad r1549)) (.bad r1364))) (.bad r1548)) (.bad r2972))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1149)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1367)) (.bad r2975))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1341)) (.bad r1550)) (.bad r2974))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1152))) (.branch 3 6 (.branch 7 1 .skip (.bad r733)) (.bad r1571))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r939)) (.bad r1342)) (.bad r2977))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1343)) (.bad r1151)) (.bad r1570)) (.bad r2978))) (.bad r1150)) (.bad r2976))) (.bad r1569)) (.bad r1366)))
theorem valid4250 : node4250.valid ![1,5,3,3,0,0,0,0] ![1,5,3,7,3,2,2,1]=true := by decide +kernel
def node4251 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r931))) (.bad r1145))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r1146)) (.bad r2973))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1549)) (.bad r1364)) (.bad r4044))) (.bad r1548)) (.bad r2972))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r2976)) (.bad r2978)))) (.branch 3 5 (.branch 4 1 .skip (.bad r2975)) (.bad r4047))) (.branch 4 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1571)) (.bad r1550)) (.bad r4046))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1149)) (.bad r1570))) (.bad r2977)) (.bad r1367)) (.bad r2974))) (.bad r1569)) (.bad r1366)) (.bad r4045)))
theorem valid4251 : node4251.valid ![2,5,3,3,0,0,0,0] ![2,5,3,6,3,2,2,1]=true := by decide +kernel
def node4252 : Tree := (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1364))) (.branch 5 1 (.branch 6 1 .skip (.bad r2973)) (.bad r4044))) (.bad r1548)) (.bad r2972))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2972)) (.bad r4044)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2973)) (.bad r5912))) (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2972)) (.bad r4044)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2973)) (.bad r5912)))) (.bad r5910))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r1145)) (.bad r1549)) (.bad r5911))) (.bad r1365)) (.bad r4800)))
theorem valid4252 : node4252.valid ![3,5,3,3,0,0,0,0] ![5,5,3,3,2,2,2,1]=true := by decide +kernel
def node4253 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r2976)) (.bad r5914))) (.bad r2978))) (.branch 3 5 (.branch 4 1 .skip (.bad r2975)) (.bad r4047))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r4046)) (.bad r4803))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r2977)) (.bad r5915))) (.bad r1367)) (.bad r2974)) (.bad r4802))) (.bad r1366)) (.bad r4045))
theorem valid4253 : node4253.valid ![3,5,3,4,0,0,0,0] ![5,5,3,6,2,2,2,1]=true := by decide +kernel
def node4254 : Tree := .branch 3 4 node4252 node4253
theorem valid4254 : node4254.valid ![3,5,3,3,0,0,0,0] ![5,5,3,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4252,valid4253⟩
def node4255 : Tree := (.bad r4801)
theorem valid4255 : node4255.valid ![3,5,3,3,3,0,0,0] ![5,5,3,6,3,2,2,1]=true := by decide +kernel
def node4256 : Tree := .branch 4 3 node4254 node4255
theorem valid4256 : node4256.valid ![3,5,3,3,0,0,0,0] ![5,5,3,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4254,valid4255⟩
def node4257 : Tree := .branch 0 3 node4251 node4256
theorem valid4257 : node4257.valid ![2,5,3,3,0,0,0,0] ![5,5,3,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4251,valid4256⟩
def node4258 : Tree := (.bad r4048)
theorem valid4258 : node4258.valid ![2,5,3,7,0,0,0,0] ![5,5,3,7,3,2,2,1]=true := by decide +kernel
def node4259 : Tree := .branch 3 7 node4257 node4258
theorem valid4259 : node4259.valid ![2,5,3,3,0,0,0,0] ![5,5,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4257,valid4258⟩
def node4260 : Tree := .branch 0 2 node4250 node4259
theorem valid4260 : node4260.valid ![1,5,3,3,0,0,0,0] ![5,5,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4250,valid4259⟩
def node4261 : Tree := (.branch 3 4 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r1547)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1364))) (.branch 5 1 (.branch 6 1 .skip (.bad r1762)) (.bad r1763))) (.bad r1548)) (.bad r1761))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1145)) (.bad r1549))) (.bad r1365)) (.bad r3119))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1769)) (.bad r1771)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1766)) (.bad r1768))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r1767)) (.bad r3122))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1770)) (.bad r1367)) (.bad r1764)) (.bad r3121))) (.bad r1366)) (.bad r1765)))
theorem valid4261 : node4261.valid ![1,6,3,3,0,0,0,0] ![1,6,3,6,2,2,2,1]=true := by decide +kernel
def node4262 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1761)) (.bad r1763)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1980)) (.bad r3248))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1762)) (.bad r1978)) (.bad r3247))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r1768))) (.branch 3 5 (.branch 7 1 .skip (.bad r1550)) (.bad r1983))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1367)) (.bad r1764)) (.bad r3250))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1766)) (.bad r1767)) (.bad r1982)) (.bad r3251))) (.bad r1765)) (.bad r3249)))
theorem valid4262 : node4262.valid ![1,7,3,3,0,0,0,0] ![1,7,3,6,2,2,1,1]=true := by decide +kernel
def node4263 : Tree := (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r2187)) (.bad r2189)))) (.branch 4 2 (.branch 3 4 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 5 .skip (.bad r2571))) (.bad r3454))) (.bad r2403))) (.branch 3 4 (.branch 4 1 (.branch 1 10 .skip (.bad r2569)) (.bad r2184)) (.bad r2186))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r1978)) (.bad r2185)) (.bad r3366))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 1 9 (.branch 3 5 .skip (.bad r2188)) (.bad r2405))) (.bad r1980)) (.bad r2182)) (.bad r3365))) (.bad r2190)) (.bad r2183))
theorem valid4263 : node4263.valid ![1,8,3,3,0,0,0,0] ![1,10,3,6,2,2,1,1]=true := by decide +kernel
def node4264 : Tree := .branch 1 8 node4262 node4263
theorem valid4264 : node4264.valid ![1,7,3,3,0,0,0,0] ![1,10,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4262,valid4263⟩
def node4265 : Tree := (.bad r1979)
theorem valid4265 : node4265.valid ![1,7,3,3,0,0,2,0] ![1,10,3,6,2,2,2,1]=true := by decide +kernel
def node4266 : Tree := .branch 6 2 node4264 node4265
theorem valid4266 : node4266.valid ![1,7,3,3,0,0,0,0] ![1,10,3,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4264,valid4265⟩
def node4267 : Tree := .branch 1 7 node4261 node4266
theorem valid4267 : node4267.valid ![1,6,3,3,0,0,0,0] ![1,10,3,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4261,valid4266⟩
def node4268 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1761)) (.bad r1763)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1365)) (.bad r4115))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1547)) (.bad r1364))) (.bad r1762)) (.bad r3119))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r1768))) (.branch 3 5 (.branch 7 1 .skip (.bad r1550)) (.bad r3122))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1367)) (.bad r1764)) (.bad r4117))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1771)) (.bad r1766)) (.bad r1767)) (.bad r3121))) (.bad r1765)) (.bad r4116)))
theorem valid4268 : node4268.valid ![2,6,3,3,0,0,0,0] ![2,6,3,6,2,2,1,1]=true := by decide +kernel
def node4269 : Tree := (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r2403))) (.bad r3248))) (.branch 4 1 (.branch 7 1 .skip (.bad r1978)) (.bad r4189))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1763)) (.bad r3365))) (.bad r1980)) (.bad r3247))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 1 8 .skip (.bad r2190))) (.branch 1 8 (.branch 3 5 .skip (.bad r1983)) (.bad r3366))) (.branch 1 8 (.branch 3 5 (.branch 6 1 .skip (.bad r1764)) (.bad r3250)) (.bad r4265))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 1 9 .skip (.bad r3454)) (.bad r1767)) (.bad r1982)) (.bad r3251))) (.bad r3249)) (.bad r4190))) (.bad r4188))
theorem valid4269 : node4269.valid ![2,7,3,3,0,0,0,0] ![2,9,3,6,2,2,1,1]=true := by decide +kernel
def node4270 : Tree := .branch 1 7 node4268 node4269
theorem valid4270 : node4270.valid ![2,6,3,3,0,0,0,0] ![2,9,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4268,valid4269⟩
def node4271 : Tree := (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1761)) (.bad r1763)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 2 .skip (.bad r4264))) (.bad r4990))) (.bad r4188))) (.branch 1 8 (.branch 5 2 (.branch 4 1 .skip (.branch 0 5 (.branch 5 1 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r1763)) (.bad r4990))) (.branch 1 7 (.branch 5 1 .skip (.bad r7105)) .skip))) (.bad r6114)) .skip)) (.branch 4 1 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r4115)) (.bad r4891))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1762)) (.bad r4189)) (.bad r6115))) (.bad r3119)) (.bad r4890)))
theorem valid4271 : node4271.valid ![3,6,3,3,0,0,0,0] ![5,8,3,3,2,2,1,1]=true := by decide +kernel
def node4272 : Tree := (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 3 6 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4992)) (.bad r6117)))) (.branch 0 4 (.branch 1 7 (.branch 3 5 .skip (.bad r1768)) (.bad r4190)) (.bad r6116))) (.branch 1 7 (.branch 3 5 (.branch 7 1 .skip (.bad r1550)) (.bad r3122)) (.bad r4991))) (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4265)) (.bad r6270))) (.bad r1367)) (.bad r1764)) (.bad r4117))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 8 .skip (.bad r5084)) (.bad r1766)) (.bad r1767)) (.bad r3121)) (.bad r4892))) (.bad r1765)) (.bad r4116))
theorem valid4272 : node4272.valid ![3,6,3,4,0,0,0,0] ![5,8,3,6,2,2,1,1]=true := by decide +kernel
def node4273 : Tree := .branch 3 4 node4271 node4272
theorem valid4273 : node4273.valid ![3,6,3,3,0,0,0,0] ![5,8,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4271,valid4272⟩
def node4274 : Tree := .skip
theorem valid4274 : node4274.valid ![3,9,3,3,0,0,0,0] ![5,9,3,6,2,2,1,1]=true := by decide +kernel
def node4275 : Tree := .branch 1 9 node4273 node4274
theorem valid4275 : node4275.valid ![3,6,3,3,0,0,0,0] ![5,9,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4273,valid4274⟩
def node4276 : Tree := .branch 0 3 node4270 node4275
theorem valid4276 : node4276.valid ![2,6,3,3,0,0,0,0] ![5,9,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4270,valid4275⟩
def node4277 : Tree := .skip
theorem valid4277 : node4277.valid ![2,10,3,3,0,0,0,0] ![5,10,3,6,2,2,1,1]=true := by decide +kernel
def node4278 : Tree := .branch 1 10 node4276 node4277
theorem valid4278 : node4278.valid ![2,6,3,3,0,0,0,0] ![5,10,3,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4276,valid4277⟩
def node4279 : Tree := (.bad r4114)
theorem valid4279 : node4279.valid ![2,6,3,3,0,0,2,0] ![5,10,3,6,2,2,2,1]=true := by decide +kernel
def node4280 : Tree := .branch 6 2 node4278 node4279
theorem valid4280 : node4280.valid ![2,6,3,3,0,0,0,0] ![5,10,3,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4278,valid4279⟩
def node4281 : Tree := .branch 0 2 node4267 node4280
theorem valid4281 : node4281.valid ![1,6,3,3,0,0,0,0] ![5,10,3,6,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4267,valid4280⟩
def node4282 : Tree := (.bad r3123)
theorem valid4282 : node4282.valid ![1,6,3,7,0,0,0,0] ![5,10,3,7,2,2,2,1]=true := by decide +kernel
def node4283 : Tree := .branch 3 7 node4281 node4282
theorem valid4283 : node4283.valid ![1,6,3,3,0,0,0,0] ![5,10,3,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4281,valid4282⟩
def node4284 : Tree := (.bad r3120)
theorem valid4284 : node4284.valid ![1,6,3,3,3,0,0,0] ![5,10,3,7,3,2,2,1]=true := by decide +kernel
def node4285 : Tree := .branch 4 3 node4283 node4284
theorem valid4285 : node4285.valid ![1,6,3,3,0,0,0,0] ![5,10,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4283,valid4284⟩
def node4286 : Tree := .branch 1 6 node4260 node4285
theorem valid4286 : node4286.valid ![1,5,3,3,0,0,0,0] ![5,10,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4260,valid4285⟩
def node4287 : Tree := (.bad r2877)
theorem valid4287 : node4287.valid ![1,5,3,8,0,0,0,0] ![5,10,3,8,3,2,2,1]=true := by decide +kernel
def node4288 : Tree := .branch 3 8 node4286 node4287
theorem valid4288 : node4288.valid ![1,5,3,3,0,0,0,0] ![5,10,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4286,valid4287⟩
def node4289 : Tree := .branch 0 1 node4249 node4288
theorem valid4289 : node4289.valid ![0,5,3,3,0,0,0,0] ![5,10,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4249,valid4288⟩
def node4290 : Tree := (.bad r1147)
theorem valid4290 : node4290.valid ![0,5,3,3,4,0,0,0] ![5,10,3,8,4,2,2,1]=true := by decide +kernel
def node4291 : Tree := .branch 4 4 node4289 node4290
theorem valid4291 : node4291.valid ![0,5,3,3,0,0,0,0] ![5,10,3,8,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4289,valid4290⟩
def node4292 : Tree := (.bad r930)
theorem valid4292 : node4292.valid ![0,5,3,3,0,0,3,0] ![5,10,3,8,4,2,3,1]=true := by decide +kernel
def node4293 : Tree := .branch 6 3 node4291 node4292
theorem valid4293 : node4293.valid ![0,5,3,3,0,0,0,0] ![5,10,3,8,4,2,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4291,valid4292⟩
def node4294 : Tree := (.bad r1363)
theorem valid4294 : node4294.valid ![0,5,3,3,0,3,0,0] ![5,10,3,8,4,3,3,1]=true := by decide +kernel
def node4295 : Tree := .branch 5 3 node4293 node4294
theorem valid4295 : node4295.valid ![0,5,3,3,0,0,0,0] ![5,10,3,8,4,3,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4293,valid4294⟩
def node4296 : Tree := (.bad r1568)
theorem valid4296 : node4296.valid ![0,5,3,3,0,0,0,2] ![5,10,3,8,4,3,3,2]=true := by decide +kernel
def node4297 : Tree := .branch 7 2 node4295 node4296
theorem valid4297 : node4297.valid ![0,5,3,3,0,0,0,0] ![5,10,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4295,valid4296⟩
def node4298 : Tree := .branch 3 3 node4232 node4297
theorem valid4298 : node4298.valid ![0,5,3,2,0,0,0,0] ![5,10,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4232,valid4297⟩
def node4299 : Tree := .branch 1 5 node4185 node4298
theorem valid4299 : node4299.valid ![0,4,3,2,0,0,0,0] ![5,10,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4185,valid4298⟩
def node4300 : Tree := (.bad r1335)
theorem valid4300 : node4300.valid ![0,4,3,2,5,0,0,0] ![5,10,3,8,5,3,3,2]=true := by decide +kernel
def node4301 : Tree := .branch 4 5 node4299 node4300
theorem valid4301 : node4301.valid ![0,4,3,2,0,0,0,0] ![5,10,3,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4299,valid4300⟩
def node4302 : Tree := (.bad r1140)
theorem valid4302 : node4302.valid ![0,4,3,2,0,4,0,0] ![5,10,3,8,5,4,3,2]=true := by decide +kernel
def node4303 : Tree := .branch 5 4 node4301 node4302
theorem valid4303 : node4303.valid ![0,4,3,2,0,0,0,0] ![5,10,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4301,valid4302⟩
def node4304 : Tree := (.bad r377)
theorem valid4304 : node4304.valid ![0,4,3,2,0,0,0,3] ![5,10,3,8,5,4,3,3]=true := by decide +kernel
def node4305 : Tree := .branch 7 3 node4303 node4304
theorem valid4305 : node4305.valid ![0,4,3,2,0,0,0,0] ![5,10,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4303,valid4304⟩
def node4306 : Tree := .branch 3 2 node4146 node4305
theorem valid4306 : node4306.valid ![0,4,3,1,0,0,0,0] ![5,10,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4146,valid4305⟩
def node4307 : Tree := .branch 1 4 node4067 node4306
theorem valid4307 : node4307.valid ![0,3,3,1,0,0,0,0] ![5,10,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4067,valid4306⟩
def node4308 : Tree := (.bad r924)
theorem valid4308 : node4308.valid ![0,3,3,1,6,0,0,0] ![5,10,3,8,6,4,3,3]=true := by decide +kernel
def node4309 : Tree := .branch 4 6 node4307 node4308
theorem valid4309 : node4309.valid ![0,3,3,1,0,0,0,0] ![5,10,3,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4307,valid4308⟩
def node4310 : Tree := (.bad r369)
theorem valid4310 : node4310.valid ![0,3,3,1,0,5,0,0] ![5,10,3,8,6,5,3,3]=true := by decide +kernel
def node4311 : Tree := .branch 5 5 node4309 node4310
theorem valid4311 : node4311.valid ![0,3,3,1,0,0,0,0] ![5,10,3,8,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4309,valid4310⟩
def node4312 : Tree := (.bad r366)
theorem valid4312 : node4312.valid ![0,3,3,1,0,0,4,0] ![5,10,3,8,6,5,4,3]=true := by decide +kernel
def node4313 : Tree := .branch 6 4 node4311 node4312
theorem valid4313 : node4313.valid ![0,3,3,1,0,0,0,0] ![5,10,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4311,valid4312⟩
def node4314 : Tree := .branch 3 1 node3998 node4313
theorem valid4314 : node4314.valid ![0,3,3,0,0,0,0,0] ![5,10,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3998,valid4313⟩
def node4315 : Tree := .branch 1 3 node3837 node4314
theorem valid4315 : node4315.valid ![0,2,3,0,0,0,0,0] ![5,10,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3837,valid4314⟩
def node4316 : Tree := .branch 1 2 node3726 node4315
theorem valid4316 : node4316.valid ![0,1,3,0,0,0,0,0] ![5,10,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3726,valid4315⟩
def node4317 : Tree := (.bad r738)
theorem valid4317 : node4317.valid ![0,1,3,9,0,0,0,0] ![5,10,3,9,6,5,4,3]=true := by decide +kernel
def node4318 : Tree := .branch 3 9 node4316 node4317
theorem valid4318 : node4318.valid ![0,1,3,0,0,0,0,0] ![5,10,3,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4316,valid4317⟩
def node4319 : Tree := (.bad r738)
theorem valid4319 : node4319.valid ![0,1,3,10,0,0,0,0] ![5,10,3,10,6,5,4,3]=true := by decide +kernel

end
end Profile61

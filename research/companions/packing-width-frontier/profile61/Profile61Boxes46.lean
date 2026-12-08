import Profile61Boxes45
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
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
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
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
def node4140 : Tree := .branch 4 5 node4138 node4139
theorem valid4140 : node4140.valid ![1,5,3,1,0,0,0,0] ![5,10,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4138,valid4139⟩
def node4141 : Tree := .branch 0 1 node4105 node4140
theorem valid4141 : node4141.valid ![0,5,3,1,0,0,0,0] ![5,10,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4105,valid4140⟩
def node4142 : Tree := (.bad r1561)
theorem valid4142 : node4142.valid ![0,5,3,1,0,4,0,0] ![5,10,3,1,5,4,3,2]=true := by decide +kernel
def node4143 : Tree := .branch 5 4 node4141 node4142
theorem valid4143 : node4143.valid ![0,5,3,1,0,0,0,0] ![5,10,3,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4141,valid4142⟩
def node4144 : Tree := (.bad r1560)
theorem valid4144 : node4144.valid ![0,5,3,1,0,0,0,3] ![5,10,3,1,5,4,3,3]=true := by decide +kernel
def node4145 : Tree := .branch 7 3 node4143 node4144
theorem valid4145 : node4145.valid ![0,5,3,1,0,0,0,0] ![5,10,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4143,valid4144⟩
def node4146 : Tree := .branch 1 5 node4090 node4145
theorem valid4146 : node4146.valid ![0,4,3,1,0,0,0,0] ![5,10,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4090,valid4145⟩
def node4147 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1359))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r1360))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r927))) (.branch 5 2 (.branch 7 1 .skip (.bad r381)) (.bad r1141))) (.bad r316)) (.bad r926))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r384)) (.bad r929))) (.bad r1143))) (.bad r382)) (.bad r1142)) (.bad r1361))) (.bad r380)))
theorem valid4147 : node4147.valid ![0,4,3,2,0,0,0,0] ![0,4,3,2,4,3,3,2]=true := by decide +kernel
def node4148 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1359))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r2874))) (.bad r1360))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r927))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r929)) (.bad r1143)) (.bad r2787))) (.bad r1142)) (.bad r1361))) (.bad r2786)) (.bad r2875)))
theorem valid4148 : node4148.valid ![1,4,3,2,0,0,0,0] ![1,4,3,2,4,3,2,2]=true := by decide +kernel
def node4149 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1139))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r2874))) (.bad r1360))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r378)) (.bad r5683))) (.bad r925))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r379)) (.bad r5684))) (.bad r2874))) (.bad r1360))))
theorem valid4149 : node4149.valid ![2,4,3,2,0,0,0,0] ![5,4,3,2,0,3,2,2]=true := by decide +kernel
def node4150 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r927))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r2788))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r929)) (.bad r1143)) (.bad r2787))) (.bad r1142)) (.bad r1361))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381)) (.bad r5686))) (.bad r927))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5689))) (.bad r2788))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1143)) (.bad r2787)) (.bad r4721))) (.bad r1142)) (.bad r1361)))) (.bad r2786)) (.bad r2875))
theorem valid4150 : node4150.valid ![2,4,3,2,1,0,0,0] ![5,4,3,2,4,3,2,2]=true := by decide +kernel
def node4151 : Tree := .branch 4 1 node4149 node4150
theorem valid4151 : node4151.valid ![2,4,3,2,0,0,0,0] ![5,4,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4149,valid4150⟩
def node4152 : Tree := .branch 0 2 node4148 node4151
theorem valid4152 : node4152.valid ![1,4,3,2,0,0,0,0] ![5,4,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4148,valid4151⟩
def node4153 : Tree := (.bad r2873)
theorem valid4153 : node4153.valid ![1,4,3,2,0,0,3,0] ![5,4,3,2,4,3,3,2]=true := by decide +kernel
def node4154 : Tree := .branch 6 3 node4152 node4153
theorem valid4154 : node4154.valid ![1,4,3,2,0,0,0,0] ![5,4,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4152,valid4153⟩
def node4155 : Tree := .branch 0 1 node4147 node4154
theorem valid4155 : node4155.valid ![0,4,3,2,0,0,0,0] ![5,4,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4147,valid4154⟩
def node4156 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r931)) (.bad r1145))) (.bad r1144))) (.branch 7 2 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1364))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r727))) (.branch 5 1 (.branch 6 1 .skip (.bad r934)) (.bad r1339))) (.bad r391)) (.bad r933))) (.branch 4 2 (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r1146)) (.bad r1365))) (.bad r932)))
theorem valid4156 : node4156.valid ![0,4,3,3,0,0,0,0] ![0,4,3,3,3,2,2,2]=true := by decide +kernel
def node4157 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r729))) (.bad r1367))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r937))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r1341))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r731)) (.bad r936)) (.bad r1149))) (.bad r1340))) (.branch 5 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1343))) (.branch 4 1 (.branch 7 1 .skip (.bad r733)) (.bad r1151))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r734)) (.bad r939)) (.bad r1342))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1123))) (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 3 8 (.row 10) (.bad r916))) (.bad r736)) (.bad r1122))) (.bad r940)) (.bad r1152))) (.bad r1121)) (.bad r1150))) (.bad r1148)) (.bad r1366))
theorem valid4157 : node4157.valid ![0,4,3,4,0,0,0,0] ![0,4,3,8,3,2,2,2]=true := by decide +kernel
def node4158 : Tree := .branch 3 4 node4156 node4157
theorem valid4158 : node4158.valid ![0,4,3,3,0,0,0,0] ![0,4,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4156,valid4157⟩
def node4159 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r931)) (.bad r1145))) (.bad r1144))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r933)) (.bad r1339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2791)) (.bad r1365))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r934)) (.bad r1146)) (.bad r1364))) (.bad r932)) (.bad r2790)))
theorem valid4159 : node4159.valid ![1,4,3,3,0,0,0,0] ![1,4,3,3,3,2,2,2]=true := by decide +kernel
def node4160 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r729))) (.bad r1367))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r937))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r1341))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r731)) (.bad r936)) (.bad r1149))) (.bad r1340))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r2876)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1343)) (.bad r1152))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1123)) (.bad r733)) (.bad r1151))) (.branch 6 1 (.branch 7 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r734)) (.bad r1122))) (.bad r941)) (.bad r939)) (.bad r1342))) (.bad r1121)) (.bad r1150))) (.bad r1148)) (.bad r1366))
theorem valid4160 : node4160.valid ![1,4,3,4,0,0,0,0] ![1,4,3,7,3,2,2,2]=true := by decide +kernel
def node4161 : Tree := .branch 3 4 node4159 node4160
theorem valid4161 : node4161.valid ![1,4,3,3,0,0,0,0] ![1,4,3,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4159,valid4160⟩
def node4162 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r931))) (.branch 6 1 (.branch 7 1 .skip (.bad r1145)) (.bad r2789))) (.bad r388)) (.bad r1144))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r933)) (.bad r1339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2791)) (.bad r1365))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r934)) (.bad r1146)) (.bad r1364))) (.bad r932)) (.bad r2790)))
theorem valid4162 : node4162.valid ![2,4,3,3,0,0,0,0] ![2,4,3,3,3,2,2,2]=true := by decide +kernel
def node4163 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r931))) (.branch 6 1 (.branch 7 1 .skip (.bad r1145)) (.bad r2789))) (.bad r388)) (.bad r1144))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1144)) (.bad r2789)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1145)) (.bad r5691))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2789))) (.bad r6911))) (.bad r6910))) (.bad r5690))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1365))) (.branch 4 2 (.branch 7 1 .skip (.bad r1146)) (.bad r4723))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1339)) (.bad r5692))) (.bad r2791)) (.bad r1364))) (.bad r932)) (.bad r2790)) (.bad r4722)))
theorem valid4163 : node4163.valid ![3,4,3,3,0,0,0,0] ![5,4,3,3,3,2,2,2]=true := by decide +kernel
def node4164 : Tree := .branch 0 3 node4162 node4163
theorem valid4164 : node4164.valid ![2,4,3,3,0,0,0,0] ![5,4,3,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4162,valid4163⟩
def node4165 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1149)))) (.branch 5 1 (.branch 4 2 .skip (.bad r937)) (.bad r1367))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r729)) (.bad r936))) (.bad r1341)) (.bad r2792))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1152))) (.branch 3 6 (.branch 7 1 .skip (.bad r733)) (.bad r3944))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r939)) (.bad r1342)) (.bad r3945))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r2876)) (.bad r1343)) (.bad r1151)) (.bad r3942))) (.bad r1150)) (.bad r3943)))
theorem valid4165 : node4165.valid ![2,4,3,4,0,0,0,0] ![2,4,3,7,2,2,1,1]=true := by decide +kernel
def node4166 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r1340)) (.bad r5694))) (.bad r1149))) (.branch 4 1 (.branch 5 1 .skip (.bad r1367)) (.bad r4725))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1341)) (.bad r5695))) (.bad r2792)) (.bad r4724))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 7 .skip (.bad r6912))) (.branch 0 4 (.branch 3 6 .skip (.bad r1152)) (.bad r5697))) (.branch 0 4 (.branch 3 6 (.branch 7 1 .skip (.bad r733)) (.bad r3944)) (.bad r5698))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r939)) (.bad r1342)) (.bad r3945))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r2876)) (.bad r5482))) (.bad r1343)) (.bad r1151)) (.bad r3942))) (.bad r1150)) (.bad r3943)))
theorem valid4166 : node4166.valid ![3,4,3,4,0,0,0,0] ![5,4,3,7,2,2,1,1]=true := by decide +kernel
def node4167 : Tree := .branch 0 3 node4165 node4166
theorem valid4167 : node4167.valid ![2,4,3,4,0,0,0,0] ![5,4,3,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4165,valid4166⟩
def node4168 : Tree := (.bad r3941)
theorem valid4168 : node4168.valid ![2,4,3,4,3,0,0,0] ![5,4,3,7,3,2,1,1]=true := by decide +kernel
def node4169 : Tree := .branch 4 3 node4167 node4168
theorem valid4169 : node4169.valid ![2,4,3,4,0,0,0,0] ![5,4,3,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4167,valid4168⟩
def node4170 : Tree := (.bad r1148)
theorem valid4170 : node4170.valid ![2,4,3,4,0,0,0,2] ![5,4,3,7,3,2,1,2]=true := by decide +kernel
def node4171 : Tree := .branch 7 2 node4169 node4170
theorem valid4171 : node4171.valid ![2,4,3,4,0,0,0,0] ![5,4,3,7,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4169,valid4170⟩
def node4172 : Tree := (.bad r1366)
theorem valid4172 : node4172.valid ![2,4,3,4,0,0,2,0] ![5,4,3,7,3,2,2,2]=true := by decide +kernel
def node4173 : Tree := .branch 6 2 node4171 node4172
theorem valid4173 : node4173.valid ![2,4,3,4,0,0,0,0] ![5,4,3,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4171,valid4172⟩
def node4174 : Tree := .branch 3 4 node4164 node4173
theorem valid4174 : node4174.valid ![2,4,3,3,0,0,0,0] ![5,4,3,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4164,valid4173⟩
def node4175 : Tree := .branch 0 2 node4161 node4174
theorem valid4175 : node4175.valid ![1,4,3,3,0,0,0,0] ![5,4,3,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4161,valid4174⟩
def node4176 : Tree := (.bad r2877)
theorem valid4176 : node4176.valid ![1,4,3,8,0,0,0,0] ![5,4,3,8,3,2,2,2]=true := by decide +kernel
def node4177 : Tree := .branch 3 8 node4175 node4176
theorem valid4177 : node4177.valid ![1,4,3,3,0,0,0,0] ![5,4,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4175,valid4176⟩
def node4178 : Tree := .branch 0 1 node4158 node4177
theorem valid4178 : node4178.valid ![0,4,3,3,0,0,0,0] ![5,4,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4158,valid4177⟩
def node4179 : Tree := (.bad r1147)
theorem valid4179 : node4179.valid ![0,4,3,3,4,0,0,0] ![5,4,3,8,4,2,2,2]=true := by decide +kernel
def node4180 : Tree := .branch 4 4 node4178 node4179
theorem valid4180 : node4180.valid ![0,4,3,3,0,0,0,0] ![5,4,3,8,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4178,valid4179⟩
def node4181 : Tree := (.bad r930)
theorem valid4181 : node4181.valid ![0,4,3,3,0,0,3,0] ![5,4,3,8,4,2,3,2]=true := by decide +kernel
def node4182 : Tree := .branch 6 3 node4180 node4181
theorem valid4182 : node4182.valid ![0,4,3,3,0,0,0,0] ![5,4,3,8,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4180,valid4181⟩
def node4183 : Tree := (.bad r1363)
theorem valid4183 : node4183.valid ![0,4,3,3,0,3,0,0] ![5,4,3,8,4,3,3,2]=true := by decide +kernel
def node4184 : Tree := .branch 5 3 node4182 node4183
theorem valid4184 : node4184.valid ![0,4,3,3,0,0,0,0] ![5,4,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4182,valid4183⟩
def node4185 : Tree := .branch 3 3 node4155 node4184
theorem valid4185 : node4185.valid ![0,4,3,2,0,0,0,0] ![5,4,3,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4155,valid4184⟩
def node4186 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1139))) (.bad r1359))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r925))) (.bad r1566))) (.bad r1360)) (.bad r1565))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1567))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r381))) (.branch 6 1 (.branch 7 1 .skip (.bad r927)) (.bad r1141))) (.bad r316)) (.bad r926))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r929)) (.bad r1143)) (.bad r1545))) (.bad r382)) (.bad r1142)) (.bad r1361))) (.bad r380)) (.bad r1544)))
theorem valid4186 : node4186.valid ![0,5,3,2,0,0,0,0] ![0,5,3,2,4,3,3,2]=true := by decide +kernel
def node4187 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r379))) (.branch 7 1 (.branch 5 3 .skip (.bad r925)) (.bad r1739))) (.bad r1360)) (.bad r1565))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1545))) (.branch 5 1 (.branch 6 1 .skip (.bad r1362)) (.bad r1759))) (.bad r1142)) (.bad r1361))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r927)) (.bad r1143))) (.bad r1546)) (.bad r1567))) (.bad r1544)) (.bad r1740)))
theorem valid4187 : node4187.valid ![0,6,3,2,0,0,0,0] ![0,6,3,2,3,3,2,2]=true := by decide +kernel
def node4188 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r1972))) (.bad r1360)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1759)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1975)) (.bad r1977))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1362)) (.bad r1567)) (.bad r1976))) (.bad r1740)) (.bad r1974)))
theorem valid4188 : node4188.valid ![0,7,3,2,0,0,0,0] ![0,7,3,2,3,2,2,2]=true := by decide +kernel
def node4189 : Tree := (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2399))) (.branch 6 2 (.branch 1 10 .skip (.bad r2565)) (.bad r1565))) (.bad r1972))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2398))) (.branch 1 9 (.branch 6 1 .skip (.bad r1739)) (.bad r2400))) (.bad r1359)) (.bad r1566))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r2401))) (.branch 4 2 (.branch 1 10 .skip (.bad r2567)) (.bad r1977))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r2180))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1975)) (.bad r1976)) (.bad r2181))) (.bad r1974)) (.bad r2179))) (.bad r2178))
theorem valid4189 : node4189.valid ![0,8,3,2,0,0,0,0] ![0,10,3,2,3,2,2,2]=true := by decide +kernel
def node4190 : Tree := .branch 1 8 node4188 node4189
theorem valid4190 : node4190.valid ![0,7,3,2,0,0,0,0] ![0,10,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4188,valid4189⟩
def node4191 : Tree := (.bad r1973)
theorem valid4191 : node4191.valid ![0,7,3,2,0,3,0,0] ![0,10,3,2,3,3,2,2]=true := by decide +kernel
def node4192 : Tree := .branch 5 3 node4190 node4191
theorem valid4192 : node4192.valid ![0,7,3,2,0,0,0,0] ![0,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4190,valid4191⟩
def node4193 : Tree := .branch 1 7 node4187 node4192
theorem valid4193 : node4193.valid ![0,6,3,2,0,0,0,0] ![0,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4187,valid4192⟩
def node4194 : Tree := (.bad r1760)
theorem valid4194 : node4194.valid ![0,6,3,2,4,0,0,0] ![0,10,3,2,4,3,2,2]=true := by decide +kernel
def node4195 : Tree := .branch 4 4 node4193 node4194
theorem valid4195 : node4195.valid ![0,6,3,2,0,0,0,0] ![0,10,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4193,valid4194⟩
def node4196 : Tree := (.bad r1738)
theorem valid4196 : node4196.valid ![0,6,3,2,0,0,3,0] ![0,10,3,2,4,3,3,2]=true := by decide +kernel
def node4197 : Tree := .branch 6 3 node4195 node4196
theorem valid4197 : node4197.valid ![0,6,3,2,0,0,0,0] ![0,10,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4195,valid4196⟩
def node4198 : Tree := .branch 1 6 node4186 node4197
theorem valid4198 : node4198.valid ![0,5,3,2,0,0,0,0] ![0,10,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4186,valid4197⟩
def node4199 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r925))) (.bad r1566))) (.bad r1360)) (.bad r1565))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 6 1 (.branch 5 2 .skip (.bad r927)) (.bad r1567))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r928)) (.bad r1362))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1143)) (.bad r1545)) (.bad r2971))) (.bad r1142)) (.bad r1361))) (.bad r1544)) (.bad r2875)))
theorem valid4199 : node4199.valid ![1,5,3,2,0,0,0,0] ![1,5,3,2,4,3,2,2]=true := by decide +kernel
def node4200 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r379))) (.branch 7 1 (.branch 5 3 .skip (.bad r925)) (.bad r2874))) (.bad r1360)) (.bad r1565))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1545))) (.branch 5 1 (.branch 6 1 .skip (.bad r1362)) (.bad r2971))) (.bad r1142)) (.bad r1361))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r927)) (.bad r1143))) (.bad r1546)) (.bad r1567))) (.bad r1544)) (.bad r2875)))
theorem valid4200 : node4200.valid ![2,5,3,2,0,0,0,0] ![2,5,3,2,3,3,2,2]=true := by decide +kernel
def node4201 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5905))) (.bad r1566))) (.branch 5 2 (.branch 7 1 .skip (.bad r2874)) (.bad r4797))) (.bad r1360)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r2971)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1546)) (.bad r5908))) (.bad r4799))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r1141)) (.bad r1545)) (.bad r5906))) (.bad r1362)) (.bad r1567))) (.bad r1544)) (.bad r2875)) (.bad r4798)))
theorem valid4201 : node4201.valid ![3,5,3,2,0,0,0,0] ![5,5,3,2,3,3,2,2]=true := by decide +kernel
def node4202 : Tree := .branch 0 3 node4200 node4201
theorem valid4202 : node4202.valid ![2,5,3,2,0,0,0,0] ![5,5,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4200,valid4201⟩
def node4203 : Tree := (.bad r4043)
theorem valid4203 : node4203.valid ![2,5,3,2,4,0,0,0] ![5,5,3,2,4,3,2,2]=true := by decide +kernel
def node4204 : Tree := .branch 4 4 node4202 node4203
theorem valid4204 : node4204.valid ![2,5,3,2,0,0,0,0] ![5,5,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4202,valid4203⟩
def node4205 : Tree := .branch 0 2 node4199 node4204
theorem valid4205 : node4205.valid ![1,5,3,2,0,0,0,0] ![5,5,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4199,valid4204⟩
def node4206 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1566))) (.branch 5 2 (.branch 7 1 .skip (.bad r1739)) (.bad r3116))) (.bad r1360)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1759)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1546)) (.bad r3118))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1141)) (.bad r1545))) (.bad r1362)) (.bad r1567))) (.bad r1544)) (.bad r1740)) (.bad r3117)))
theorem valid4206 : node4206.valid ![1,6,3,2,0,0,0,0] ![1,6,3,2,3,3,2,2]=true := by decide +kernel
def node4207 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r1972))) (.bad r1360)) (.bad r1565))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1977))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r3246))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1759)) (.bad r1975)) (.bad r1976))) (.bad r1740)) (.bad r1974)) (.bad r3245)))
theorem valid4207 : node4207.valid ![1,7,3,2,0,0,0,0] ![1,7,3,2,3,2,2,2]=true := by decide +kernel
def node4208 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1972)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1976))) (.branch 5 1 (.branch 6 1 .skip (.bad r2180)) (.bad r2181))) (.bad r1974)) (.bad r2179))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2179)) (.bad r2181)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2180)) (.bad r3452))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2568))) (.branch 4 1 (.branch 6 1 .skip (.bad r2565)) (.bad r3524))) (.bad r2566))) (.bad r2399))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2400))) (.branch 1 9 (.branch 5 1 .skip (.bad r1975)) (.bad r3453))) (.bad r1566)) (.bad r1977)) (.bad r3363))) (.bad r3364)) (.bad r2178))
theorem valid4208 : node4208.valid ![1,8,3,2,0,0,0,0] ![1,10,3,2,3,2,2,2]=true := by decide +kernel
def node4209 : Tree := .branch 1 8 node4207 node4208
theorem valid4209 : node4209.valid ![1,7,3,2,0,0,0,0] ![1,10,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4207,valid4208⟩
def node4210 : Tree := (.bad r1973)
theorem valid4210 : node4210.valid ![1,7,3,2,0,3,0,0] ![1,10,3,2,3,3,2,2]=true := by decide +kernel
def node4211 : Tree := .branch 5 3 node4209 node4210
theorem valid4211 : node4211.valid ![1,7,3,2,0,0,0,0] ![1,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4209,valid4210⟩
def node4212 : Tree := .branch 1 7 node4206 node4211
theorem valid4212 : node4212.valid ![1,6,3,2,0,0,0,0] ![1,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4206,valid4211⟩
def node4213 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r3116))) (.bad r1360)) (.bad r1565))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1361)) (.bad r1759)))) (.branch 4 2 (.branch 5 1 .skip (.bad r3118)) (.bad r4113))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1362)) (.bad r1567)) (.bad r4112))) (.bad r1740)) (.bad r3117)))
theorem valid4213 : node4213.valid ![2,6,3,2,0,0,0,0] ![2,6,3,2,3,2,2,2]=true := by decide +kernel
def node4214 : Tree := (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2399))) (.branch 6 2 (.branch 1 9 .skip (.bad r3452)) (.bad r1565))) (.bad r1972))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3363))) (.branch 1 8 (.branch 6 1 .skip (.bad r1739)) (.bad r4263))) (.bad r1359)) (.bad r1566))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 8 .skip (.bad r3364))) (.branch 4 2 (.branch 1 9 .skip (.bad r3453)) (.bad r1977))) (.branch 4 2 (.branch 7 1 .skip (.bad r1567)) (.bad r3246))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1975)) (.bad r1976)) (.bad r4187))) (.bad r1974)) (.bad r3245))) (.bad r4186))
theorem valid4214 : node4214.valid ![2,7,3,2,0,0,0,0] ![2,9,3,2,3,2,2,2]=true := by decide +kernel
def node4215 : Tree := .branch 1 7 node4213 node4214
theorem valid4215 : node4215.valid ![2,6,3,2,0,0,0,0] ![2,9,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4213,valid4214⟩
def node4216 : Tree := (.branch 0 4 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1139)) (.bad r1359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 1 (.branch 7 1 .skip (.bad r1566)) (.bad r3116))) (.bad r1360)) (.bad r1565))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r1972)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1566)) (.bad r4988))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r4263))) (.branch 5 1 (.branch 7 1 .skip (.bad r3363)) (.bad r5082))) (.bad r4262))) (.bad r4186))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r3116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1566)) (.bad r6112))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1566))) (.branch 7 1 (.branch 5 2 .skip (.bad r1972)) (.bad r4988))) (.bad r6267))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1565)) (.bad r3116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1566)) (.bad r6112))) .skip)) (.bad r6111)) .skip))
theorem valid4216 : node4216.valid ![3,6,3,2,0,0,0,0] ![5,8,3,2,0,2,2,2]=true := by decide +kernel
def node4217 : Tree := (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 7 .skip (.bad r4989))) (.branch 4 2 (.branch 1 8 .skip (.bad r5083)) (.bad r4113))) (.branch 4 2 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1567)) (.bad r4889))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r1759)) (.bad r4187)) (.bad r6113))) (.bad r3118)) (.bad r4112))) (.bad r1740)) (.bad r3117)) (.bad r4888))
theorem valid4217 : node4217.valid ![3,6,3,2,1,0,0,0] ![5,8,3,2,3,2,2,2]=true := by decide +kernel
def node4218 : Tree := .branch 4 1 node4216 node4217
theorem valid4218 : node4218.valid ![3,6,3,2,0,0,0,0] ![5,8,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4216,valid4217⟩
def node4219 : Tree := .skip
theorem valid4219 : node4219.valid ![3,9,3,2,0,0,0,0] ![5,9,3,2,3,2,2,2]=true := by decide +kernel
def node4220 : Tree := .branch 1 9 node4218 node4219
theorem valid4220 : node4220.valid ![3,6,3,2,0,0,0,0] ![5,9,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4218,valid4219⟩
def node4221 : Tree := .branch 0 3 node4215 node4220
theorem valid4221 : node4221.valid ![2,6,3,2,0,0,0,0] ![5,9,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4215,valid4220⟩
def node4222 : Tree := .skip
theorem valid4222 : node4222.valid ![2,10,3,2,0,0,0,0] ![5,10,3,2,3,2,2,2]=true := by decide +kernel
def node4223 : Tree := .branch 1 10 node4221 node4222
theorem valid4223 : node4223.valid ![2,6,3,2,0,0,0,0] ![5,10,3,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4221,valid4222⟩
def node4224 : Tree := (.bad r4111)
theorem valid4224 : node4224.valid ![2,6,3,2,0,3,0,0] ![5,10,3,2,3,3,2,2]=true := by decide +kernel
def node4225 : Tree := .branch 5 3 node4223 node4224
theorem valid4225 : node4225.valid ![2,6,3,2,0,0,0,0] ![5,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4223,valid4224⟩
def node4226 : Tree := .branch 0 2 node4212 node4225
theorem valid4226 : node4226.valid ![1,6,3,2,0,0,0,0] ![5,10,3,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4212,valid4225⟩
def node4227 : Tree := (.bad r1760)
theorem valid4227 : node4227.valid ![1,6,3,2,4,0,0,0] ![5,10,3,2,4,3,2,2]=true := by decide +kernel
def node4228 : Tree := .branch 4 4 node4226 node4227
theorem valid4228 : node4228.valid ![1,6,3,2,0,0,0,0] ![5,10,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4226,valid4227⟩
def node4229 : Tree := .branch 1 6 node4205 node4228
theorem valid4229 : node4229.valid ![1,5,3,2,0,0,0,0] ![5,10,3,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4205,valid4228⟩

end
end Profile61

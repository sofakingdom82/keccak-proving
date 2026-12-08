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
import Profile61Rows24
import Profile61Rows25
import Profile61Rows26
import Profile61Rows3
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows37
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
def node5220 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r1176))) (.bad r475)) (.bad r1175))) (.bad r354)) (.bad r967)))
theorem valid5220 : node5220.valid ![0,3,5,0,0,0,0,0] ![0,3,5,0,0,4,3,3]=true := by decide +kernel
def node5221 : Tree := (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r969))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r1178))) (.bad r970))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1180))) (.branch 4 4 (.branch 5 1 .skip (.bad r762)) (.bad r973))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r972))) (.bad r761))) (.bad r971)) (.bad r1179))) (.bad r759)) (.bad r419)) (.bad r1177))
theorem valid5221 : node5221.valid ![0,3,5,0,1,0,0,0] ![0,3,5,0,5,4,3,3]=true := by decide +kernel
def node5222 : Tree := .branch 4 1 node5220 node5221
theorem valid5222 : node5222.valid ![0,3,5,0,0,0,0,0] ![0,3,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5220,valid5221⟩
def node5223 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1176)) (.bad r2804))) (.bad r475)) (.bad r1175))) (.bad r354)) (.bad r967))) (.branch 7 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r356))) (.branch 5 3 (.branch 7 1 .skip (.bad r968)) (.bad r2804))) (.bad r475)) (.bad r1175))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r5513))) (.bad r1176))) (.branch 5 3 (.branch 7 1 .skip (.bad r968)) (.bad r2804))) (.bad r475)) (.bad r1175)))) (.bad r967))) (.bad r3838)))
theorem valid5223 : node5223.valid ![1,3,5,0,0,0,0,0] ![5,3,5,0,0,4,3,3]=true := by decide +kernel
def node5224 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r2806))) (.bad r970)) (.bad r2805))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r2807))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r973))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r2728))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r762)) (.bad r972)) (.bad r1180))) (.bad r761)) (.bad r2727))) (.bad r971)) (.bad r1179)))
theorem valid5224 : node5224.valid ![1,3,5,0,1,0,0,0] ![1,3,5,0,5,3,2,2]=true := by decide +kernel
def node5225 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r2806))) (.bad r970)) (.bad r2805))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2806))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r478)) (.bad r5514))) (.bad r1178))) (.bad r970)) (.bad r2805))))
theorem valid5225 : node5225.valid ![2,3,5,0,1,0,0,0] ![5,3,5,0,1,3,2,2]=true := by decide +kernel
def node5226 : Tree := (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r2807))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r973))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r2728))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r762)) (.bad r972)) (.bad r1180))) (.bad r761)) (.bad r2727)))
theorem valid5226 : node5226.valid ![2,3,5,0,2,0,0,0] ![2,3,5,0,5,2,2,1]=true := by decide +kernel
def node5227 : Tree := (.branch 4 5 (.branch 7 1 (.branch 0 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r972))) (.branch 5 1 (.branch 6 1 .skip (.bad r2728)) (.bad r1180))) (.bad r761)) (.bad r2727))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r2727)) (.bad r1180)))) (.branch 5 1 (.branch 4 4 .skip (.bad r2728)) (.bad r5518))) (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1180))) (.bad r6793))) (.bad r6792))) (.bad r5516))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r480)) (.bad r762)) (.bad r5517))) (.bad r973)) (.bad r2807))) (.bad r4653))
theorem valid5227 : node5227.valid ![3,3,5,0,2,0,0,0] ![5,3,5,0,5,2,2,1]=true := by decide +kernel
def node5228 : Tree := .branch 0 3 node5226 node5227
theorem valid5228 : node5228.valid ![2,3,5,0,2,0,0,0] ![5,3,5,0,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5226,valid5227⟩
def node5229 : Tree := (.bad r971)
theorem valid5229 : node5229.valid ![2,3,5,0,2,3,0,0] ![5,3,5,0,5,3,2,1]=true := by decide +kernel
def node5230 : Tree := .branch 5 3 node5228 node5229
theorem valid5230 : node5230.valid ![2,3,5,0,2,0,0,0] ![5,3,5,0,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5228,valid5229⟩
def node5231 : Tree := (.bad r1179)
theorem valid5231 : node5231.valid ![2,3,5,0,2,0,0,2] ![5,3,5,0,5,3,2,2]=true := by decide +kernel
def node5232 : Tree := .branch 7 2 node5230 node5231
theorem valid5232 : node5232.valid ![2,3,5,0,2,0,0,0] ![5,3,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5230,valid5231⟩
def node5233 : Tree := .branch 4 2 node5225 node5232
theorem valid5233 : node5233.valid ![2,3,5,0,1,0,0,0] ![5,3,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5225,valid5232⟩
def node5234 : Tree := .branch 0 2 node5224 node5233
theorem valid5234 : node5234.valid ![1,3,5,0,1,0,0,0] ![5,3,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5224,valid5233⟩
def node5235 : Tree := (.bad r759)
theorem valid5235 : node5235.valid ![1,3,5,0,1,4,0,0] ![5,3,5,0,5,4,2,2]=true := by decide +kernel
def node5236 : Tree := .branch 5 4 node5234 node5235
theorem valid5236 : node5236.valid ![1,3,5,0,1,0,0,0] ![5,3,5,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5234,valid5235⟩
def node5237 : Tree := (.bad r419)
theorem valid5237 : node5237.valid ![1,3,5,0,1,0,0,3] ![5,3,5,0,5,4,2,3]=true := by decide +kernel
def node5238 : Tree := .branch 7 3 node5236 node5237
theorem valid5238 : node5238.valid ![1,3,5,0,1,0,0,0] ![5,3,5,0,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5236,valid5237⟩
def node5239 : Tree := (.bad r1177)
theorem valid5239 : node5239.valid ![1,3,5,0,1,0,3,0] ![5,3,5,0,5,4,3,3]=true := by decide +kernel
def node5240 : Tree := .branch 6 3 node5238 node5239
theorem valid5240 : node5240.valid ![1,3,5,0,1,0,0,0] ![5,3,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5238,valid5239⟩
def node5241 : Tree := .branch 4 1 node5223 node5240
theorem valid5241 : node5241.valid ![1,3,5,0,0,0,0,0] ![5,3,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5223,valid5240⟩
def node5242 : Tree := .branch 0 1 node5222 node5241
theorem valid5242 : node5242.valid ![0,3,5,0,0,0,0,0] ![5,3,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5222,valid5241⟩
def node5243 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1181))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r429)) (.bad r1182))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r766))) (.branch 5 2 (.branch 7 1 .skip (.bad r489)) (.bad r976))) (.bad r432)) (.bad r765))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r492)) (.bad r768))) (.bad r978))) (.bad r490)) (.bad r977)) (.bad r1183))) (.bad r488)))
theorem valid5243 : node5243.valid ![0,3,5,1,0,0,0,0] ![0,3,5,1,4,3,3,2]=true := by decide +kernel
def node5244 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1181))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r2809))) (.bad r1182))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r766))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r768)) (.bad r978)) (.bad r2730))) (.bad r977)) (.bad r1183))) (.bad r2729)) (.bad r2810)))
theorem valid5244 : node5244.valid ![1,3,5,1,0,0,0,0] ![1,3,5,1,4,3,2,2]=true := by decide +kernel
def node5245 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r974))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r2809))) (.bad r1182))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r486)) (.bad r5520))) (.bad r764))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r487)) (.bad r5521))) (.bad r2809))) (.bad r1182))))
theorem valid5245 : node5245.valid ![2,3,5,1,0,0,0,0] ![5,3,5,1,0,3,2,2]=true := by decide +kernel
def node5246 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r766))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r2731))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r768)) (.bad r978)) (.bad r2730))) (.bad r977)) (.bad r1183))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489)) (.bad r5523))) (.bad r766))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5526))) (.bad r2731))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r978)) (.bad r2730)) (.bad r4654))) (.bad r977)) (.bad r1183)))) (.bad r2729)) (.bad r2810))
theorem valid5246 : node5246.valid ![2,3,5,1,1,0,0,0] ![5,3,5,1,4,3,2,2]=true := by decide +kernel
def node5247 : Tree := .branch 4 1 node5245 node5246
theorem valid5247 : node5247.valid ![2,3,5,1,0,0,0,0] ![5,3,5,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5245,valid5246⟩
def node5248 : Tree := .branch 0 2 node5244 node5247
theorem valid5248 : node5248.valid ![1,3,5,1,0,0,0,0] ![5,3,5,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5244,valid5247⟩
def node5249 : Tree := (.bad r2808)
theorem valid5249 : node5249.valid ![1,3,5,1,0,0,3,0] ![5,3,5,1,4,3,3,2]=true := by decide +kernel
def node5250 : Tree := .branch 6 3 node5248 node5249
theorem valid5250 : node5250.valid ![1,3,5,1,0,0,0,0] ![5,3,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5248,valid5249⟩
def node5251 : Tree := .branch 0 1 node5243 node5250
theorem valid5251 : node5251.valid ![0,3,5,1,0,0,0,0] ![5,3,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5243,valid5250⟩
def node5252 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r770)) (.bad r980))) (.bad r979))) (.branch 7 2 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1186))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r503))) (.branch 5 1 (.branch 6 1 .skip (.bad r773)) (.bad r1170))) (.bad r501)) (.bad r772))) (.branch 4 2 (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r981)) (.bad r1187))) (.bad r771)))
theorem valid5252 : node5252.valid ![0,3,5,2,0,0,0,0] ![0,3,5,2,3,2,2,2]=true := by decide +kernel
def node5253 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r508))) (.bad r1189))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r1172))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r775)) (.bad r984))) (.bad r1171))) (.branch 5 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1174))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r518)) (.bad r778)) (.bad r1173))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r966))) (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 3 7 (.row 7) (.bad r758))) (.bad r522)) (.bad r965))) (.bad r779)) (.bad r987))) (.bad r964)) (.bad r985))) (.bad r983)) (.bad r1188))
theorem valid5253 : node5253.valid ![0,3,5,3,0,0,0,0] ![0,3,5,7,3,2,2,2]=true := by decide +kernel
def node5254 : Tree := .branch 3 3 node5252 node5253
theorem valid5254 : node5254.valid ![0,3,5,2,0,0,0,0] ![0,3,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5252,valid5253⟩
def node5255 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r770)) (.bad r980))) (.bad r979))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r1170)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2734)) (.bad r1187))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r773)) (.bad r981)) (.bad r1186))) (.bad r771)) (.bad r2733)))
theorem valid5255 : node5255.valid ![1,3,5,2,0,0,0,0] ![1,3,5,2,3,2,2,2]=true := by decide +kernel
def node5256 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r508))) (.bad r1189))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r1172))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r775)) (.bad r984))) (.bad r1171))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 4 2 (.branch 3 6 .skip (.row 21)) (.bad r779)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1174)) (.bad r987))) (.branch 4 1 (.branch 7 1 (.branch 3 6 .skip (.bad r966)) (.bad r515)) (.bad r986))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r518)) (.bad r965))) (.bad r780)) (.bad r778)) (.bad r1173))) (.bad r964)) (.bad r985))) (.bad r983)) (.bad r1188))
theorem valid5256 : node5256.valid ![1,3,5,3,0,0,0,0] ![1,3,5,6,3,2,2,2]=true := by decide +kernel
def node5257 : Tree := .branch 3 3 node5255 node5256
theorem valid5257 : node5257.valid ![1,3,5,2,0,0,0,0] ![1,3,5,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5255,valid5256⟩
def node5258 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r770))) (.branch 6 1 (.branch 7 1 .skip (.bad r980)) (.bad r2732))) (.bad r497)) (.bad r979))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r1170)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2734)) (.bad r1187))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r773)) (.bad r981)) (.bad r1186))) (.bad r771)) (.bad r2733)))
theorem valid5258 : node5258.valid ![2,3,5,2,0,0,0,0] ![2,3,5,2,3,2,2,2]=true := by decide +kernel
def node5259 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r770))) (.branch 6 1 (.branch 7 1 .skip (.bad r980)) (.bad r2732))) (.bad r497)) (.bad r979))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r2732)))) (.branch 6 1 (.branch 5 2 .skip (.bad r980)) (.bad r5528))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2732))) (.bad r6798))) (.bad r6797))) (.bad r5527))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r981)) (.bad r4656))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1170)) (.bad r5529))) (.bad r2734)) (.bad r1186))) (.bad r771)) (.bad r2733)) (.bad r4655)))
theorem valid5259 : node5259.valid ![3,3,5,2,0,0,0,0] ![5,3,5,2,3,2,2,2]=true := by decide +kernel
def node5260 : Tree := .branch 0 3 node5258 node5259
theorem valid5260 : node5260.valid ![2,3,5,2,0,0,0,0] ![5,3,5,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5258,valid5259⟩
def node5261 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r984)))) (.branch 5 1 (.branch 4 2 .skip (.bad r776)) (.bad r1189))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r775))) (.bad r1172)) (.bad r2735))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r3842))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r778)) (.bad r1173)) (.bad r3843))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r3750)) (.bad r1174)) (.bad r986)) (.bad r3840))) (.bad r985)) (.bad r3841)))
theorem valid5261 : node5261.valid ![2,3,5,3,0,0,0,0] ![2,3,5,6,2,2,1,1]=true := by decide +kernel
def node5262 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r1171)) (.bad r5531))) (.bad r984))) (.branch 4 1 (.branch 5 1 .skip (.bad r1189)) (.bad r4658))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1172)) (.bad r5532))) (.bad r2735)) (.bad r4657))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 6 .skip (.bad r6799))) (.branch 0 4 (.branch 3 5 .skip (.bad r987)) (.bad r5534))) (.branch 0 4 (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r3842)) (.bad r5535))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r778)) (.bad r1173)) (.bad r3843))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r3750)) (.bad r5353))) (.bad r1174)) (.bad r986)) (.bad r3840))) (.bad r985)) (.bad r3841)))
theorem valid5262 : node5262.valid ![3,3,5,3,0,0,0,0] ![5,3,5,6,2,2,1,1]=true := by decide +kernel
def node5263 : Tree := .branch 0 3 node5261 node5262
theorem valid5263 : node5263.valid ![2,3,5,3,0,0,0,0] ![5,3,5,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5261,valid5262⟩
def node5264 : Tree := (.bad r3839)
theorem valid5264 : node5264.valid ![2,3,5,3,3,0,0,0] ![5,3,5,6,3,2,1,1]=true := by decide +kernel
def node5265 : Tree := .branch 4 3 node5263 node5264
theorem valid5265 : node5265.valid ![2,3,5,3,0,0,0,0] ![5,3,5,6,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5263,valid5264⟩
def node5266 : Tree := (.bad r983)
theorem valid5266 : node5266.valid ![2,3,5,3,0,0,0,2] ![5,3,5,6,3,2,1,2]=true := by decide +kernel
def node5267 : Tree := .branch 7 2 node5265 node5266
theorem valid5267 : node5267.valid ![2,3,5,3,0,0,0,0] ![5,3,5,6,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5265,valid5266⟩
def node5268 : Tree := (.bad r1188)
theorem valid5268 : node5268.valid ![2,3,5,3,0,0,2,0] ![5,3,5,6,3,2,2,2]=true := by decide +kernel
def node5269 : Tree := .branch 6 2 node5267 node5268
theorem valid5269 : node5269.valid ![2,3,5,3,0,0,0,0] ![5,3,5,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5267,valid5268⟩
def node5270 : Tree := .branch 3 3 node5260 node5269
theorem valid5270 : node5270.valid ![2,3,5,2,0,0,0,0] ![5,3,5,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5260,valid5269⟩
def node5271 : Tree := .branch 0 2 node5257 node5270
theorem valid5271 : node5271.valid ![1,3,5,2,0,0,0,0] ![5,3,5,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5257,valid5270⟩
def node5272 : Tree := (.bad r2811)
theorem valid5272 : node5272.valid ![1,3,5,7,0,0,0,0] ![5,3,5,7,3,2,2,2]=true := by decide +kernel
def node5273 : Tree := .branch 3 7 node5271 node5272
theorem valid5273 : node5273.valid ![1,3,5,2,0,0,0,0] ![5,3,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5271,valid5272⟩
def node5274 : Tree := .branch 0 1 node5254 node5273
theorem valid5274 : node5274.valid ![0,3,5,2,0,0,0,0] ![5,3,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5254,valid5273⟩
def node5275 : Tree := (.bad r982)
theorem valid5275 : node5275.valid ![0,3,5,2,4,0,0,0] ![5,3,5,7,4,2,2,2]=true := by decide +kernel
def node5276 : Tree := .branch 4 4 node5274 node5275
theorem valid5276 : node5276.valid ![0,3,5,2,0,0,0,0] ![5,3,5,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5274,valid5275⟩
def node5277 : Tree := (.bad r769)
theorem valid5277 : node5277.valid ![0,3,5,2,0,0,3,0] ![5,3,5,7,4,2,3,2]=true := by decide +kernel
def node5278 : Tree := .branch 6 3 node5276 node5277
theorem valid5278 : node5278.valid ![0,3,5,2,0,0,0,0] ![5,3,5,7,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5276,valid5277⟩
def node5279 : Tree := (.bad r1185)
theorem valid5279 : node5279.valid ![0,3,5,2,0,3,0,0] ![5,3,5,7,4,3,3,2]=true := by decide +kernel
def node5280 : Tree := .branch 5 3 node5278 node5279
theorem valid5280 : node5280.valid ![0,3,5,2,0,0,0,0] ![5,3,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5278,valid5279⟩
def node5281 : Tree := .branch 3 2 node5251 node5280
theorem valid5281 : node5281.valid ![0,3,5,1,0,0,0,0] ![5,3,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5251,valid5280⟩
def node5282 : Tree := (.bad r1166)
theorem valid5282 : node5282.valid ![0,3,5,1,5,0,0,0] ![5,3,5,7,5,3,3,2]=true := by decide +kernel
def node5283 : Tree := .branch 4 5 node5281 node5282
theorem valid5283 : node5283.valid ![0,3,5,1,0,0,0,0] ![5,3,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5281,valid5282⟩
def node5284 : Tree := (.bad r975)
theorem valid5284 : node5284.valid ![0,3,5,1,0,4,0,0] ![5,3,5,7,5,4,3,2]=true := by decide +kernel
def node5285 : Tree := .branch 5 4 node5283 node5284
theorem valid5285 : node5285.valid ![0,3,5,1,0,0,0,0] ![5,3,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5283,valid5284⟩
def node5286 : Tree := (.bad r485)
theorem valid5286 : node5286.valid ![0,3,5,1,0,0,0,3] ![5,3,5,7,5,4,3,3]=true := by decide +kernel
def node5287 : Tree := .branch 7 3 node5285 node5286
theorem valid5287 : node5287.valid ![0,3,5,1,0,0,0,0] ![5,3,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5285,valid5286⟩
def node5288 : Tree := .branch 3 1 node5242 node5287
theorem valid5288 : node5288.valid ![0,3,5,0,0,0,0,0] ![5,3,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5242,valid5287⟩
def node5289 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r968)) (.bad r1176))) (.bad r1175))) (.bad r967))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1386))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r1178))) (.bad r970))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r760))) (.bad r1388))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r973))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r1373))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r762)) (.bad r972)) (.bad r1180))) (.bad r1372))) (.bad r971)) (.bad r1179)) (.bad r1387))) (.bad r1177)))
theorem valid5289 : node5289.valid ![0,4,5,0,0,0,0,0] ![0,4,5,0,5,3,3,2]=true := by decide +kernel
def node5290 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r968)) (.bad r1176))) (.bad r1175))) (.bad r967)))
theorem valid5290 : node5290.valid ![1,4,5,0,0,0,0,0] ![1,4,5,0,0,3,3,2]=true := by decide +kernel
def node5291 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r968))) (.branch 6 1 (.branch 7 1 .skip (.bad r1176)) (.bad r2804))) (.bad r475)) (.bad r1175))) (.bad r967))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 0 4 (.branch 6 3 .skip (.bad r416)) (.bad r5726))) (.bad r2886)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r968))) (.branch 6 1 (.branch 7 1 .skip (.bad r1176)) (.bad r2804))) (.bad r475)) (.bad r1175))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r2804)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1176)) (.bad r5729))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r2804))) (.bad r6924))) (.bad r6923))) (.bad r5728))) (.bad r967))))
theorem valid5291 : node5291.valid ![2,4,5,0,0,0,0,0] ![5,4,5,0,0,3,3,2]=true := by decide +kernel
def node5292 : Tree := .branch 0 2 node5290 node5291
theorem valid5292 : node5292.valid ![1,4,5,0,0,0,0,0] ![5,4,5,0,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5290,valid5291⟩
def node5293 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r421))) (.branch 5 2 (.branch 7 1 .skip (.bad r1178)) (.bad r1386))) (.bad r970)) (.bad r2805))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r760))) (.bad r1388))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r973))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r1373))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r762)) (.bad r972)) (.bad r1180))) (.bad r1372))) (.bad r971)) (.bad r1179)) (.bad r1387)))
theorem valid5293 : node5293.valid ![1,4,5,0,1,0,0,0] ![1,4,5,0,5,3,2,2]=true := by decide +kernel
def node5294 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2806))) (.branch 5 2 (.branch 7 1 .skip (.bad r1178)) (.bad r1386))) (.bad r970)) (.bad r2805))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1180)))) (.branch 5 1 (.branch 4 4 .skip (.bad r973)) (.bad r1388))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r760)) (.bad r972))) (.bad r1373)) (.bad r2807))) (.bad r971)) (.bad r1179)) (.bad r1387)))
theorem valid5294 : node5294.valid ![2,4,5,0,1,0,0,0] ![2,4,5,0,4,3,2,2]=true := by decide +kernel
def node5295 : Tree := (.branch 5 3 (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1178))) (.branch 6 1 (.branch 7 1 .skip (.bad r2806)) (.bad r1386))) (.bad r970)) (.bad r2805))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2805)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r969)) (.bad r1178))) (.bad r2806))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2805)) (.bad r1386)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2806)) (.bad r6925)))) (.bad r5730))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1372)) (.bad r5731))) (.bad r1180))) (.branch 4 3 (.branch 5 1 .skip (.bad r1388)) (.bad r4736))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1373)) (.bad r5732))) (.bad r2807)) (.bad r4735))) (.bad r1179)) (.bad r1387))) (.bad r4734))
theorem valid5295 : node5295.valid ![3,4,5,0,1,0,0,0] ![5,4,5,0,4,3,2,2]=true := by decide +kernel
def node5296 : Tree := .branch 0 3 node5294 node5295
theorem valid5296 : node5296.valid ![2,4,5,0,1,0,0,0] ![5,4,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5294,valid5295⟩
def node5297 : Tree := (.bad r3955)
theorem valid5297 : node5297.valid ![2,4,5,0,5,0,0,0] ![5,4,5,0,5,3,2,2]=true := by decide +kernel
def node5298 : Tree := .branch 4 5 node5296 node5297
theorem valid5298 : node5298.valid ![2,4,5,0,1,0,0,0] ![5,4,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5296,valid5297⟩
def node5299 : Tree := .branch 0 2 node5293 node5298
theorem valid5299 : node5299.valid ![1,4,5,0,1,0,0,0] ![5,4,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5293,valid5298⟩
def node5300 : Tree := (.bad r1177)
theorem valid5300 : node5300.valid ![1,4,5,0,1,0,3,0] ![5,4,5,0,5,3,3,2]=true := by decide +kernel
def node5301 : Tree := .branch 6 3 node5299 node5300
theorem valid5301 : node5301.valid ![1,4,5,0,1,0,0,0] ![5,4,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5299,valid5300⟩
def node5302 : Tree := .branch 4 1 node5292 node5301
theorem valid5302 : node5302.valid ![1,4,5,0,0,0,0,0] ![5,4,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5292,valid5301⟩
def node5303 : Tree := .branch 0 1 node5289 node5302
theorem valid5303 : node5303.valid ![0,4,5,0,0,0,0,0] ![5,4,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5289,valid5302⟩
def node5304 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1586))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r968))) (.bad r1176))) (.bad r967)) (.bad r1587))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1574))) (.branch 5 2 (.branch 7 1 .skip (.bad r1178)) (.bad r1386))) (.bad r970)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1180)))) (.branch 5 1 (.branch 4 4 .skip (.bad r973)) (.bad r1388))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r760)) (.bad r972))) (.bad r1373)) (.bad r1575))) (.bad r971)) (.bad r1179)) (.bad r1387))) (.bad r1177)))
theorem valid5304 : node5304.valid ![0,5,5,0,0,0,0,0] ![0,5,5,0,4,3,3,2]=true := by decide +kernel
def node5305 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1772))) (.bad r1586))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r968))) (.bad r1176))) (.bad r967)) (.bad r1587))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1178))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r1386))) (.bad r970)) (.bad r1573))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1795))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r1796))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1180)) (.bad r1388)) (.bad r1793))) (.bad r1179)) (.bad r1387)) (.bad r1794))) (.bad r1177)) (.bad r1792)))
theorem valid5305 : node5305.valid ![0,6,5,0,0,0,0,0] ![0,6,5,0,4,3,3,2]=true := by decide +kernel
def node5306 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1176))) (.branch 7 1 (.branch 5 3 .skip (.bad r1572)) (.bad r2008))) (.bad r1587)) (.bad r2009))) (.branch 5 3 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r2008))) (.branch 6 1 (.branch 7 1 .skip (.bad r2010)) (.bad r2214))) (.bad r1587)) (.bad r2009))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2009)) (.bad r2214)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1586)) (.bad r2008))) (.bad r2010))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r2010))) (.branch 7 1 (.branch 5 2 .skip (.bad r2214)) (.bad r2584))) (.bad r2585))) (.bad r2423))) (.bad r2215)))
theorem valid5306 : node5306.valid ![0,7,5,0,0,0,0,0] ![0,10,5,0,0,3,2,2]=true := by decide +kernel
def node5307 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1386)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1574)) (.bad r2012))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1795))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r1796))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1388)) (.bad r1793)) (.bad r2013))) (.bad r1387)) (.bad r1794))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1794)) (.bad r2013)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2587))) (.bad r2426))) (.bad r2424))) (.branch 4 2 (.branch 5 1 .skip (.bad r2217)) (.bad r2219))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1796)) (.bad r2425))) (.bad r2012)) (.bad r2218))) (.bad r2220)) (.bad r2216))) (.bad r1792)) (.bad r2011))
theorem valid5307 : node5307.valid ![0,7,5,0,1,0,0,0] ![0,10,5,0,4,3,2,2]=true := by decide +kernel
def node5308 : Tree := .branch 4 1 node5306 node5307
theorem valid5308 : node5308.valid ![0,7,5,0,0,0,0,0] ![0,10,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5306,valid5307⟩
def node5309 : Tree := (.bad r2007)
theorem valid5309 : node5309.valid ![0,7,5,0,0,0,3,0] ![0,10,5,0,4,3,3,2]=true := by decide +kernel

end
end Profile61

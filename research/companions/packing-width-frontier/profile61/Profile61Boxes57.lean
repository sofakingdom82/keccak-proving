import Profile61Boxes56
import Profile61Rows1
import Profile61Rows17
import Profile61Rows18
import Profile61Rows2
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows32
import Profile61Rows33
import Profile61Rows37
import Profile61Rows5
import Profile61Rows6
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5130 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r516)) (.bad r518)))) (.branch 4 1 (.branch 5 1 .skip (.bad r778)) (.bad r2670))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r517)) (.bad r515)) (.bad r2669))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r523))) (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r2610))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r758)) (.bad r521)) (.bad r522)) (.bad r2609))) (.bad r520)) (.bad r779)))
theorem valid5130 : node5130.valid ![2,1,5,4,0,0,0,0] ![2,1,5,7,2,2,1,1]=true := by decide +kernel
def node5131 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r6354)) (.bad r516))) (.bad r518))) (.branch 4 1 (.branch 5 1 .skip (.bad r778)) (.bad r2670))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6355)) (.bad r517))) (.bad r515)) (.bad r2669))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 (.branch 0 5 .skip (.bad r6356)) (.bad r523))) (.branch 0 4 (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r2610)) (.bad r5221))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r758)) (.bad r5119))) (.bad r521)) (.bad r522)) (.bad r2609))) (.bad r520)) (.bad r779)))
theorem valid5131 : node5131.valid ![3,1,5,4,0,0,0,0] ![5,1,5,7,2,2,1,1]=true := by decide +kernel
def node5132 : Tree := .branch 0 3 node5130 node5131
theorem valid5132 : node5132.valid ![2,1,5,4,0,0,0,0] ![5,1,5,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5130,valid5131⟩
def node5133 : Tree := (.bad r2608)
theorem valid5133 : node5133.valid ![2,1,5,4,3,0,0,0] ![5,1,5,7,3,2,1,1]=true := by decide +kernel
def node5134 : Tree := .branch 4 3 node5132 node5133
theorem valid5134 : node5134.valid ![2,1,5,4,0,0,0,0] ![5,1,5,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5132,valid5133⟩
def node5135 : Tree := (.bad r777)
theorem valid5135 : node5135.valid ![2,1,5,4,0,0,2,0] ![5,1,5,7,3,2,2,1]=true := by decide +kernel
def node5136 : Tree := .branch 6 2 node5134 node5135
theorem valid5136 : node5136.valid ![2,1,5,4,0,0,0,0] ![5,1,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5134,valid5135⟩
def node5137 : Tree := .branch 3 4 node5129 node5136
theorem valid5137 : node5137.valid ![2,1,5,3,0,0,0,0] ![5,1,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5129,valid5136⟩
def node5138 : Tree := (.bad r3664)
theorem valid5138 : node5138.valid ![2,1,5,3,0,0,0,2] ![5,1,5,7,3,2,2,2]=true := by decide +kernel
def node5139 : Tree := .branch 7 2 node5137 node5138
theorem valid5139 : node5139.valid ![2,1,5,3,0,0,0,0] ![5,1,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5137,valid5138⟩
def node5140 : Tree := .branch 0 2 node5128 node5139
theorem valid5140 : node5140.valid ![1,1,5,3,0,0,0,0] ![5,1,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5128,valid5139⟩
def node5141 : Tree := (.bad r513)
theorem valid5141 : node5141.valid ![1,1,5,3,4,0,0,0] ![5,1,5,7,4,2,2,2]=true := by decide +kernel
def node5142 : Tree := .branch 4 4 node5140 node5141
theorem valid5142 : node5142.valid ![1,1,5,3,0,0,0,0] ![5,1,5,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5140,valid5141⟩
def node5143 : Tree := (.bad r774)
theorem valid5143 : node5143.valid ![1,1,5,3,0,3,0,0] ![5,1,5,7,4,3,2,2]=true := by decide +kernel
def node5144 : Tree := .branch 5 3 node5142 node5143
theorem valid5144 : node5144.valid ![1,1,5,3,0,0,0,0] ![5,1,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5142,valid5143⟩
def node5145 : Tree := .branch 3 3 node5125 node5144
theorem valid5145 : node5145.valid ![1,1,5,2,0,0,0,0] ![5,1,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5125,valid5144⟩
def node5146 : Tree := .branch 0 1 node5120 node5145
theorem valid5146 : node5146.valid ![0,1,5,2,0,0,0,0] ![5,1,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5120,valid5145⟩
def node5147 : Tree := (.bad r505)
theorem valid5147 : node5147.valid ![0,1,5,2,5,0,0,0] ![5,1,5,7,5,3,2,2]=true := by decide +kernel
def node5148 : Tree := .branch 4 5 node5146 node5147
theorem valid5148 : node5148.valid ![0,1,5,2,0,0,0,0] ![5,1,5,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5146,valid5147⟩
def node5149 : Tree := (.bad r498)
theorem valid5149 : node5149.valid ![0,1,5,2,0,4,0,0] ![5,1,5,7,5,4,2,2]=true := by decide +kernel
def node5150 : Tree := .branch 5 4 node5148 node5149
theorem valid5150 : node5150.valid ![0,1,5,2,0,0,0,0] ![5,1,5,7,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5148,valid5149⟩
def node5151 : Tree := (.bad r769)
theorem valid5151 : node5151.valid ![0,1,5,2,0,0,3,0] ![5,1,5,7,5,4,3,2]=true := by decide +kernel
def node5152 : Tree := .branch 6 3 node5150 node5151
theorem valid5152 : node5152.valid ![0,1,5,2,0,0,0,0] ![5,1,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5150,valid5151⟩
def node5153 : Tree := .branch 3 2 node5111 node5152
theorem valid5153 : node5153.valid ![0,1,5,1,0,0,0,0] ![5,1,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5111,valid5152⟩
def node5154 : Tree := (.bad r485)
theorem valid5154 : node5154.valid ![0,1,5,1,0,0,0,3] ![5,1,5,7,5,4,3,3]=true := by decide +kernel
def node5155 : Tree := .branch 7 3 node5153 node5154
theorem valid5155 : node5155.valid ![0,1,5,1,0,0,0,0] ![5,1,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5153,valid5154⟩
def node5156 : Tree := .branch 3 1 node5094 node5155
theorem valid5156 : node5156.valid ![0,1,5,0,0,0,0,0] ![5,1,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5094,valid5155⟩
def node5157 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r968))) (.bad r475))) (.bad r354)) (.bad r967)))
theorem valid5157 : node5157.valid ![0,2,5,0,0,0,0,0] ![0,2,5,0,0,4,3,3]=true := by decide +kernel
def node5158 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r969))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r420))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r970))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r482)) (.bad r484)))) (.branch 4 4 (.branch 5 1 .skip (.bad r762)) (.bad r973))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r972))) (.bad r424)) (.bad r761))) (.bad r422)) (.bad r971))) (.bad r759)) (.bad r419))
theorem valid5158 : node5158.valid ![0,2,5,0,1,0,0,0] ![0,2,5,0,5,4,3,3]=true := by decide +kernel
def node5159 : Tree := .branch 4 1 node5157 node5158
theorem valid5159 : node5159.valid ![0,2,5,0,0,0,0,0] ![0,2,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5157,valid5158⟩
def node5160 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r968))) (.bad r475))) (.bad r354)) (.bad r967))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r3744))) (.bad r475)) (.bad r3743))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r3744))) (.branch 7 1 (.branch 5 4 .skip (.bad r418)) (.bad r968))) (.bad r475)) (.bad r3743)))) (.bad r354)) (.bad r967))))
theorem valid5160 : node5160.valid ![1,2,5,0,0,0,0,0] ![5,2,5,0,0,4,3,3]=true := by decide +kernel
def node5161 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r969))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r970))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r2728))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r484)) (.bad r762)) (.bad r972))) (.bad r424)) (.bad r761)) (.bad r2727))) (.bad r422)) (.bad r971)))
theorem valid5161 : node5161.valid ![1,2,5,0,1,0,0,0] ![1,2,5,0,5,3,3,2]=true := by decide +kernel
def node5162 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r969))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r3746))) (.bad r970))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r3746))) (.bad r970))))
theorem valid5162 : node5162.valid ![2,2,5,0,1,0,0,0] ![5,2,5,0,1,3,2,2]=true := by decide +kernel
def node5163 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r2728))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r484)) (.bad r762)) (.bad r972))) (.bad r761)) (.bad r2727))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423)) (.bad r5335))) (.bad r480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r973))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r2728))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r484)) (.bad r5336))) (.bad r762)) (.bad r972))) (.bad r761)) (.bad r2727)))) (.bad r971)) (.bad r3747))
theorem valid5163 : node5163.valid ![2,2,5,0,2,0,0,0] ![5,2,5,0,5,3,2,2]=true := by decide +kernel
def node5164 : Tree := .branch 4 2 node5162 node5163
theorem valid5164 : node5164.valid ![2,2,5,0,1,0,0,0] ![5,2,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5162,valid5163⟩
def node5165 : Tree := (.bad r3745)
theorem valid5165 : node5165.valid ![2,2,5,0,1,0,3,0] ![5,2,5,0,5,3,3,2]=true := by decide +kernel
def node5166 : Tree := .branch 6 3 node5164 node5165
theorem valid5166 : node5166.valid ![2,2,5,0,1,0,0,0] ![5,2,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5164,valid5165⟩
def node5167 : Tree := .branch 0 2 node5161 node5166
theorem valid5167 : node5167.valid ![1,2,5,0,1,0,0,0] ![5,2,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5161,valid5166⟩
def node5168 : Tree := (.bad r759)
theorem valid5168 : node5168.valid ![1,2,5,0,1,4,0,0] ![5,2,5,0,5,4,3,2]=true := by decide +kernel
def node5169 : Tree := .branch 5 4 node5167 node5168
theorem valid5169 : node5169.valid ![1,2,5,0,1,0,0,0] ![5,2,5,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5167,valid5168⟩
def node5170 : Tree := (.bad r419)
theorem valid5170 : node5170.valid ![1,2,5,0,1,0,0,3] ![5,2,5,0,5,4,3,3]=true := by decide +kernel
def node5171 : Tree := .branch 7 3 node5169 node5170
theorem valid5171 : node5171.valid ![1,2,5,0,1,0,0,0] ![5,2,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5169,valid5170⟩
def node5172 : Tree := .branch 4 1 node5160 node5171
theorem valid5172 : node5172.valid ![1,2,5,0,0,0,0,0] ![5,2,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5160,valid5171⟩
def node5173 : Tree := .branch 0 1 node5159 node5172
theorem valid5173 : node5173.valid ![0,2,5,0,0,0,0,0] ![5,2,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5159,valid5172⟩
def node5174 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r766)) (.bad r976))) (.bad r432)) (.bad r765))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r434))) (.bad r978))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r494))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r495))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r436)) (.bad r492)) (.bad r768))) (.bad r493))) (.bad r491)) (.bad r490)) (.bad r977))) (.bad r488)))
theorem valid5174 : node5174.valid ![0,2,5,1,0,0,0,0] ![0,2,5,1,5,3,3,2]=true := by decide +kernel
def node5175 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.bad r429))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r766))) (.bad r765))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r768)))) (.branch 4 3 (.branch 5 1 .skip (.bad r978)) (.bad r2731))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r767)) (.bad r2730))) (.bad r490)) (.bad r977))) (.bad r488)) (.bad r2729)))
theorem valid5175 : node5175.valid ![1,2,5,1,0,0,0,0] ![1,2,5,1,4,3,3,2]=true := by decide +kernel
def node5176 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3748))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r429)) (.bad r3749))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r974))) (.bad r3748))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430)) (.bad r5339))) (.bad r487))) (.bad r429)) (.bad r3749))))
theorem valid5176 : node5176.valid ![2,2,5,1,0,0,0,0] ![5,2,5,1,0,3,3,2]=true := by decide +kernel
def node5177 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r766))) (.bad r765))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r768)))) (.branch 4 3 (.branch 5 1 .skip (.bad r978)) (.bad r2731))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r767)) (.bad r2730))) (.bad r490)) (.bad r977)))
theorem valid5177 : node5177.valid ![2,2,5,1,1,0,0,0] ![2,2,5,1,4,2,2,2]=true := by decide +kernel
def node5178 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r489))) (.branch 6 1 (.branch 7 1 .skip (.bad r766)) (.bad r976))) (.bad r432)) (.bad r765))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r766))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 6 1 (.branch 5 2 .skip (.bad r766)) (.bad r6652)))) (.bad r5340))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r493)) (.bad r5341))) (.bad r768))) (.branch 4 3 (.branch 5 1 .skip (.bad r978)) (.bad r2731))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r495)) (.bad r5342))) (.bad r767)) (.bad r2730))) (.bad r490)) (.bad r977)))
theorem valid5178 : node5178.valid ![3,2,5,1,1,0,0,0] ![5,2,5,1,4,2,2,2]=true := by decide +kernel
def node5179 : Tree := .branch 0 3 node5177 node5178
theorem valid5179 : node5179.valid ![2,2,5,1,1,0,0,0] ![5,2,5,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5177,valid5178⟩
def node5180 : Tree := (.bad r488)
theorem valid5180 : node5180.valid ![2,2,5,1,1,0,3,0] ![5,2,5,1,4,2,3,2]=true := by decide +kernel
def node5181 : Tree := .branch 6 3 node5179 node5180
theorem valid5181 : node5181.valid ![2,2,5,1,1,0,0,0] ![5,2,5,1,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5179,valid5180⟩
def node5182 : Tree := (.bad r2729)
theorem valid5182 : node5182.valid ![2,2,5,1,1,3,0,0] ![5,2,5,1,4,3,3,2]=true := by decide +kernel
def node5183 : Tree := .branch 5 3 node5181 node5182
theorem valid5183 : node5183.valid ![2,2,5,1,1,0,0,0] ![5,2,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5181,valid5182⟩
def node5184 : Tree := .branch 4 1 node5176 node5183
theorem valid5184 : node5184.valid ![2,2,5,1,0,0,0,0] ![5,2,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5176,valid5183⟩
def node5185 : Tree := .branch 0 2 node5175 node5184
theorem valid5185 : node5185.valid ![1,2,5,1,0,0,0,0] ![5,2,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5175,valid5184⟩
def node5186 : Tree := (.bad r2665)
theorem valid5186 : node5186.valid ![1,2,5,1,5,0,0,0] ![5,2,5,1,5,3,3,2]=true := by decide +kernel
def node5187 : Tree := .branch 4 5 node5185 node5186
theorem valid5187 : node5187.valid ![1,2,5,1,0,0,0,0] ![5,2,5,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5185,valid5186⟩
def node5188 : Tree := .branch 0 1 node5174 node5187
theorem valid5188 : node5188.valid ![0,2,5,1,0,0,0,0] ![5,2,5,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5174,valid5187⟩
def node5189 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r439))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r980))) (.bad r497)) (.bad r979))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r501)) (.bad r503)) (.bad r773))) (.bad r772))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r442)) (.bad r502))) (.bad r504)) (.bad r981))) (.bad r500)) (.bad r771)))
theorem valid5189 : node5189.valid ![0,2,5,2,0,0,0,0] ![0,2,5,2,3,3,2,2]=true := by decide +kernel
def node5190 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r507))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r984))) (.branch 4 2 (.branch 5 1 .skip (.bad r511)) (.bad r776))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r509)) (.bad r775))) (.bad r510))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r460))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r459)) (.bad r518))) (.bad r778))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r966))) (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r758)) (.bad r522)) (.bad r965))) (.bad r779)) (.bad r987))) (.bad r964)) (.bad r777)) (.bad r985))) (.bad r774)) (.bad r983))
theorem valid5190 : node5190.valid ![0,2,5,3,0,0,0,0] ![0,2,5,7,3,3,2,2]=true := by decide +kernel
def node5191 : Tree := .branch 3 3 node5189 node5190
theorem valid5191 : node5191.valid ![0,2,5,2,0,0,0,0] ![0,2,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5189,valid5190⟩
def node5192 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r980)) (.bad r2732))) (.bad r497)) (.bad r979))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r772))) (.branch 5 1 (.branch 4 3 .skip (.bad r504)) (.bad r2734))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r499)) (.bad r503))) (.bad r773)) (.bad r981))) (.bad r500)) (.bad r771)) (.bad r2733)))
theorem valid5192 : node5192.valid ![1,2,5,2,0,0,0,0] ![1,2,5,2,3,3,2,2]=true := by decide +kernel
def node5193 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r379))) (.branch 5 2 (.branch 7 1 .skip (.bad r770)) (.bad r2732))) (.bad r497)) (.bad r979))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r2666)))) (.branch 5 1 (.branch 4 3 .skip (.bad r504)) (.bad r2734))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r499)) (.bad r503))) (.bad r773)) (.bad r981))) (.bad r500)) (.bad r771)) (.bad r2733)))
theorem valid5193 : node5193.valid ![2,2,5,2,0,0,0,0] ![2,2,5,2,3,3,2,2]=true := by decide +kernel
def node5194 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5344))) (.bad r980))) (.branch 5 2 (.branch 7 1 .skip (.bad r770)) (.bad r2732))) (.bad r497)) (.bad r979))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r2666)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r504)) (.bad r5347))) (.bad r2734))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r499)) (.bad r503)) (.bad r5345))) (.bad r773)) (.bad r981))) (.bad r500)) (.bad r771)) (.bad r2733)))
theorem valid5194 : node5194.valid ![3,2,5,2,0,0,0,0] ![5,2,5,2,3,3,2,2]=true := by decide +kernel
def node5195 : Tree := .branch 0 3 node5193 node5194
theorem valid5195 : node5195.valid ![2,2,5,2,0,0,0,0] ![5,2,5,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5193,valid5194⟩
def node5196 : Tree := .branch 0 2 node5192 node5195
theorem valid5196 : node5196.valid ![1,2,5,2,0,0,0,0] ![5,2,5,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5192,valid5195⟩
def node5197 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 6 1 (.branch 5 2 .skip (.bad r507)) (.bad r2735))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r775)) (.bad r984))) (.bad r510)) (.bad r2667))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r460))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r518)) (.bad r778)) (.bad r2669))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r966))) (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r758)) (.bad r522)) (.bad r965))) (.bad r779)) (.bad r987))) (.bad r964)) (.bad r777)) (.bad r985)))
theorem valid5197 : node5197.valid ![1,2,5,3,0,0,0,0] ![1,2,5,7,3,2,2,1]=true := by decide +kernel
def node5198 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 6 1 (.branch 5 2 .skip (.bad r507)) (.bad r2735))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r775)) (.bad r984))) (.bad r510)) (.bad r2667))) (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r506)) (.bad r5349))) (.bad r508))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r507)) (.bad r5350))) (.bad r2735))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5219))) (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r775)) (.bad r984))) (.bad r510)) (.bad r2667))))
theorem valid5198 : node5198.valid ![2,2,5,3,0,0,0,0] ![5,2,5,3,3,2,2,1]=true := by decide +kernel
def node5199 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r2670))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r518)) (.bad r778)) (.bad r2669))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r966))) (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r780))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r522)) (.bad r965)) (.bad r3750))) (.bad r779)) (.bad r987))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.branch 3 5 (.branch 0 5 .skip (.bad r6516)) (.bad r779))) (.bad r3750))) (.branch 3 5 (.branch 4 1 .skip (.bad r2670)) (.bad r987))) (.branch 4 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r966)) (.bad r5221))) (.bad r515)) (.bad r986))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 2 (.branch 3 5 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5220))) (.branch 4 1 (.branch 0 5 .skip (.bad r6517)) (.bad r965))) (.bad r518)) (.bad r780)) (.bad r778)) (.bad r2669))) (.bad r4572))) (.bad r964)) (.bad r777)) (.bad r985))
theorem valid5199 : node5199.valid ![2,2,5,4,0,0,0,0] ![5,2,5,7,3,2,2,1]=true := by decide +kernel
def node5200 : Tree := .branch 3 4 node5198 node5199
theorem valid5200 : node5200.valid ![2,2,5,3,0,0,0,0] ![5,2,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5198,valid5199⟩
def node5201 : Tree := .branch 0 2 node5197 node5200
theorem valid5201 : node5201.valid ![1,2,5,3,0,0,0,0] ![5,2,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5197,valid5200⟩
def node5202 : Tree := (.bad r774)
theorem valid5202 : node5202.valid ![1,2,5,3,0,3,0,0] ![5,2,5,7,3,3,2,1]=true := by decide +kernel
def node5203 : Tree := .branch 5 3 node5201 node5202
theorem valid5203 : node5203.valid ![1,2,5,3,0,0,0,0] ![5,2,5,7,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5201,valid5202⟩
def node5204 : Tree := (.bad r983)
theorem valid5204 : node5204.valid ![1,2,5,3,0,0,0,2] ![5,2,5,7,3,3,2,2]=true := by decide +kernel
def node5205 : Tree := .branch 7 2 node5203 node5204
theorem valid5205 : node5205.valid ![1,2,5,3,0,0,0,0] ![5,2,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5203,valid5204⟩
def node5206 : Tree := .branch 3 3 node5196 node5205
theorem valid5206 : node5206.valid ![1,2,5,2,0,0,0,0] ![5,2,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5196,valid5205⟩
def node5207 : Tree := .branch 0 1 node5191 node5206
theorem valid5207 : node5207.valid ![0,2,5,2,0,0,0,0] ![5,2,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5191,valid5206⟩
def node5208 : Tree := (.bad r982)
theorem valid5208 : node5208.valid ![0,2,5,2,4,0,0,0] ![5,2,5,7,4,3,2,2]=true := by decide +kernel
def node5209 : Tree := .branch 4 4 node5207 node5208
theorem valid5209 : node5209.valid ![0,2,5,2,0,0,0,0] ![5,2,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5207,valid5208⟩
def node5210 : Tree := (.bad r505)
theorem valid5210 : node5210.valid ![0,2,5,2,5,0,0,0] ![5,2,5,7,5,3,2,2]=true := by decide +kernel
def node5211 : Tree := .branch 4 5 node5209 node5210
theorem valid5211 : node5211.valid ![0,2,5,2,0,0,0,0] ![5,2,5,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5209,valid5210⟩
def node5212 : Tree := (.bad r769)
theorem valid5212 : node5212.valid ![0,2,5,2,0,0,3,0] ![5,2,5,7,5,3,3,2]=true := by decide +kernel
def node5213 : Tree := .branch 6 3 node5211 node5212
theorem valid5213 : node5213.valid ![0,2,5,2,0,0,0,0] ![5,2,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5211,valid5212⟩
def node5214 : Tree := .branch 3 2 node5188 node5213
theorem valid5214 : node5214.valid ![0,2,5,1,0,0,0,0] ![5,2,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5188,valid5213⟩
def node5215 : Tree := (.bad r975)
theorem valid5215 : node5215.valid ![0,2,5,1,0,4,0,0] ![5,2,5,7,5,4,3,2]=true := by decide +kernel
def node5216 : Tree := .branch 5 4 node5214 node5215
theorem valid5216 : node5216.valid ![0,2,5,1,0,0,0,0] ![5,2,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5214,valid5215⟩
def node5217 : Tree := (.bad r485)
theorem valid5217 : node5217.valid ![0,2,5,1,0,0,0,3] ![5,2,5,7,5,4,3,3]=true := by decide +kernel
def node5218 : Tree := .branch 7 3 node5216 node5217
theorem valid5218 : node5218.valid ![0,2,5,1,0,0,0,0] ![5,2,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5216,valid5217⟩
def node5219 : Tree := .branch 3 1 node5173 node5218
theorem valid5219 : node5219.valid ![0,2,5,0,0,0,0,0] ![5,2,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5173,valid5218⟩

end
end Profile61

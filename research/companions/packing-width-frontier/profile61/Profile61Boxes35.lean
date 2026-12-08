import Profile61Boxes34
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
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
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3150 : Tree := .branch 7 3 node3148 node3149
theorem valid3150 : node3150.valid ![0,6,2,1,1,0,0,0] ![0,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3148,valid3149⟩
def node3151 : Tree := .branch 4 1 node3137 node3150
theorem valid3151 : node3151.valid ![0,6,2,1,0,0,0,0] ![0,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3137,valid3150⟩
def node3152 : Tree := .branch 1 6 node3132 node3151
theorem valid3152 : node3152.valid ![0,5,2,1,0,0,0,0] ![0,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3132,valid3151⟩
def node3153 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r2952))) (.bad r1324)) (.bad r2951))) (.bad r225)) (.bad r1537))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r2952))) (.bad r1324)) (.bad r2951))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2952))) (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 5 4 .skip (.bad r302)) (.bad r5859))) (.bad r1538))) (.bad r1324)) (.bad r2951)))) (.bad r225)) (.bad r1537))))
theorem valid3153 : node3153.valid ![1,5,2,1,0,0,0,0] ![5,5,2,1,0,4,3,3]=true := by decide +kernel
def node3154 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1539))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r2954))) (.bad r1540))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r1102))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1104)) (.bad r1329)) (.bad r2855))) (.bad r1328)) (.bad r1541))) (.bad r2854)) (.bad r2955)))
theorem valid3154 : node3154.valid ![1,5,2,1,1,0,0,0] ![1,5,2,1,5,3,2,2]=true := by decide +kernel
def node3155 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1325))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r2954))) (.bad r1540))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r304)) (.bad r5861))) (.bad r1100))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r305)) (.bad r5862))) (.bad r2954))) (.bad r1540))))
theorem valid3155 : node3155.valid ![2,5,2,1,1,0,0,0] ![5,5,2,1,1,3,2,2]=true := by decide +kernel
def node3156 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r1102))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r2856))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1104)) (.bad r1329)) (.bad r2855))) (.bad r1328)) (.bad r1541))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307)) (.bad r5864))) (.bad r1102))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r5867))) (.bad r2856))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1329)) (.bad r2855)) (.bad r4782))) (.bad r1328)) (.bad r1541)))) (.bad r2854)) (.bad r2955))
theorem valid3156 : node3156.valid ![2,5,2,1,2,0,0,0] ![5,5,2,1,5,3,2,2]=true := by decide +kernel
def node3157 : Tree := .branch 4 2 node3155 node3156
theorem valid3157 : node3157.valid ![2,5,2,1,1,0,0,0] ![5,5,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3155,valid3156⟩
def node3158 : Tree := .branch 0 2 node3154 node3157
theorem valid3158 : node3158.valid ![1,5,2,1,1,0,0,0] ![5,5,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3154,valid3157⟩
def node3159 : Tree := (.bad r1326)
theorem valid3159 : node3159.valid ![1,5,2,1,1,4,0,0] ![5,5,2,1,5,4,2,2]=true := by decide +kernel
def node3160 : Tree := .branch 5 4 node3158 node3159
theorem valid3160 : node3160.valid ![1,5,2,1,1,0,0,0] ![5,5,2,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3158,valid3159⟩
def node3161 : Tree := (.bad r303)
theorem valid3161 : node3161.valid ![1,5,2,1,1,0,0,3] ![5,5,2,1,5,4,2,3]=true := by decide +kernel
def node3162 : Tree := .branch 7 3 node3160 node3161
theorem valid3162 : node3162.valid ![1,5,2,1,1,0,0,0] ![5,5,2,1,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3160,valid3161⟩
def node3163 : Tree := (.bad r2953)
theorem valid3163 : node3163.valid ![1,5,2,1,1,0,3,0] ![5,5,2,1,5,4,3,3]=true := by decide +kernel
def node3164 : Tree := .branch 6 3 node3162 node3163
theorem valid3164 : node3164.valid ![1,5,2,1,1,0,0,0] ![5,5,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3162,valid3163⟩
def node3165 : Tree := .branch 4 1 node3153 node3164
theorem valid3165 : node3165.valid ![1,5,2,1,0,0,0,0] ![5,5,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3153,valid3164⟩
def node3166 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r227))) (.branch 5 3 (.branch 7 1 .skip (.bad r1538)) (.bad r1734))) (.bad r1324)) (.bad r2951))) (.bad r1537)))
theorem valid3166 : node3166.valid ![1,6,2,1,0,0,0,0] ![1,6,2,1,0,4,3,2]=true := by decide +kernel
def node3167 : Tree := (.branch 5 4 (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1538))) (.branch 6 1 (.branch 7 1 .skip (.bad r1923)) (.bad r1734))) (.bad r1324)) (.bad r1922))) (.bad r1537))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 9 .skip (.bad r2365))) (.bad r3345))) (.bad r1946))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2536))) (.branch 6 2 (.branch 1 10 .skip (.bad r2538)) (.bad r1922))) (.bad r1734))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2367))) (.branch 1 9 (.branch 6 1 .skip (.bad r1538)) (.bad r3437))) (.bad r1323)) (.bad r1923))) (.bad r1537)) (.bad r3346)))) (.bad r3221))
theorem valid3167 : node3167.valid ![1,7,2,1,0,0,0,0] ![1,10,2,1,0,4,3,2]=true := by decide +kernel
def node3168 : Tree := .branch 1 7 node3166 node3167
theorem valid3168 : node3168.valid ![1,6,2,1,0,0,0,0] ![1,10,2,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3166,valid3167⟩
def node3169 : Tree := (.branch 6 1 .skip (.branch 0 3 (.branch 1 7 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 1 8 .skip (.bad r3345))) (.branch 1 8 (.branch 7 1 .skip (.bad r300)) (.bad r4246)))) (.bad r1946))) (.branch 1 9 (.branch 0 4 (.branch 1 7 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 8 .skip (.branch 6 3 .skip (.bad r4246))) (.bad r4970))) (.bad r1946))) (.branch 1 8 (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6076))) (.bad r6075)) .skip)) .skip)))
theorem valid3169 : node3169.valid ![2,6,2,1,0,0,0,0] ![5,9,2,1,0,0,3,2]=true := by decide +kernel
def node3170 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2952))) (.branch 5 3 (.branch 7 1 .skip (.bad r1538)) (.bad r1734))) (.bad r1324)) (.bad r2951))) (.branch 5 4 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1538))) (.branch 6 1 (.branch 7 1 .skip (.bad r1923)) (.bad r1734))) (.bad r1324)) (.bad r1922))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1922)) (.bad r1734)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1923)) (.bad r4247))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3437))) (.branch 5 2 (.branch 7 1 .skip (.bad r2367)) (.bad r4324))) (.bad r3436))) (.bad r3346))) (.bad r3221)))
theorem valid3170 : node3170.valid ![2,6,2,1,0,1,0,0] ![2,9,2,1,0,4,2,2]=true := by decide +kernel
def node3171 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1538))) (.branch 6 1 (.branch 7 1 .skip (.bad r2952)) (.bad r1734))) (.bad r1324)) (.bad r2951))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1922)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1323)) (.bad r1538))) (.bad r1923))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1923))) (.branch 7 1 (.branch 5 3 .skip (.bad r1734)) (.bad r4247))) (.bad r5066))) (.bad r4971)))
theorem valid3171 : node3171.valid ![3,6,2,1,0,1,0,0] ![3,8,2,1,0,3,2,2]=true := by decide +kernel
def node3172 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2951)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1323)) (.bad r1538))) (.bad r2952))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1734))) (.bad r6247))) (.bad r6246))) (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2951)) (.bad r1734)))) (.branch 6 1 (.branch 5 3 .skip (.bad r2952)) (.bad r7098))) .skip)) (.bad r6077)) .skip)
theorem valid3172 : node3172.valid ![4,6,2,1,0,1,0,0] ![5,8,2,1,0,3,2,2]=true := by decide +kernel
def node3173 : Tree := .branch 0 4 node3171 node3172
theorem valid3173 : node3173.valid ![3,6,2,1,0,1,0,0] ![5,8,2,1,0,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3171,valid3172⟩
def node3174 : Tree := (.bad r4865)
theorem valid3174 : node3174.valid ![3,6,2,1,0,4,0,0] ![5,8,2,1,0,4,2,2]=true := by decide +kernel
def node3175 : Tree := .branch 5 4 node3173 node3174
theorem valid3175 : node3175.valid ![3,6,2,1,0,1,0,0] ![5,8,2,1,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3173,valid3174⟩
def node3176 : Tree := .skip
theorem valid3176 : node3176.valid ![3,9,2,1,0,1,0,0] ![5,9,2,1,0,4,2,2]=true := by decide +kernel
def node3177 : Tree := .branch 1 9 node3175 node3176
theorem valid3177 : node3177.valid ![3,6,2,1,0,1,0,0] ![5,9,2,1,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3175,valid3176⟩
def node3178 : Tree := .branch 0 3 node3170 node3177
theorem valid3178 : node3178.valid ![2,6,2,1,0,1,0,0] ![5,9,2,1,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3170,valid3177⟩
def node3179 : Tree := (.bad r1537)
theorem valid3179 : node3179.valid ![2,6,2,1,0,1,3,0] ![5,9,2,1,0,4,3,2]=true := by decide +kernel
def node3180 : Tree := .branch 6 3 node3178 node3179
theorem valid3180 : node3180.valid ![2,6,2,1,0,1,0,0] ![5,9,2,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3178,valid3179⟩
def node3181 : Tree := .branch 5 1 node3169 node3180
theorem valid3181 : node3181.valid ![2,6,2,1,0,0,0,0] ![5,9,2,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3169,valid3180⟩
def node3182 : Tree := .skip
theorem valid3182 : node3182.valid ![2,10,2,1,0,0,0,0] ![5,10,2,1,0,4,3,2]=true := by decide +kernel
def node3183 : Tree := .branch 1 10 node3181 node3182
theorem valid3183 : node3183.valid ![2,6,2,1,0,0,0,0] ![5,10,2,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3181,valid3182⟩
def node3184 : Tree := .branch 0 2 node3168 node3183
theorem valid3184 : node3184.valid ![1,6,2,1,0,0,0,0] ![5,10,2,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3168,valid3183⟩
def node3185 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1100))) (.bad r1736))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1102)) (.bad r1737))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1711))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1329)) (.bad r1710)) (.bad r3101))) (.bad r1328)) (.bad r1541))) (.bad r1709)) (.bad r2955)))
theorem valid3185 : node3185.valid ![1,6,2,1,1,0,0,0] ![1,6,2,1,5,3,2,2]=true := by decide +kernel
def node3186 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1736))) (.branch 5 2 (.branch 7 1 .skip (.bad r1925)) (.bad r3222))) (.bad r1540)) (.bad r1735))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1947)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1711)) (.bad r3224))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1327)) (.bad r1710))) (.bad r1542)) (.bad r1737))) (.bad r1709)) (.bad r1926)) (.bad r3223)))
theorem valid3186 : node3186.valid ![1,7,2,1,1,0,0,0] ![1,7,2,1,4,3,2,2]=true := by decide +kernel
def node3187 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1925))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r2137))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r2137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1736)) (.bad r3438))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2541))) (.branch 5 1 (.branch 7 1 .skip (.bad r2539)) (.bad r3513))) (.bad r2540))) (.bad r2368))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r2542))) (.bad r2142))) (.branch 4 3 (.branch 7 1 .skip (.bad r1737)) (.bad r3348))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1947)) (.bad r2371))) (.bad r2140)) (.bad r2141))) (.bad r1926)) (.bad r2139)) (.bad r3347))) (.bad r2138))
theorem valid3187 : node3187.valid ![1,8,2,1,1,0,0,0] ![1,10,2,1,4,3,2,2]=true := by decide +kernel
def node3188 : Tree := .branch 1 8 node3186 node3187
theorem valid3188 : node3188.valid ![1,7,2,1,1,0,0,0] ![1,10,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3186,valid3187⟩
def node3189 : Tree := (.bad r1948)
theorem valid3189 : node3189.valid ![1,7,2,1,5,0,0,0] ![1,10,2,1,5,3,2,2]=true := by decide +kernel
def node3190 : Tree := .branch 4 5 node3188 node3189
theorem valid3190 : node3190.valid ![1,7,2,1,1,0,0,0] ![1,10,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3188,valid3189⟩
def node3191 : Tree := .branch 1 7 node3185 node3190
theorem valid3191 : node3191.valid ![1,6,2,1,1,0,0,0] ![1,10,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3185,valid3190⟩
def node3192 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r305))) (.branch 7 1 (.branch 5 3 .skip (.bad r1100)) (.bad r2954))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1710))) (.branch 5 1 (.branch 6 1 .skip (.bad r1542)) (.bad r3101))) (.bad r1328)) (.bad r1541))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1102)) (.bad r1329))) (.bad r1711)) (.bad r1737))) (.bad r1709)) (.bad r2955)))
theorem valid3192 : node3192.valid ![2,6,2,1,1,0,0,0] ![2,6,2,1,4,3,2,2]=true := by decide +kernel
def node3193 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1925))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r3222))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r2137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1539)) (.bad r1925))) (.bad r1736))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1736))) (.branch 7 1 (.branch 5 2 .skip (.bad r2137)) (.bad r3438))) (.bad r4325))) (.bad r4248))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1947)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 4 .skip (.bad r3439))) (.bad r4249))) (.bad r3347))) (.branch 4 3 (.branch 5 1 .skip (.bad r3224)) (.bad r4170))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 8 (.branch 4 4 .skip (.bad r1542)) (.bad r3348))) (.bad r1737)) (.bad r4169))) (.bad r1926)) (.bad r3223))) (.bad r4168))
theorem valid3193 : node3193.valid ![2,7,2,1,1,0,0,0] ![2,9,2,1,4,3,2,2]=true := by decide +kernel
def node3194 : Tree := .branch 1 7 node3192 node3193
theorem valid3194 : node3194.valid ![2,6,2,1,1,0,0,0] ![2,9,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3192,valid3193⟩
def node3195 : Tree := (.branch 5 1 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r4248)) (.bad r1325))) (.bad r1539))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r1325)) (.bad r7099))) (.bad r1539))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4168)) (.bad r6078))) (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1736))) (.branch 5 2 (.branch 7 1 .skip (.bad r2954)) (.bad r4866))) (.bad r1540)) (.bad r1735)))
theorem valid3195 : node3195.valid ![3,6,2,1,1,0,0,0] ![5,8,2,1,1,3,2,2]=true := by decide +kernel
def node3196 : Tree := (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3347))) (.branch 5 2 (.branch 1 8 .skip (.bad r4249)) (.bad r1541))) (.bad r3101))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 3 .skip (.branch 1 7 (.branch 4 4 .skip (.bad r3101)) (.bad r6250))) (.bad r6080))) .skip)) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r1711)) (.bad r4170)) (.bad r6081))) (.bad r4868))) (.branch 7 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4169)) (.bad r6079))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1710)) (.bad r4973)) (.bad r6082))) (.bad r1327)) (.bad r1542)) (.bad r1737))) (.bad r1709)) (.bad r2955)) (.bad r4867))
theorem valid3196 : node3196.valid ![3,6,2,1,2,0,0,0] ![5,8,2,1,4,3,2,2]=true := by decide +kernel
def node3197 : Tree := .branch 4 2 node3195 node3196
theorem valid3197 : node3197.valid ![3,6,2,1,1,0,0,0] ![5,8,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3195,valid3196⟩
def node3198 : Tree := .skip
theorem valid3198 : node3198.valid ![3,9,2,1,1,0,0,0] ![5,9,2,1,4,3,2,2]=true := by decide +kernel
def node3199 : Tree := .branch 1 9 node3197 node3198
theorem valid3199 : node3199.valid ![3,6,2,1,1,0,0,0] ![5,9,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3197,valid3198⟩
def node3200 : Tree := .branch 0 3 node3194 node3199
theorem valid3200 : node3200.valid ![2,6,2,1,1,0,0,0] ![5,9,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3194,valid3199⟩
def node3201 : Tree := (.bad r4101)
theorem valid3201 : node3201.valid ![2,6,2,1,5,0,0,0] ![5,9,2,1,5,3,2,2]=true := by decide +kernel
def node3202 : Tree := .branch 4 5 node3200 node3201
theorem valid3202 : node3202.valid ![2,6,2,1,1,0,0,0] ![5,9,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3200,valid3201⟩
def node3203 : Tree := .skip
theorem valid3203 : node3203.valid ![2,10,2,1,1,0,0,0] ![5,10,2,1,5,3,2,2]=true := by decide +kernel
def node3204 : Tree := .branch 1 10 node3202 node3203
theorem valid3204 : node3204.valid ![2,6,2,1,1,0,0,0] ![5,10,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3202,valid3203⟩
def node3205 : Tree := .branch 0 2 node3191 node3204
theorem valid3205 : node3205.valid ![1,6,2,1,1,0,0,0] ![5,10,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3191,valid3204⟩
def node3206 : Tree := (.bad r1326)
theorem valid3206 : node3206.valid ![1,6,2,1,1,4,0,0] ![5,10,2,1,5,4,2,2]=true := by decide +kernel
def node3207 : Tree := .branch 5 4 node3205 node3206
theorem valid3207 : node3207.valid ![1,6,2,1,1,0,0,0] ![5,10,2,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3205,valid3206⟩
def node3208 : Tree := (.bad r2953)
theorem valid3208 : node3208.valid ![1,6,2,1,1,0,3,0] ![5,10,2,1,5,4,3,2]=true := by decide +kernel
def node3209 : Tree := .branch 6 3 node3207 node3208
theorem valid3209 : node3209.valid ![1,6,2,1,1,0,0,0] ![5,10,2,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3207,valid3208⟩
def node3210 : Tree := .branch 4 1 node3184 node3209
theorem valid3210 : node3210.valid ![1,6,2,1,0,0,0,0] ![5,10,2,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3184,valid3209⟩
def node3211 : Tree := (.bad r3100)
theorem valid3211 : node3211.valid ![1,6,2,1,0,0,0,3] ![5,10,2,1,5,4,3,3]=true := by decide +kernel
def node3212 : Tree := .branch 7 3 node3210 node3211
theorem valid3212 : node3212.valid ![1,6,2,1,0,0,0,0] ![5,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3210,valid3211⟩
def node3213 : Tree := .branch 1 6 node3165 node3212
theorem valid3213 : node3213.valid ![1,5,2,1,0,0,0,0] ![5,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3165,valid3212⟩
def node3214 : Tree := .branch 0 1 node3152 node3213
theorem valid3214 : node3214.valid ![0,5,2,1,0,0,0,0] ![5,10,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3152,valid3213⟩
def node3215 : Tree := (.bad r1511)
theorem valid3215 : node3215.valid ![0,5,2,1,6,0,0,0] ![5,10,2,1,6,4,3,3]=true := by decide +kernel
def node3216 : Tree := .branch 4 6 node3214 node3215
theorem valid3216 : node3216.valid ![0,5,2,1,0,0,0,0] ![5,10,2,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3214,valid3215⟩
def node3217 : Tree := .branch 1 5 node3129 node3216
theorem valid3217 : node3217.valid ![0,4,2,1,0,0,0,0] ![5,10,2,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3129,valid3216⟩
def node3218 : Tree := (.bad r1322)
theorem valid3218 : node3218.valid ![0,4,2,1,0,0,4,0] ![5,10,2,1,6,4,4,3]=true := by decide +kernel
def node3219 : Tree := .branch 6 4 node3217 node3218
theorem valid3219 : node3219.valid ![0,4,2,1,0,0,0,0] ![5,10,2,1,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3217,valid3218⟩
def node3220 : Tree := .branch 1 4 node3104 node3219
theorem valid3220 : node3220.valid ![0,3,2,1,0,0,0,0] ![5,10,2,1,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3104,valid3219⟩
def node3221 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r1106))) (.bad r239)) (.bad r1105))) (.bad r100)) (.bad r313))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1108))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r243))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r1111))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r900))) (.bad r319)) (.bad r1110))) (.bad r899)) (.bad r1109))) (.bad r317)) (.bad r105)) (.bad r1107)))
theorem valid3221 : node3221.valid ![0,3,2,2,0,0,0,0] ![0,3,2,2,5,4,3,3]=true := by decide +kernel
def node3222 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r1106))) (.bad r239)) (.bad r1105))) (.bad r100)) (.bad r313))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1106)) (.bad r3808))) (.bad r239)) (.bad r1105))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1106))) (.branch 5 3 (.branch 7 1 .skip (.bad r314)) (.bad r3808))) (.bad r239)) (.bad r1105)))) (.bad r100)) (.bad r313))))
theorem valid3222 : node3222.valid ![1,3,2,2,0,0,0,0] ![5,3,2,2,0,4,3,3]=true := by decide +kernel
def node3223 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1108))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r1111))) (.branch 4 4 (.branch 7 1 .skip (.bad r320)) (.bad r2775))) (.bad r319)) (.bad r1110))) (.bad r899)) (.bad r1109)))
theorem valid3223 : node3223.valid ![1,3,2,2,1,0,0,0] ![1,3,2,2,5,3,2,2]=true := by decide +kernel
def node3224 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r3810))) (.bad r316)) (.bad r3809))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3810))) (.branch 7 1 (.branch 5 3 .skip (.bad r242)) (.bad r1108))) (.bad r316)) (.bad r3809))))
theorem valid3224 : node3224.valid ![2,3,2,2,1,0,0,0] ![5,3,2,2,1,3,2,2]=true := by decide +kernel
def node3225 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r3811))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r901))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r1111))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r320)) (.bad r900)) (.bad r2775))) (.bad r319)) (.bad r1110))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r3811))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r5437))) (.bad r901))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r1111))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r320)) (.bad r900)) (.bad r2775))) (.bad r319)) (.bad r1110)))) (.bad r899)) (.bad r1109))
theorem valid3225 : node3225.valid ![2,3,2,2,2,0,0,0] ![5,3,2,2,5,3,2,2]=true := by decide +kernel
def node3226 : Tree := .branch 4 2 node3224 node3225
theorem valid3226 : node3226.valid ![2,3,2,2,1,0,0,0] ![5,3,2,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3224,valid3225⟩
def node3227 : Tree := .branch 0 2 node3223 node3226
theorem valid3227 : node3227.valid ![1,3,2,2,1,0,0,0] ![5,3,2,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3223,valid3226⟩
def node3228 : Tree := (.bad r317)
theorem valid3228 : node3228.valid ![1,3,2,2,1,4,0,0] ![5,3,2,2,5,4,2,2]=true := by decide +kernel
def node3229 : Tree := .branch 5 4 node3227 node3228
theorem valid3229 : node3229.valid ![1,3,2,2,1,0,0,0] ![5,3,2,2,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3227,valid3228⟩
def node3230 : Tree := (.bad r105)
theorem valid3230 : node3230.valid ![1,3,2,2,1,0,0,3] ![5,3,2,2,5,4,2,3]=true := by decide +kernel
def node3231 : Tree := .branch 7 3 node3229 node3230
theorem valid3231 : node3231.valid ![1,3,2,2,1,0,0,0] ![5,3,2,2,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3229,valid3230⟩
def node3232 : Tree := (.bad r1107)
theorem valid3232 : node3232.valid ![1,3,2,2,1,0,3,0] ![5,3,2,2,5,4,3,3]=true := by decide +kernel
def node3233 : Tree := .branch 6 3 node3231 node3232
theorem valid3233 : node3233.valid ![1,3,2,2,1,0,0,0] ![5,3,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3231,valid3232⟩
def node3234 : Tree := .branch 4 1 node3222 node3233
theorem valid3234 : node3234.valid ![1,3,2,2,0,0,0,0] ![5,3,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3222,valid3233⟩
def node3235 : Tree := .branch 0 1 node3221 node3234
theorem valid3235 : node3235.valid ![0,3,2,2,0,0,0,0] ![5,3,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3221,valid3234⟩
def node3236 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1112))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r249))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r1113))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r711)))) (.branch 4 3 (.branch 5 1 .skip (.bad r905)) (.bad r1116))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r1115))) (.bad r253)) (.bad r904))) (.bad r251)) (.bad r1114)))
theorem valid3236 : node3236.valid ![0,3,2,3,0,0,0,0] ![0,3,2,3,4,3,3,2]=true := by decide +kernel
def node3237 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1112))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r1113))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r2777))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r711)) (.bad r905)) (.bad r1115))) (.bad r253)) (.bad r904)) (.bad r2776))) (.bad r251)) (.bad r1114)))
theorem valid3237 : node3237.valid ![1,3,2,3,0,0,0,0] ![1,3,2,3,4,3,3,2]=true := by decide +kernel
def node3238 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1112))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r3813))) (.bad r1113))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r3813))) (.bad r1113))))
theorem valid3238 : node3238.valid ![2,3,2,3,0,0,0,0] ![5,3,2,3,0,3,2,2]=true := by decide +kernel
def node3239 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r2777))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r711)) (.bad r905)) (.bad r1115))) (.bad r904)) (.bad r2776))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252)) (.bad r5440))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1116))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r2777))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r711)) (.bad r5441))) (.bad r905)) (.bad r1115))) (.bad r904)) (.bad r2776)))) (.bad r1114)) (.bad r3814))
theorem valid3239 : node3239.valid ![2,3,2,3,1,0,0,0] ![5,3,2,3,4,3,2,2]=true := by decide +kernel

end
end Profile61

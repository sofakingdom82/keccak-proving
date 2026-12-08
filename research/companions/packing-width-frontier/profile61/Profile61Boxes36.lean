import Profile61Boxes35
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
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3240 : Tree := .branch 4 1 node3238 node3239
theorem valid3240 : node3240.valid ![2,3,2,3,0,0,0,0] ![5,3,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3238,valid3239⟩
def node3241 : Tree := (.bad r3812)
theorem valid3241 : node3241.valid ![2,3,2,3,0,0,3,0] ![5,3,2,3,4,3,3,2]=true := by decide +kernel
def node3242 : Tree := .branch 6 3 node3240 node3241
theorem valid3242 : node3242.valid ![2,3,2,3,0,0,0,0] ![5,3,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3240,valid3241⟩
def node3243 : Tree := .branch 0 2 node3237 node3242
theorem valid3243 : node3243.valid ![1,3,2,3,0,0,0,0] ![5,3,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3237,valid3242⟩
def node3244 : Tree := .branch 0 1 node3236 node3243
theorem valid3244 : node3244.valid ![0,3,2,3,0,0,0,0] ![5,3,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3236,valid3243⟩
def node3245 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r908)) (.bad r1117))) (.bad r259)) (.bad r907))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r261))) (.bad r1119))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r334))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r713))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r263)) (.bad r333)) (.bad r910))) (.bad r712))) (.bad r332)) (.bad r331)) (.bad r1118)))
theorem valid3245 : node3245.valid ![0,3,2,4,0,0,0,0] ![0,3,2,4,4,3,2,2]=true := by decide +kernel
def node3246 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 6 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r337)) (.bad r715)) (.bad r913))) (.bad r912))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r266)) (.bad r338))) (.bad r716)) (.bad r1120))) (.branch 6 2 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r1122))) (.branch 4 1 (.branch 5 1 .skip (.bad r718)) (.bad r915))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r914))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r349))) (.branch 3 8 (.branch 7 1 .skip (.bad r276)) (.bad r1093))) (.branch 3 8 (.branch 5 1 (.branch 7 1 .skip (.bad r347)) (.bad r720)) (.bad r916))) (.bad r346)) (.bad r1092)) (.bad r1123))) (.bad r717))) (.bad r1121)) (.bad r340)) (.bad r714)) (.bad r911))
theorem valid3246 : node3246.valid ![0,3,2,5,0,0,0,0] ![0,3,2,9,4,3,2,2]=true := by decide +kernel
def node3247 : Tree := .branch 3 5 node3245 node3246
theorem valid3247 : node3247.valid ![0,3,2,4,0,0,0,0] ![0,3,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3245,valid3246⟩
def node3248 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r908))) (.bad r907))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r712)) (.bad r910)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1119)) (.bad r2780))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r713)) (.bad r909)) (.bad r2779))) (.bad r331)) (.bad r1118)))
theorem valid3248 : node3248.valid ![1,3,2,4,0,0,0,0] ![1,3,2,4,3,2,2,2]=true := by decide +kernel
def node3249 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r908))) (.bad r907))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r712)) (.bad r910)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1119)) (.bad r2780))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r713)) (.bad r909)) (.bad r2779))) (.bad r331)) (.bad r1118)))
theorem valid3249 : node3249.valid ![2,3,2,4,0,0,0,0] ![2,3,2,4,3,2,2,2]=true := by decide +kernel
def node3250 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r330))) (.branch 6 1 (.branch 7 1 .skip (.bad r908)) (.bad r1117))) (.bad r259)) (.bad r907))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r908))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 6 1 (.branch 5 2 .skip (.bad r908)) (.bad r6752)))) (.bad r5443))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r712)) (.bad r5444))) (.bad r910))) (.branch 4 2 (.branch 5 1 .skip (.bad r1119)) (.bad r2780))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r713)) (.bad r5445))) (.bad r909)) (.bad r2779))) (.bad r331)) (.bad r1118)))
theorem valid3250 : node3250.valid ![3,3,2,4,0,0,0,0] ![5,3,2,4,3,2,2,2]=true := by decide +kernel
def node3251 : Tree := .branch 0 3 node3249 node3250
theorem valid3251 : node3251.valid ![2,3,2,4,0,0,0,0] ![5,3,2,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3249,valid3250⟩
def node3252 : Tree := .branch 0 2 node3248 node3251
theorem valid3252 : node3252.valid ![1,3,2,4,0,0,0,0] ![5,3,2,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3248,valid3251⟩
def node3253 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r912))) (.branch 5 1 (.branch 4 2 .skip (.bad r716)) (.bad r2782))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r715))) (.bad r913)) (.bad r1120))) (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r915))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r2710))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914)) (.bad r1122))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 8 .skip (.bad r1093))) (.branch 3 8 (.branch 5 1 .skip (.bad r720)) (.bad r916))) (.bad r1092)) (.bad r2711)) (.bad r1123))) (.bad r2709)))
theorem valid3253 : node3253.valid ![1,3,2,5,0,0,0,0] ![1,3,2,9,2,2,1,1]=true := by decide +kernel
def node3254 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r912)) (.bad r2708)))) (.branch 5 1 (.branch 4 2 .skip (.bad r716)) (.bad r2782))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r715))) (.bad r913)) (.bad r1120))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1092)) (.bad r916)))) (.branch 3 7 (.branch 4 1 .skip (.bad r915)) (.bad r2711))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r2710)) (.bad r1123))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1093)) (.bad r718)) (.bad r914)) (.bad r1122))) (.bad r2709)))
theorem valid3254 : node3254.valid ![2,3,2,5,0,0,0,0] ![2,3,2,8,2,2,1,1]=true := by decide +kernel
def node3255 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r912)) (.bad r2708)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r716)) (.bad r5449))) (.bad r2782))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r715)) (.bad r5447))) (.bad r913)) (.bad r1120))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r2711))) (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r1123))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914)) (.bad r4641))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r916)) (.bad r5452))) (.bad r915)) (.bad r2710)) (.bad r1122))) (.bad r2709)) (.bad r4640)))
theorem valid3255 : node3255.valid ![3,3,2,5,0,0,0,0] ![5,3,2,8,2,2,1,1]=true := by decide +kernel
def node3256 : Tree := .branch 0 3 node3254 node3255
theorem valid3256 : node3256.valid ![2,3,2,5,0,0,0,0] ![5,3,2,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3254,valid3255⟩
def node3257 : Tree := (.bad r3815)
theorem valid3257 : node3257.valid ![2,3,2,9,0,0,0,0] ![5,3,2,9,2,2,1,1]=true := by decide +kernel
def node3258 : Tree := .branch 3 9 node3256 node3257
theorem valid3258 : node3258.valid ![2,3,2,5,0,0,0,0] ![5,3,2,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3256,valid3257⟩
def node3259 : Tree := .branch 0 2 node3253 node3258
theorem valid3259 : node3259.valid ![1,3,2,5,0,0,0,0] ![5,3,2,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3253,valid3258⟩
def node3260 : Tree := (.bad r1121)
theorem valid3260 : node3260.valid ![1,3,2,5,3,0,0,0] ![5,3,2,9,3,2,1,1]=true := by decide +kernel
def node3261 : Tree := .branch 4 3 node3259 node3260
theorem valid3261 : node3261.valid ![1,3,2,5,0,0,0,0] ![5,3,2,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3259,valid3260⟩
def node3262 : Tree := (.bad r911)
theorem valid3262 : node3262.valid ![1,3,2,5,0,0,0,2] ![5,3,2,9,3,2,1,2]=true := by decide +kernel
def node3263 : Tree := .branch 7 2 node3261 node3262
theorem valid3263 : node3263.valid ![1,3,2,5,0,0,0,0] ![5,3,2,9,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3261,valid3262⟩
def node3264 : Tree := (.bad r2781)
theorem valid3264 : node3264.valid ![1,3,2,5,0,0,2,0] ![5,3,2,9,3,2,2,2]=true := by decide +kernel
def node3265 : Tree := .branch 6 2 node3263 node3264
theorem valid3265 : node3265.valid ![1,3,2,5,0,0,0,0] ![5,3,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3263,valid3264⟩
def node3266 : Tree := .branch 3 5 node3252 node3265
theorem valid3266 : node3266.valid ![1,3,2,4,0,0,0,0] ![5,3,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3252,valid3265⟩
def node3267 : Tree := (.bad r2707)
theorem valid3267 : node3267.valid ![1,3,2,4,4,0,0,0] ![5,3,2,9,4,2,2,2]=true := by decide +kernel
def node3268 : Tree := .branch 4 4 node3266 node3267
theorem valid3268 : node3268.valid ![1,3,2,4,0,0,0,0] ![5,3,2,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3266,valid3267⟩
def node3269 : Tree := (.bad r2778)
theorem valid3269 : node3269.valid ![1,3,2,4,0,3,0,0] ![5,3,2,9,4,3,2,2]=true := by decide +kernel
def node3270 : Tree := .branch 5 3 node3268 node3269
theorem valid3270 : node3270.valid ![1,3,2,4,0,0,0,0] ![5,3,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3268,valid3269⟩
def node3271 : Tree := .branch 0 1 node3247 node3270
theorem valid3271 : node3271.valid ![0,3,2,4,0,0,0,0] ![5,3,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3247,valid3270⟩
def node3272 : Tree := (.bad r329)
theorem valid3272 : node3272.valid ![0,3,2,4,0,0,3,0] ![5,3,2,9,4,3,3,2]=true := by decide +kernel
def node3273 : Tree := .branch 6 3 node3271 node3272
theorem valid3273 : node3273.valid ![0,3,2,4,0,0,0,0] ![5,3,2,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3271,valid3272⟩
def node3274 : Tree := .branch 3 4 node3244 node3273
theorem valid3274 : node3274.valid ![0,3,2,3,0,0,0,0] ![5,3,2,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3244,valid3273⟩
def node3275 : Tree := (.bad r906)
theorem valid3275 : node3275.valid ![0,3,2,3,5,0,0,0] ![5,3,2,9,5,3,3,2]=true := by decide +kernel
def node3276 : Tree := .branch 4 5 node3274 node3275
theorem valid3276 : node3276.valid ![0,3,2,3,0,0,0,0] ![5,3,2,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3274,valid3275⟩
def node3277 : Tree := (.bad r902)
theorem valid3277 : node3277.valid ![0,3,2,3,0,4,0,0] ![5,3,2,9,5,4,3,2]=true := by decide +kernel
def node3278 : Tree := .branch 5 4 node3276 node3277
theorem valid3278 : node3278.valid ![0,3,2,3,0,0,0,0] ![5,3,2,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3276,valid3277⟩
def node3279 : Tree := (.bad r248)
theorem valid3279 : node3279.valid ![0,3,2,3,0,0,0,3] ![5,3,2,9,5,4,3,3]=true := by decide +kernel
def node3280 : Tree := .branch 7 3 node3278 node3279
theorem valid3280 : node3280.valid ![0,3,2,3,0,0,0,0] ![5,3,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3278,valid3279⟩
def node3281 : Tree := .branch 3 3 node3235 node3280
theorem valid3281 : node3281.valid ![0,3,2,2,0,0,0,0] ![5,3,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3235,valid3280⟩
def node3282 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1106)) (.bad r1331))) (.bad r239)) (.bad r1105))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r1333))) (.bad r316)) (.bad r1332))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r319)) (.bad r900)) (.bad r1111))) (.bad r1110))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r244)) (.bad r320))) (.bad r901)) (.bad r1334))) (.bad r899)) (.bad r1109))) (.bad r317)) (.bad r1107)))
theorem valid3282 : node3282.valid ![0,4,2,2,0,0,0,0] ![0,4,2,2,4,4,3,2]=true := by decide +kernel
def node3283 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r1106))) (.bad r1105))) (.bad r313))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1333)) (.bad r2858))) (.bad r316)) (.bad r1332))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r1110))) (.branch 5 1 (.branch 4 4 .skip (.bad r901)) (.bad r2860))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r900))) (.bad r1111)) (.bad r1334))) (.bad r899)) (.bad r1109)) (.bad r2859))) (.bad r1107)))
theorem valid3283 : node3283.valid ![1,4,2,2,0,0,0,0] ![1,4,2,2,4,3,3,2]=true := by decide +kernel
def node3284 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r1106))) (.bad r1105))) (.bad r313))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r99)) (.bad r3932)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r314))) (.branch 6 1 (.branch 7 1 .skip (.bad r1106)) (.bad r1331))) (.bad r239)) (.bad r1105))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r1106))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1106)) (.bad r6890)))) (.bad r5646))) (.bad r313))))
theorem valid3284 : node3284.valid ![2,4,2,2,0,0,0,0] ![5,4,2,2,0,3,3,2]=true := by decide +kernel
def node3285 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 5 2 (.branch 7 1 .skip (.bad r1108)) (.bad r2858))) (.bad r316)) (.bad r1332))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1110)) (.bad r2775)))) (.branch 5 1 (.branch 4 4 .skip (.bad r901)) (.bad r2860))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r900))) (.bad r1111)) (.bad r1334))) (.bad r899)) (.bad r1109)) (.bad r2859)))
theorem valid3285 : node3285.valid ![2,4,2,2,1,0,0,0] ![2,4,2,2,4,3,2,2]=true := by decide +kernel
def node3286 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5647))) (.bad r1333))) (.branch 5 2 (.branch 7 1 .skip (.bad r1108)) (.bad r2858))) (.bad r316)) (.bad r1332))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1110)) (.bad r2775)))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r901)) (.bad r5650))) (.bad r2860))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r900)) (.bad r5648))) (.bad r1111)) (.bad r1334))) (.bad r899)) (.bad r1109)) (.bad r2859)))
theorem valid3286 : node3286.valid ![3,4,2,2,1,0,0,0] ![5,4,2,2,4,3,2,2]=true := by decide +kernel
def node3287 : Tree := .branch 0 3 node3285 node3286
theorem valid3287 : node3287.valid ![2,4,2,2,1,0,0,0] ![5,4,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3285,valid3286⟩
def node3288 : Tree := (.bad r1107)
theorem valid3288 : node3288.valid ![2,4,2,2,1,0,3,0] ![5,4,2,2,4,3,3,2]=true := by decide +kernel
def node3289 : Tree := .branch 6 3 node3287 node3288
theorem valid3289 : node3289.valid ![2,4,2,2,1,0,0,0] ![5,4,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3287,valid3288⟩
def node3290 : Tree := .branch 4 1 node3284 node3289
theorem valid3290 : node3290.valid ![2,4,2,2,0,0,0,0] ![5,4,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3284,valid3289⟩
def node3291 : Tree := .branch 0 2 node3283 node3290
theorem valid3291 : node3291.valid ![1,4,2,2,0,0,0,0] ![5,4,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3283,valid3290⟩
def node3292 : Tree := (.bad r2857)
theorem valid3292 : node3292.valid ![1,4,2,2,0,4,0,0] ![5,4,2,2,4,4,3,2]=true := by decide +kernel
def node3293 : Tree := .branch 5 4 node3291 node3292
theorem valid3293 : node3293.valid ![1,4,2,2,0,0,0,0] ![5,4,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3291,valid3292⟩
def node3294 : Tree := .branch 0 1 node3282 node3293
theorem valid3294 : node3294.valid ![0,4,2,2,0,0,0,0] ![5,4,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3282,valid3293⟩
def node3295 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1106))) (.branch 5 3 (.branch 7 1 .skip (.bad r314)) (.bad r1331))) (.bad r239)) (.bad r1105))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r1108)) (.bad r1333))) (.bad r1332))) (.branch 7 2 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1545))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r900))) (.branch 5 1 (.branch 6 1 .skip (.bad r1111)) (.bad r1517))) (.bad r319)) (.bad r1110))) (.branch 4 3 (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r1334)) (.bad r1546))) (.bad r1109))) (.bad r1544)) (.bad r317)) (.bad r1107)))
theorem valid3295 : node3295.valid ![0,5,2,2,0,0,0,0] ![0,5,2,2,4,4,3,2]=true := by decide +kernel
def node3296 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r314))) (.branch 6 1 (.branch 7 1 .skip (.bad r1106)) (.bad r1331))) (.bad r239)) (.bad r1105)))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r1108))) (.bad r1333))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1110)) (.bad r1517)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1716)) (.bad r1546))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1111)) (.bad r1334)) (.bad r1545))) (.bad r1715))) (.bad r1544)) (.bad r1740)))
theorem valid3296 : node3296.valid ![0,6,2,2,0,0,0,0] ![0,6,2,2,4,3,2,2]=true := by decide +kernel
def node3297 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1543)) (.bad r1927)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1106)) (.bad r1739))) (.bad r1928))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2543)) (.bad r1543))) (.bad r1927))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2372))) (.bad r2144))) (.branch 5 2 (.branch 7 1 .skip (.bad r1739)) (.bad r2145))) (.bad r1928)) (.bad r2143))))
theorem valid3297 : node3297.valid ![0,7,2,2,0,0,0,0] ![0,10,2,2,0,3,2,2]=true := by decide +kernel
def node3298 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r1108))) (.bad r1333))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r1334)) (.bad r1950))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1716)) (.bad r1545)) (.bad r1951))) (.bad r1715)) (.bad r1949))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2374))) (.branch 5 2 (.branch 1 10 .skip (.bad r2545)) (.bad r1949))) (.bad r1951))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1546)) (.bad r2375))) (.bad r2148))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2373))) (.branch 1 9 (.branch 5 1 .skip (.bad r1545)) (.bad r2376))) (.bad r1714)) (.bad r1950)) (.bad r2146))) (.bad r2149)) (.bad r2147))) (.bad r1544)) (.bad r1740))
theorem valid3298 : node3298.valid ![0,7,2,2,1,0,0,0] ![0,10,2,2,4,3,2,2]=true := by decide +kernel
def node3299 : Tree := .branch 4 1 node3297 node3298
theorem valid3299 : node3299.valid ![0,7,2,2,0,0,0,0] ![0,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3297,valid3298⟩
def node3300 : Tree := .branch 1 7 node3296 node3299
theorem valid3300 : node3300.valid ![0,6,2,2,0,0,0,0] ![0,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3296,valid3299⟩
def node3301 : Tree := (.bad r1713)
theorem valid3301 : node3301.valid ![0,6,2,2,0,4,0,0] ![0,10,2,2,4,4,2,2]=true := by decide +kernel
def node3302 : Tree := .branch 5 4 node3300 node3301
theorem valid3302 : node3302.valid ![0,6,2,2,0,0,0,0] ![0,10,2,2,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3300,valid3301⟩
def node3303 : Tree := (.bad r1738)
theorem valid3303 : node3303.valid ![0,6,2,2,0,0,3,0] ![0,10,2,2,4,4,3,2]=true := by decide +kernel
def node3304 : Tree := .branch 6 3 node3302 node3303
theorem valid3304 : node3304.valid ![0,6,2,2,0,0,0,0] ![0,10,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3302,valid3303⟩
def node3305 : Tree := .branch 1 6 node3295 node3304
theorem valid3305 : node3305.valid ![0,5,2,2,0,0,0,0] ![0,10,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3295,valid3304⟩
def node3306 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2956))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r1106))) (.bad r313)) (.bad r2957))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r1108)) (.bad r1333))) (.bad r1332))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1110)) (.bad r1517)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2860)) (.bad r1546))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1111)) (.bad r1334)) (.bad r1545))) (.bad r1109)) (.bad r2859))) (.bad r1107)) (.bad r1544)))
theorem valid3306 : node3306.valid ![1,5,2,2,0,0,0,0] ![1,5,2,2,4,3,3,2]=true := by decide +kernel
def node3307 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2956))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r1106))) (.bad r313)) (.bad r2957))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 6 3 .skip (.bad r5868))) (.bad r2956))) (.bad r1543))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314)) (.bad r5869))) (.bad r1106))) (.bad r313)) (.bad r2957))))
theorem valid3307 : node3307.valid ![2,5,2,2,0,0,0,0] ![5,5,2,2,0,3,3,2]=true := by decide +kernel
def node3308 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1108))) (.branch 6 1 (.branch 7 1 .skip (.bad r1333)) (.bad r2858))) (.bad r316)) (.bad r1332))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1110)) (.bad r1517)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2860)) (.bad r1546))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1111)) (.bad r1334)) (.bad r1545))) (.bad r1109)) (.bad r2859)))
theorem valid3308 : node3308.valid ![2,5,2,2,1,0,0,0] ![2,5,2,2,4,2,2,2]=true := by decide +kernel
def node3309 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1108))) (.branch 6 1 (.branch 7 1 .skip (.bad r1333)) (.bad r2858))) (.bad r316)) (.bad r1332))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r2858)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1333)) (.bad r5873))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2858))) (.bad r7017))) (.bad r7016))) (.bad r5872))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r1334)) (.bad r4784))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1517)) (.bad r5874))) (.bad r2860)) (.bad r1545))) (.bad r1109)) (.bad r2859)) (.bad r4783)))
theorem valid3309 : node3309.valid ![3,5,2,2,1,0,0,0] ![5,5,2,2,4,2,2,2]=true := by decide +kernel
def node3310 : Tree := .branch 0 3 node3308 node3309
theorem valid3310 : node3310.valid ![2,5,2,2,1,0,0,0] ![5,5,2,2,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3308,valid3309⟩
def node3311 : Tree := (.bad r1107)
theorem valid3311 : node3311.valid ![2,5,2,2,1,0,3,0] ![5,5,2,2,4,2,3,2]=true := by decide +kernel
def node3312 : Tree := .branch 6 3 node3310 node3311
theorem valid3312 : node3312.valid ![2,5,2,2,1,0,0,0] ![5,5,2,2,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3310,valid3311⟩
def node3313 : Tree := (.bad r1544)
theorem valid3313 : node3313.valid ![2,5,2,2,1,3,0,0] ![5,5,2,2,4,3,3,2]=true := by decide +kernel
def node3314 : Tree := .branch 5 3 node3312 node3313
theorem valid3314 : node3314.valid ![2,5,2,2,1,0,0,0] ![5,5,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3312,valid3313⟩
def node3315 : Tree := .branch 4 1 node3307 node3314
theorem valid3315 : node3315.valid ![2,5,2,2,0,0,0,0] ![5,5,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3307,valid3314⟩
def node3316 : Tree := .branch 0 2 node3306 node3315
theorem valid3316 : node3316.valid ![1,5,2,2,0,0,0,0] ![5,5,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3306,valid3315⟩
def node3317 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1543))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1106)) (.bad r1739))) (.bad r2957))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r1108))) (.bad r1333))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r1334)) (.bad r3103))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1517)) (.bad r1716)) (.bad r1545))) (.bad r1715)) (.bad r3102))) (.bad r1544)) (.bad r1740)))
theorem valid3317 : node3317.valid ![1,6,2,2,0,0,0,0] ![1,6,2,2,4,3,2,2]=true := by decide +kernel
def node3318 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1543)) (.bad r1927)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1106))) (.branch 7 1 (.branch 5 3 .skip (.bad r1331)) (.bad r1739))) (.bad r1928)) (.bad r3225))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1545))) (.branch 5 1 (.branch 6 1 .skip (.bad r1950)) (.bad r1951))) (.bad r1715)) (.bad r1949))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1333)) (.bad r1716))) (.bad r1546)) (.bad r3227))) (.bad r1544)) (.bad r1740)))
theorem valid3318 : node3318.valid ![1,7,2,2,0,0,0,0] ![1,7,2,2,3,3,2,2]=true := by decide +kernel
def node3319 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1543)) (.bad r1927)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1739))) (.branch 6 1 (.branch 7 1 .skip (.bad r2144)) (.bad r2145))) (.bad r1928)) (.bad r2143))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2143)) (.bad r2145)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1927)) (.bad r1739))) (.bad r2144))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r2144))) (.branch 7 1 (.branch 5 2 .skip (.bad r2145)) (.bad r2544))) (.bad r3515))) (.bad r3440))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1949)) (.bad r1951)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2546))) (.bad r3441))) (.bad r2374))) (.branch 4 2 (.branch 5 1 .skip (.bad r2148)) (.bad r3351))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1950)) (.bad r2376))) (.bad r2146)) (.bad r3350))) (.bad r1740)) (.bad r2147))) (.bad r3349))
theorem valid3319 : node3319.valid ![1,8,2,2,0,0,0,0] ![1,10,2,2,3,3,2,2]=true := by decide +kernel
def node3320 : Tree := .branch 1 8 node3318 node3319
theorem valid3320 : node3320.valid ![1,7,2,2,0,0,0,0] ![1,10,2,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3318,valid3319⟩
def node3321 : Tree := (.bad r3228)
theorem valid3321 : node3321.valid ![1,7,2,2,4,0,0,0] ![1,10,2,2,4,3,2,2]=true := by decide +kernel
def node3322 : Tree := .branch 4 4 node3320 node3321
theorem valid3322 : node3322.valid ![1,7,2,2,0,0,0,0] ![1,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3320,valid3321⟩
def node3323 : Tree := .branch 1 7 node3317 node3322
theorem valid3323 : node3323.valid ![1,6,2,2,0,0,0,0] ![1,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3317,valid3322⟩
def node3324 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1543)) (.bad r2956)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1105)) (.bad r1331)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1106)) (.bad r1739))) (.bad r2957))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3440)) (.bad r1543))) (.bad r1927))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r3349))) (.bad r3226))) (.branch 5 2 (.branch 7 1 .skip (.bad r1739)) (.bad r4171))) (.bad r1928)) (.bad r3225)))) (.branch 1 9 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1543))) (.bad r2956))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 7 .skip (.bad r4974))) (.bad r4870))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r1331)) (.bad r4171)) (.bad r6083))) (.bad r1739))) (.bad r2957)) (.bad r4869))) .skip))
theorem valid3324 : node3324.valid ![2,6,2,2,0,0,0,0] ![5,9,2,2,0,3,2,2]=true := by decide +kernel
def node3325 : Tree := (.branch 1 7 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r1108))) (.bad r1333))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1546))) (.branch 4 3 (.branch 7 1 .skip (.bad r1334)) (.bad r3103))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1716)) (.bad r1545)) (.bad r4102))) (.bad r1715)) (.bad r3102))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r2374))) (.branch 5 2 (.branch 1 9 .skip (.bad r3441)) (.bad r1949))) (.bad r1951))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r1546)) (.bad r3351))) (.bad r4173))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3350))) (.branch 1 8 (.branch 5 1 .skip (.bad r1545)) (.bad r4251))) (.bad r1714)) (.bad r1950)) (.bad r3227))) (.bad r3228)) (.bad r4172)))
theorem valid3325 : node3325.valid ![2,6,2,2,1,0,0,0] ![2,9,2,2,4,2,2,1]=true := by decide +kernel
def node3326 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1332)) (.bad r1714)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1545))) (.branch 5 1 (.branch 6 1 .skip (.bad r3103)) (.bad r4102))) (.bad r1715)) (.bad r3102))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1949)) (.bad r1951)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1950)) (.bad r4975))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r4251))) (.branch 4 2 (.branch 6 1 .skip (.bad r3350)) (.bad r5071))) (.bad r4250))) (.bad r4172))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r3102)) (.bad r4102)))) (.branch 5 1 (.branch 4 3 .skip (.bad r3103)) (.bad r6087))) (.branch 5 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r1950))) (.branch 6 1 (.branch 4 3 .skip (.bad r1951)) (.bad r4975))) (.bad r6252))) (.branch 1 7 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r3102)) (.bad r4102)))) (.branch 5 1 (.branch 4 3 .skip (.bad r3103)) (.bad r6087))) .skip)) (.bad r6085)) .skip))
theorem valid3326 : node3326.valid ![3,6,2,2,1,0,0,0] ![5,8,2,2,3,2,2,0]=true := by decide +kernel
def node3327 : Tree := (.branch 6 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4173)) (.bad r6086))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1716)) (.bad r4976)) (.bad r6088))) (.bad r1333)) (.bad r1546)) (.bad r4871))
theorem valid3327 : node3327.valid ![3,6,2,2,1,0,0,1] ![5,8,2,2,3,2,2,1]=true := by decide +kernel
def node3328 : Tree := .branch 7 1 node3326 node3327
theorem valid3328 : node3328.valid ![3,6,2,2,1,0,0,0] ![5,8,2,2,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3326,valid3327⟩
def node3329 : Tree := (.bad r4872)
theorem valid3329 : node3329.valid ![3,6,2,2,4,0,0,0] ![5,8,2,2,4,2,2,1]=true := by decide +kernel

end
end Profile61

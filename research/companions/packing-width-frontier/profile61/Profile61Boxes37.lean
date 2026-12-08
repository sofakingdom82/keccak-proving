import Profile61Boxes36
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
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
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3330 : Tree := .branch 4 4 node3328 node3329
theorem valid3330 : node3330.valid ![3,6,2,2,1,0,0,0] ![5,8,2,2,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3328,valid3329⟩
def node3331 : Tree := .skip
theorem valid3331 : node3331.valid ![3,9,2,2,1,0,0,0] ![5,9,2,2,4,2,2,1]=true := by decide +kernel
def node3332 : Tree := .branch 1 9 node3330 node3331
theorem valid3332 : node3332.valid ![3,6,2,2,1,0,0,0] ![5,9,2,2,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3330,valid3331⟩
def node3333 : Tree := .branch 0 3 node3325 node3332
theorem valid3333 : node3333.valid ![2,6,2,2,1,0,0,0] ![5,9,2,2,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3325,valid3332⟩
def node3334 : Tree := (.bad r1544)
theorem valid3334 : node3334.valid ![2,6,2,2,1,3,0,0] ![5,9,2,2,4,3,2,1]=true := by decide +kernel
def node3335 : Tree := .branch 5 3 node3333 node3334
theorem valid3335 : node3335.valid ![2,6,2,2,1,0,0,0] ![5,9,2,2,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3333,valid3334⟩
def node3336 : Tree := (.bad r1740)
theorem valid3336 : node3336.valid ![2,6,2,2,1,0,0,2] ![5,9,2,2,4,3,2,2]=true := by decide +kernel
def node3337 : Tree := .branch 7 2 node3335 node3336
theorem valid3337 : node3337.valid ![2,6,2,2,1,0,0,0] ![5,9,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3335,valid3336⟩
def node3338 : Tree := .branch 4 1 node3324 node3337
theorem valid3338 : node3338.valid ![2,6,2,2,0,0,0,0] ![5,9,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3324,valid3337⟩
def node3339 : Tree := .skip
theorem valid3339 : node3339.valid ![2,10,2,2,0,0,0,0] ![5,10,2,2,4,3,2,2]=true := by decide +kernel
def node3340 : Tree := .branch 1 10 node3338 node3339
theorem valid3340 : node3340.valid ![2,6,2,2,0,0,0,0] ![5,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3338,valid3339⟩
def node3341 : Tree := .branch 0 2 node3323 node3340
theorem valid3341 : node3341.valid ![1,6,2,2,0,0,0,0] ![5,10,2,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3323,valid3340⟩
def node3342 : Tree := (.bad r1738)
theorem valid3342 : node3342.valid ![1,6,2,2,0,0,3,0] ![5,10,2,2,4,3,3,2]=true := by decide +kernel
def node3343 : Tree := .branch 6 3 node3341 node3342
theorem valid3343 : node3343.valid ![1,6,2,2,0,0,0,0] ![5,10,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3341,valid3342⟩
def node3344 : Tree := .branch 1 6 node3316 node3343
theorem valid3344 : node3344.valid ![1,5,2,2,0,0,0,0] ![5,10,2,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3316,valid3343⟩
def node3345 : Tree := (.bad r2857)
theorem valid3345 : node3345.valid ![1,5,2,2,0,4,0,0] ![5,10,2,2,4,4,3,2]=true := by decide +kernel
def node3346 : Tree := .branch 5 4 node3344 node3345
theorem valid3346 : node3346.valid ![1,5,2,2,0,0,0,0] ![5,10,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3344,valid3345⟩
def node3347 : Tree := .branch 0 1 node3305 node3346
theorem valid3347 : node3347.valid ![0,5,2,2,0,0,0,0] ![5,10,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3305,valid3346⟩
def node3348 : Tree := .branch 1 5 node3294 node3347
theorem valid3348 : node3348.valid ![0,4,2,2,0,0,0,0] ![5,10,2,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3294,valid3347⟩
def node3349 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1112))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r1337))) (.bad r1113))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1339))) (.branch 4 3 (.branch 5 1 .skip (.bad r905)) (.bad r1116))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r1115))) (.bad r904))) (.bad r1114)) (.bad r1338)))
theorem valid3349 : node3349.valid ![0,4,2,3,0,0,0,0] ![0,4,2,3,4,3,2,2]=true := by decide +kernel
def node3350 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r2862))) (.bad r1113)) (.bad r2861))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r2863))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1116))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r2777))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r905)) (.bad r1115)) (.bad r1339))) (.bad r904)) (.bad r2776))) (.bad r1114)) (.bad r1338)))
theorem valid3350 : node3350.valid ![1,4,2,3,0,0,0,0] ![1,4,2,3,4,3,2,2]=true := by decide +kernel
def node3351 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r2862))) (.bad r1113)) (.bad r2861))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2862))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r323)) (.bad r5652))) (.bad r1337))) (.bad r1113)) (.bad r2861))))
theorem valid3351 : node3351.valid ![2,4,2,3,0,0,0,0] ![5,4,2,3,0,3,2,2]=true := by decide +kernel
def node3352 : Tree := (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r2863))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1116))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r2777))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r905)) (.bad r1115)) (.bad r1339))) (.bad r904)) (.bad r2776)))
theorem valid3352 : node3352.valid ![2,4,2,3,1,0,0,0] ![2,4,2,3,4,2,2,1]=true := by decide +kernel
def node3353 : Tree := (.branch 4 4 (.branch 7 1 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1115))) (.branch 5 1 (.branch 6 1 .skip (.bad r2777)) (.bad r1339))) (.bad r904)) (.bad r2776))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2776)) (.bad r1339)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2777)) (.bad r5656))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1339))) (.bad r6894))) (.bad r6893))) (.bad r5654))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r325)) (.bad r905)) (.bad r5655))) (.bad r1116)) (.bad r2863))) (.bad r4715))
theorem valid3353 : node3353.valid ![3,4,2,3,1,0,0,0] ![5,4,2,3,4,2,2,1]=true := by decide +kernel
def node3354 : Tree := .branch 0 3 node3352 node3353
theorem valid3354 : node3354.valid ![2,4,2,3,1,0,0,0] ![5,4,2,3,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3352,valid3353⟩
def node3355 : Tree := (.bad r1114)
theorem valid3355 : node3355.valid ![2,4,2,3,1,3,0,0] ![5,4,2,3,4,3,2,1]=true := by decide +kernel
def node3356 : Tree := .branch 5 3 node3354 node3355
theorem valid3356 : node3356.valid ![2,4,2,3,1,0,0,0] ![5,4,2,3,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3354,valid3355⟩
def node3357 : Tree := (.bad r1338)
theorem valid3357 : node3357.valid ![2,4,2,3,1,0,0,2] ![5,4,2,3,4,3,2,2]=true := by decide +kernel
def node3358 : Tree := .branch 7 2 node3356 node3357
theorem valid3358 : node3358.valid ![2,4,2,3,1,0,0,0] ![5,4,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3356,valid3357⟩
def node3359 : Tree := .branch 4 1 node3351 node3358
theorem valid3359 : node3359.valid ![2,4,2,3,0,0,0,0] ![5,4,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3351,valid3358⟩
def node3360 : Tree := .branch 0 2 node3350 node3359
theorem valid3360 : node3360.valid ![1,4,2,3,0,0,0,0] ![5,4,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3350,valid3359⟩
def node3361 : Tree := .branch 0 1 node3349 node3360
theorem valid3361 : node3361.valid ![0,4,2,3,0,0,0,0] ![5,4,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3349,valid3360⟩
def node3362 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r908))) (.branch 5 2 (.branch 7 1 .skip (.bad r330)) (.bad r1117))) (.bad r259)) (.bad r907))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r333)) (.bad r910))) (.bad r1119))) (.bad r331)) (.bad r1118)) (.bad r1340)))
theorem valid3362 : node3362.valid ![0,4,2,4,0,0,0,0] ![0,4,2,4,3,3,2,2]=true := by decide +kernel
def node3363 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 6 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1342))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r715))) (.branch 5 1 (.branch 6 1 .skip (.bad r913)) (.bad r1309))) (.bad r337)) (.bad r912))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r1120)) (.bad r1343))) (.branch 5 2 (.branch 6 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r915))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r1311))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914)) (.bad r1122))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 8 .skip (.branch 5 1 (.branch 3 9 .skip (.row 9)) (.bad r1093))) (.branch 3 8 (.branch 5 1 .skip (.bad r720)) (.bad r916))) (.bad r1092)) (.bad r1312)) (.bad r1123))) (.bad r717)) (.bad r1310))) (.bad r714)) (.bad r1121)) (.bad r911))
theorem valid3363 : node3363.valid ![0,4,2,5,0,0,0,0] ![0,4,2,9,3,3,2,2]=true := by decide +kernel
def node3364 : Tree := .branch 3 5 node3362 node3363
theorem valid3364 : node3364.valid ![0,4,2,4,0,0,0,0] ![0,4,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3362,valid3363⟩
def node3365 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r910)) (.bad r1119)) (.bad r2779))) (.bad r1118)) (.bad r1340)))
theorem valid3365 : node3365.valid ![1,4,2,4,0,0,0,0] ![1,4,2,4,3,2,2,1]=true := by decide +kernel
def node3366 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2780))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r910)) (.bad r1119)) (.bad r2779))) (.bad r1118)) (.bad r1340))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330)) (.bad r5658))) (.bad r908))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5661))) (.bad r2780))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1119)) (.bad r2779)) (.bad r4716))) (.bad r1118)) (.bad r1340))))
theorem valid3366 : node3366.valid ![2,4,2,4,0,0,0,0] ![5,4,2,4,3,2,2,1]=true := by decide +kernel
def node3367 : Tree := .branch 0 2 node3365 node3366
theorem valid3367 : node3367.valid ![1,4,2,4,0,0,0,0] ![5,4,2,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3365,valid3366⟩
def node3368 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r912)) (.bad r1309)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2782)) (.bad r1343))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r913)) (.bad r1120)) (.bad r1342))) (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r915))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r1311))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914)) (.bad r1122))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 8 .skip (.branch 5 1 (.branch 3 9 .skip (.row 22)) (.bad r1093))) (.branch 3 8 (.branch 5 1 .skip (.bad r720)) (.bad r916))) (.bad r1092)) (.bad r1312)) (.bad r1123))) (.bad r1310)))
theorem valid3368 : node3368.valid ![1,4,2,5,0,0,0,0] ![1,4,2,9,2,2,1,1]=true := by decide +kernel
def node3369 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r912)) (.bad r1309)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2782)) (.bad r1343))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r913)) (.bad r1120)) (.bad r1342))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r1312))) (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r1123))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914)) (.bad r3934))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r915)) (.bad r1311)) (.bad r1122)) (.bad r3935))) (.bad r1310)) (.bad r3933)))
theorem valid3369 : node3369.valid ![2,4,2,5,0,0,0,0] ![2,4,2,8,2,2,1,1]=true := by decide +kernel
def node3370 : Tree := (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1343))) (.branch 4 1 (.branch 7 1 .skip (.bad r1120)) (.bad r4718))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1309)) (.bad r5662))) (.bad r2782)) (.bad r1342))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 0 4 .skip (.bad r5453))) (.branch 0 4 (.branch 3 7 .skip (.bad r1123)) (.bad r5664))) (.branch 0 4 (.branch 3 7 (.branch 6 1 .skip (.bad r914)) (.bad r3934)) (.bad r5665))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r1311)) (.bad r1122)) (.bad r3935))) (.bad r3933)) (.bad r4719))) (.bad r4717))
theorem valid3370 : node3370.valid ![3,4,2,5,0,0,0,0] ![5,4,2,8,2,2,1,1]=true := by decide +kernel
def node3371 : Tree := .branch 0 3 node3369 node3370
theorem valid3371 : node3371.valid ![2,4,2,5,0,0,0,0] ![5,4,2,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3369,valid3370⟩
def node3372 : Tree := (.bad r3815)
theorem valid3372 : node3372.valid ![2,4,2,9,0,0,0,0] ![5,4,2,9,2,2,1,1]=true := by decide +kernel
def node3373 : Tree := .branch 3 9 node3371 node3372
theorem valid3373 : node3373.valid ![2,4,2,5,0,0,0,0] ![5,4,2,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3371,valid3372⟩
def node3374 : Tree := .branch 0 2 node3368 node3373
theorem valid3374 : node3374.valid ![1,4,2,5,0,0,0,0] ![5,4,2,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3368,valid3373⟩
def node3375 : Tree := (.bad r1121)
theorem valid3375 : node3375.valid ![1,4,2,5,3,0,0,0] ![5,4,2,9,3,2,1,1]=true := by decide +kernel
def node3376 : Tree := .branch 4 3 node3374 node3375
theorem valid3376 : node3376.valid ![1,4,2,5,0,0,0,0] ![5,4,2,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3374,valid3375⟩
def node3377 : Tree := (.bad r2781)
theorem valid3377 : node3377.valid ![1,4,2,5,0,0,2,0] ![5,4,2,9,3,2,2,1]=true := by decide +kernel
def node3378 : Tree := .branch 6 2 node3376 node3377
theorem valid3378 : node3378.valid ![1,4,2,5,0,0,0,0] ![5,4,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3376,valid3377⟩
def node3379 : Tree := .branch 3 5 node3367 node3378
theorem valid3379 : node3379.valid ![1,4,2,4,0,0,0,0] ![5,4,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3367,valid3378⟩
def node3380 : Tree := (.bad r2778)
theorem valid3380 : node3380.valid ![1,4,2,4,0,3,0,0] ![5,4,2,9,3,3,2,1]=true := by decide +kernel
def node3381 : Tree := .branch 5 3 node3379 node3380
theorem valid3381 : node3381.valid ![1,4,2,4,0,0,0,0] ![5,4,2,9,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3379,valid3380⟩
def node3382 : Tree := (.bad r2864)
theorem valid3382 : node3382.valid ![1,4,2,4,0,0,0,2] ![5,4,2,9,3,3,2,2]=true := by decide +kernel
def node3383 : Tree := .branch 7 2 node3381 node3382
theorem valid3383 : node3383.valid ![1,4,2,4,0,0,0,0] ![5,4,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3381,valid3382⟩
def node3384 : Tree := .branch 0 1 node3364 node3383
theorem valid3384 : node3384.valid ![0,4,2,4,0,0,0,0] ![5,4,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3364,valid3383⟩
def node3385 : Tree := (.bad r1307)
theorem valid3385 : node3385.valid ![0,4,2,4,4,0,0,0] ![5,4,2,9,4,3,2,2]=true := by decide +kernel
def node3386 : Tree := .branch 4 4 node3384 node3385
theorem valid3386 : node3386.valid ![0,4,2,4,0,0,0,0] ![5,4,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3384,valid3385⟩
def node3387 : Tree := .branch 3 4 node3361 node3386
theorem valid3387 : node3387.valid ![0,4,2,3,0,0,0,0] ![5,4,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3361,valid3386⟩
def node3388 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1547))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r1337))) (.bad r1113))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r903))) (.bad r1549))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1116))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r1521))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r905)) (.bad r1115)) (.bad r1339))) (.bad r1520))) (.bad r1114)) (.bad r1338)) (.bad r1548)))
theorem valid3388 : node3388.valid ![0,5,2,3,0,0,0,0] ![0,5,2,3,4,3,2,2]=true := by decide +kernel
def node3389 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1718))) (.branch 5 2 (.branch 7 1 .skip (.bad r1337)) (.bad r1547))) (.bad r1113)) (.bad r1717))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1339)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1116)) (.bad r1549))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r903)) (.bad r1115))) (.bad r1521)) (.bad r1719))) (.bad r1114)) (.bad r1338)) (.bad r1548)))
theorem valid3389 : node3389.valid ![0,6,2,3,0,0,0,0] ![0,6,2,3,3,3,2,2]=true := by decide +kernel
def node3390 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1337))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r1547))) (.bad r1113)) (.bad r1717))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1955))) (.branch 4 2 (.branch 7 1 .skip (.bad r1719)) (.bad r1956))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1339)) (.bad r1549)) (.bad r1953))) (.bad r1338)) (.bad r1548)) (.bad r1954)))
theorem valid3390 : node3390.valid ![0,7,2,3,0,0,0,0] ![0,7,2,3,3,2,2,2]=true := by decide +kernel
def node3391 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r1547)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1953))) (.branch 5 1 (.branch 6 1 .skip (.bad r1956)) (.bad r2152))) (.bad r1548)) (.bad r1954))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1954)) (.bad r2152)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1956)) (.bad r2379))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2548))) (.branch 4 1 (.branch 6 1 .skip (.bad r2379)) (.bad r2549))) (.bad r2547))) (.bad r2377))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2378))) (.branch 1 9 (.branch 5 1 .skip (.bad r1549)) (.bad r2380))) (.bad r1718)) (.bad r1955)) (.bad r2151))) (.bad r2153)) (.bad r2150))
theorem valid3391 : node3391.valid ![0,8,2,3,0,0,0,0] ![0,10,2,3,3,2,2,2]=true := by decide +kernel
def node3392 : Tree := .branch 1 8 node3390 node3391
theorem valid3392 : node3392.valid ![0,7,2,3,0,0,0,0] ![0,10,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3390,valid3391⟩
def node3393 : Tree := (.bad r1952)
theorem valid3393 : node3393.valid ![0,7,2,3,0,3,0,0] ![0,10,2,3,3,3,2,2]=true := by decide +kernel
def node3394 : Tree := .branch 5 3 node3392 node3393
theorem valid3394 : node3394.valid ![0,7,2,3,0,0,0,0] ![0,10,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3392,valid3393⟩
def node3395 : Tree := .branch 1 7 node3389 node3394
theorem valid3395 : node3395.valid ![0,6,2,3,0,0,0,0] ![0,10,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3389,valid3394⟩
def node3396 : Tree := (.bad r1741)
theorem valid3396 : node3396.valid ![0,6,2,3,4,0,0,0] ![0,10,2,3,4,3,2,2]=true := by decide +kernel
def node3397 : Tree := .branch 4 4 node3395 node3396
theorem valid3397 : node3397.valid ![0,6,2,3,0,0,0,0] ![0,10,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3395,valid3396⟩
def node3398 : Tree := .branch 1 6 node3388 node3397
theorem valid3398 : node3398.valid ![0,5,2,3,0,0,0,0] ![0,10,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3388,valid3397⟩
def node3399 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r250))) (.branch 5 2 (.branch 7 1 .skip (.bad r1337)) (.bad r1547))) (.bad r1113)) (.bad r2861))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1339)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1116)) (.bad r1549))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r903)) (.bad r1115))) (.bad r1521)) (.bad r2863))) (.bad r1114)) (.bad r1338)) (.bad r1548)))
theorem valid3399 : node3399.valid ![1,5,2,3,0,0,0,0] ![1,5,2,3,3,3,2,2]=true := by decide +kernel
def node3400 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2862))) (.branch 5 2 (.branch 7 1 .skip (.bad r1337)) (.bad r1547))) (.bad r1113)) (.bad r2861))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1339)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1116)) (.bad r1549))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r903)) (.bad r1115))) (.bad r1521)) (.bad r2863))) (.bad r1114)) (.bad r1338)) (.bad r1548)))
theorem valid3400 : node3400.valid ![2,5,2,3,0,0,0,0] ![2,5,2,3,3,3,2,2]=true := by decide +kernel
def node3401 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1337))) (.branch 6 1 (.branch 7 1 .skip (.bad r2862)) (.bad r1547))) (.bad r1113)) (.bad r2861))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2861)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1112)) (.bad r1337))) (.bad r2862))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2861)) (.bad r1547)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2862)) (.bad r7018)))) (.bad r5876))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1520)) (.bad r5877))) (.bad r1339))) (.branch 4 2 (.branch 5 1 .skip (.bad r1549)) (.bad r4787))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1521)) (.bad r5878))) (.bad r2863)) (.bad r4786))) (.bad r1338)) (.bad r1548))) (.bad r4785))
theorem valid3401 : node3401.valid ![3,5,2,3,0,0,0,0] ![5,5,2,3,3,3,2,2]=true := by decide +kernel
def node3402 : Tree := .branch 0 3 node3400 node3401
theorem valid3402 : node3402.valid ![2,5,2,3,0,0,0,0] ![5,5,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3400,valid3401⟩
def node3403 : Tree := .branch 0 2 node3399 node3402
theorem valid3403 : node3403.valid ![1,5,2,3,0,0,0,0] ![5,5,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3399,valid3402⟩
def node3404 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1337))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r1547))) (.bad r1113)) (.bad r1717))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1549)) (.bad r3106))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1521)) (.bad r1719)) (.bad r3105))) (.bad r1338)) (.bad r1548)))
theorem valid3404 : node3404.valid ![1,6,2,3,0,0,0,0] ![1,6,2,3,3,2,2,2]=true := by decide +kernel
def node3405 : Tree := (.branch 7 2 (.branch 1 8 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r1547)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1112)) (.bad r1337))) (.bad r1718))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1955))) (.branch 4 2 (.branch 7 1 .skip (.bad r1719)) (.bad r1956))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1549)) (.bad r1953)) (.bad r3230))) (.bad r1548)) (.bad r1954))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2547))) (.branch 5 2 (.branch 1 10 .skip (.bad r2549)) (.bad r1954))) (.bad r2152))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1955)) (.bad r2380))) (.bad r3353))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2379))) (.branch 1 9 (.branch 5 1 .skip (.bad r1953)) (.bad r3443))) (.bad r1547)) (.bad r1956)) (.bad r2151))) (.bad r2153)) (.bad r3352))) (.bad r3229))
theorem valid3405 : node3405.valid ![1,7,2,3,0,0,0,0] ![1,10,2,3,3,2,2,2]=true := by decide +kernel
def node3406 : Tree := .branch 1 7 node3404 node3405
theorem valid3406 : node3406.valid ![1,6,2,3,0,0,0,0] ![1,10,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3404,valid3405⟩
def node3407 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r1112)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1337))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r1547))) (.bad r1113)) (.bad r1717))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3106))) (.branch 4 2 (.branch 7 1 .skip (.bad r1719)) (.bad r4104))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1339)) (.bad r1549)) (.bad r3105))) (.bad r1338)) (.bad r1548)) (.bad r4103)))
theorem valid3407 : node3407.valid ![2,6,2,3,0,0,0,0] ![2,6,2,3,3,2,2,2]=true := by decide +kernel
def node3408 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r1547)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1953))) (.branch 5 1 (.branch 6 1 .skip (.bad r1956)) (.bad r3230))) (.bad r1548)) (.bad r1954))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1954)) (.bad r2152)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1956)) (.bad r4252))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r3443))) (.branch 4 1 (.branch 6 1 .skip (.bad r2379)) (.bad r4329))) (.bad r3442))) (.bad r3352))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3353))) (.branch 1 8 (.branch 5 1 .skip (.bad r1549)) (.bad r4253))) (.bad r1718)) (.bad r1955)) (.bad r4174))) (.bad r4175)) (.bad r3229))
theorem valid3408 : node3408.valid ![2,7,2,3,0,0,0,0] ![2,9,2,3,3,2,2,2]=true := by decide +kernel
def node3409 : Tree := .branch 1 7 node3407 node3408
theorem valid3409 : node3409.valid ![2,6,2,3,0,0,0,0] ![2,9,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3407,valid3408⟩
def node3410 : Tree := (.branch 7 2 (.branch 1 9 (.branch 4 1 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3352))) (.branch 6 2 (.branch 1 8 .skip (.bad r4252)) (.bad r1717))) (.bad r1547))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.bad r1547)) (.bad r6254))) (.bad r6090))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4174)) (.bad r6089))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r1337)) (.bad r4978)) (.bad r6091))) (.bad r1112)) (.bad r1718))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4175)) (.bad r6092))) (.branch 4 2 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4253)) (.bad r6255))) (.bad r3106))) (.branch 4 2 (.branch 7 1 (.branch 1 8 .skip (.bad r5073)) (.bad r1719)) (.bad r4104))) (.branch 4 2 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1549)) (.bad r3105)) (.bad r4874))) (.bad r1548)) (.bad r4103))) .skip) (.bad r4873))
theorem valid3410 : node3410.valid ![3,6,2,3,0,0,0,0] ![5,9,2,3,3,2,2,2]=true := by decide +kernel
def node3411 : Tree := .branch 0 3 node3409 node3410
theorem valid3411 : node3411.valid ![2,6,2,3,0,0,0,0] ![5,9,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3409,valid3410⟩
def node3412 : Tree := .skip
theorem valid3412 : node3412.valid ![2,10,2,3,0,0,0,0] ![5,10,2,3,3,2,2,2]=true := by decide +kernel
def node3413 : Tree := .branch 1 10 node3411 node3412
theorem valid3413 : node3413.valid ![2,6,2,3,0,0,0,0] ![5,10,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3411,valid3412⟩
def node3414 : Tree := .branch 0 2 node3406 node3413
theorem valid3414 : node3414.valid ![1,6,2,3,0,0,0,0] ![5,10,2,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3406,valid3413⟩
def node3415 : Tree := (.bad r3104)
theorem valid3415 : node3415.valid ![1,6,2,3,0,3,0,0] ![5,10,2,3,3,3,2,2]=true := by decide +kernel
def node3416 : Tree := .branch 5 3 node3414 node3415
theorem valid3416 : node3416.valid ![1,6,2,3,0,0,0,0] ![5,10,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3414,valid3415⟩
def node3417 : Tree := .branch 1 6 node3403 node3416
theorem valid3417 : node3417.valid ![1,5,2,3,0,0,0,0] ![5,10,2,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3403,valid3416⟩
def node3418 : Tree := (.bad r2958)
theorem valid3418 : node3418.valid ![1,5,2,3,4,0,0,0] ![5,10,2,3,4,3,2,2]=true := by decide +kernel
def node3419 : Tree := .branch 4 4 node3417 node3418
theorem valid3419 : node3419.valid ![1,5,2,3,0,0,0,0] ![5,10,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3417,valid3418⟩

end
end Profile61

import Profile61Boxes69
import Profile61Rows18
import Profile61Rows25
import Profile61Rows3
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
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
def node6300 : Tree := (.bad r2762)
theorem valid6300 : node6300.valid ![1,2,15,0,0,0,0,0] ![5,2,15,3,2,2,2,1]=true := by decide +kernel
def node6301 : Tree := .branch 2 15 node6299 node6300
theorem valid6301 : node6301.valid ![1,2,10,0,0,0,0,0] ![5,2,15,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6299,valid6300⟩
def node6302 : Tree := (.bad r2753)
theorem valid6302 : node6302.valid ![1,2,10,0,3,0,0,0] ![5,2,15,3,3,2,2,1]=true := by decide +kernel
def node6303 : Tree := .branch 4 3 node6301 node6302
theorem valid6303 : node6303.valid ![1,2,10,0,0,0,0,0] ![5,2,15,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6301,valid6302⟩
def node6304 : Tree := .branch 0 1 node6282 node6303
theorem valid6304 : node6304.valid ![0,2,10,0,0,0,0,0] ![5,2,15,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6282,valid6303⟩
def node6305 : Tree := (.bad r1029)
theorem valid6305 : node6305.valid ![0,2,10,4,0,0,0,0] ![5,2,15,4,3,2,2,1]=true := by decide +kernel
def node6306 : Tree := .branch 3 4 node6304 node6305
theorem valid6306 : node6306.valid ![0,2,10,0,0,0,0,0] ![5,2,15,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6304,valid6305⟩
def node6307 : Tree := .branch 2 10 node6273 node6306
theorem valid6307 : node6307.valid ![0,2,9,0,0,0,0,0] ![5,2,15,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6273,valid6306⟩
def node6308 : Tree := (.bad r1023)
theorem valid6308 : node6308.valid ![0,2,9,5,0,0,0,0] ![5,2,15,5,3,2,2,1]=true := by decide +kernel
def node6309 : Tree := .branch 3 5 node6307 node6308
theorem valid6309 : node6309.valid ![0,2,9,0,0,0,0,0] ![5,2,15,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6307,valid6308⟩
def node6310 : Tree := (.bad r633)
theorem valid6310 : node6310.valid ![0,2,9,0,4,0,0,0] ![5,2,15,5,4,2,2,1]=true := by decide +kernel
def node6311 : Tree := .branch 4 4 node6309 node6310
theorem valid6311 : node6311.valid ![0,2,9,0,0,0,0,0] ![5,2,15,5,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6309,valid6310⟩
def node6312 : Tree := (.bad r825)
theorem valid6312 : node6312.valid ![0,2,9,0,0,3,0,0] ![5,2,15,5,4,3,2,1]=true := by decide +kernel
def node6313 : Tree := .branch 5 3 node6311 node6312
theorem valid6313 : node6313.valid ![0,2,9,0,0,0,0,0] ![5,2,15,5,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6311,valid6312⟩
def node6314 : Tree := (.bad r1018)
theorem valid6314 : node6314.valid ![0,2,9,0,0,0,0,2] ![5,2,15,5,4,3,2,2]=true := by decide +kernel
def node6315 : Tree := .branch 7 2 node6313 node6314
theorem valid6315 : node6315.valid ![0,2,9,0,0,0,0,0] ![5,2,15,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6313,valid6314⟩
def node6316 : Tree := .branch 2 9 node6256 node6315
theorem valid6316 : node6316.valid ![0,2,8,0,0,0,0,0] ![5,2,15,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6256,valid6315⟩
def node6317 : Tree := (.bad r1017)
theorem valid6317 : node6317.valid ![0,2,8,6,0,0,0,0] ![5,2,15,6,4,3,2,2]=true := by decide +kernel
def node6318 : Tree := .branch 3 6 node6316 node6317
theorem valid6318 : node6318.valid ![0,2,8,0,0,0,0,0] ![5,2,15,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6316,valid6317⟩
def node6319 : Tree := (.bad r815)
theorem valid6319 : node6319.valid ![0,2,8,0,0,0,3,0] ![5,2,15,6,4,3,3,2]=true := by decide +kernel
def node6320 : Tree := .branch 6 3 node6318 node6319
theorem valid6320 : node6320.valid ![0,2,8,0,0,0,0,0] ![5,2,15,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6318,valid6319⟩
def node6321 : Tree := .branch 2 8 node6225 node6320
theorem valid6321 : node6321.valid ![0,2,7,0,0,0,0,0] ![5,2,15,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6225,valid6320⟩
def node6322 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r800))) (.bad r1002))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r1202))) (.bad r1003)) (.bad r1201))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1203))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r573))) (.branch 6 1 (.branch 7 1 .skip (.bad r575)) (.bad r802))) (.bad r528)) (.bad r574))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r804)) (.bad r1192))) (.bad r576)) (.bad r803)) (.bad r1004))) (.bad r572)) (.bad r1191)))
theorem valid6322 : node6322.valid ![0,3,7,0,0,0,0,0] ![0,3,7,0,4,3,3,2]=true := by decide +kernel
def node6323 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r806))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r997)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1196)) (.bad r1008))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r807)) (.bad r1007))) (.bad r1195)))
theorem valid6323 : node6323.valid ![0,3,7,1,0,0,0,0] ![0,3,7,1,3,2,2,1]=true := by decide +kernel
def node6324 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r810)))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r1010))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r999)) (.bad r1197))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r600)) (.bad r1208)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r813))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812)) (.bad r1207))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r601)) (.bad r599)) (.bad r1000)) (.bad r1206))) (.bad r811))) (.bad r1205)) (.bad r1009))
theorem valid6324 : node6324.valid ![0,3,7,2,0,0,0,0] ![0,3,7,5,3,2,2,1]=true := by decide +kernel
def node6325 : Tree := .branch 3 2 node6323 node6324
theorem valid6325 : node6325.valid ![0,3,7,1,0,0,0,0] ![0,3,7,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6323,valid6324⟩
def node6326 : Tree := (.bad r808)
theorem valid6326 : node6326.valid ![0,3,7,1,4,0,0,0] ![0,3,7,5,4,2,2,1]=true := by decide +kernel
def node6327 : Tree := .branch 4 4 node6325 node6326
theorem valid6327 : node6327.valid ![0,3,7,1,0,0,0,0] ![0,3,7,5,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6325,valid6326⟩
def node6328 : Tree := (.bad r582)
theorem valid6328 : node6328.valid ![0,3,7,1,0,0,3,0] ![0,3,7,5,4,2,3,1]=true := by decide +kernel
def node6329 : Tree := .branch 6 3 node6327 node6328
theorem valid6329 : node6329.valid ![0,3,7,1,0,0,0,0] ![0,3,7,5,4,2,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6327,valid6328⟩
def node6330 : Tree := (.bad r1006)
theorem valid6330 : node6330.valid ![0,3,7,1,0,3,0,0] ![0,3,7,5,4,3,3,1]=true := by decide +kernel
def node6331 : Tree := .branch 5 3 node6329 node6330
theorem valid6331 : node6331.valid ![0,3,7,1,0,0,0,0] ![0,3,7,5,4,3,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6329,valid6330⟩
def node6332 : Tree := (.bad r1204)
theorem valid6332 : node6332.valid ![0,3,7,1,0,0,0,2] ![0,3,7,5,4,3,3,2]=true := by decide +kernel
def node6333 : Tree := .branch 7 2 node6331 node6332
theorem valid6333 : node6333.valid ![0,3,7,1,0,0,0,0] ![0,3,7,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6331,valid6332⟩
def node6334 : Tree := .branch 3 1 node6322 node6333
theorem valid6334 : node6334.valid ![0,3,7,0,0,0,0,0] ![0,3,7,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6322,valid6333⟩
def node6335 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r571))) (.bad r1202))) (.bad r1003)) (.bad r1201))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 6 1 (.branch 5 2 .skip (.bad r575)) (.bad r1203))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r804)) (.bad r1192))) (.bad r803)) (.bad r1004))) (.bad r1191)) (.bad r2747)))
theorem valid6335 : node6335.valid ![1,3,7,0,0,0,0,0] ![1,3,7,0,4,3,2,2]=true := by decide +kernel
def node6336 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r570))) (.branch 7 1 (.branch 5 3 .skip (.bad r571)) (.bad r2746))) (.bad r1003)) (.bad r1201))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1192))) (.branch 5 1 (.branch 6 1 .skip (.bad r1005)) (.bad r3852))) (.bad r803)) (.bad r1004))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r575)) (.bad r804))) (.bad r1193)) (.bad r1203))) (.bad r1191)) (.bad r2747)))
theorem valid6336 : node6336.valid ![2,3,7,0,0,0,0,0] ![2,3,7,0,3,3,2,2]=true := by decide +kernel
def node6337 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5553))) (.bad r1202))) (.branch 5 2 (.branch 7 1 .skip (.bad r2746)) (.bad r4667))) (.bad r1003)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r3852)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1193)) (.bad r5556))) (.bad r4669))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r802)) (.bad r1192)) (.bad r5554))) (.bad r1005)) (.bad r1203))) (.bad r1191)) (.bad r2747)) (.bad r4668)))
theorem valid6337 : node6337.valid ![3,3,7,0,0,0,0,0] ![5,3,7,0,3,3,2,2]=true := by decide +kernel
def node6338 : Tree := .branch 0 3 node6336 node6337
theorem valid6338 : node6338.valid ![2,3,7,0,0,0,0,0] ![5,3,7,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6336,valid6337⟩
def node6339 : Tree := (.bad r3853)
theorem valid6339 : node6339.valid ![2,3,7,0,4,0,0,0] ![5,3,7,0,4,3,2,2]=true := by decide +kernel
def node6340 : Tree := .branch 4 4 node6338 node6339
theorem valid6340 : node6340.valid ![2,3,7,0,0,0,0,0] ![5,3,7,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6338,valid6339⟩
def node6341 : Tree := .branch 0 2 node6335 node6340
theorem valid6341 : node6341.valid ![1,3,7,0,0,0,0,0] ![5,3,7,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6335,valid6340⟩
def node6342 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r806))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r997)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1196)) (.bad r1008))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r807)) (.bad r1007))) (.bad r1195)))
theorem valid6342 : node6342.valid ![1,3,7,1,0,0,0,0] ![1,3,7,1,3,2,2,1]=true := by decide +kernel
def node6343 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r810)))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r1010))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r999)) (.bad r1197))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r813))) (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r1207))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r1000)) (.bad r2816))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1208)) (.bad r1001)) (.bad r812)) (.bad r1206))) (.bad r811)) (.bad r2815))) (.bad r1205)) (.bad r1009))
theorem valid6343 : node6343.valid ![1,3,7,2,0,0,0,0] ![1,3,7,5,3,2,2,1]=true := by decide +kernel
def node6344 : Tree := .branch 3 2 node6342 node6343
theorem valid6344 : node6344.valid ![1,3,7,1,0,0,0,0] ![1,3,7,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6342,valid6343⟩
def node6345 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r581)) (.bad r584))) (.bad r806))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r807)) (.bad r3855))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1196)) (.bad r1007)) (.bad r3856))) (.bad r1195)) (.bad r3854))) (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r805)) (.bad r5558))) (.bad r1194))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r806)) (.bad r5559))) (.bad r4670))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5380))) (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r807)) (.bad r3855))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1196)) (.bad r1007)) (.bad r3856))) (.bad r1195)) (.bad r3854))))
theorem valid6345 : node6345.valid ![2,3,7,1,0,0,0,0] ![5,3,7,1,3,2,2,1]=true := by decide +kernel
def node6346 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3859))) (.branch 4 1 (.branch 7 1 .skip (.bad r1197)) (.bad r3860))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r810)) (.bad r1010)) (.bad r3857))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1207))) (.branch 3 4 (.branch 6 1 .skip (.bad r1000)) (.bad r2816))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r812)) (.bad r1206)) (.bad r3862))) (.bad r2815)) (.bad r3861))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.branch 3 3 (.branch 0 5 .skip (.bad r6806)) (.bad r2815))) (.bad r3862))) (.branch 3 3 (.branch 4 1 .skip (.bad r3859)) (.bad r3861))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r1207)) (.bad r5382))) (.bad r1197)) (.bad r3860))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 2 (.branch 3 3 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5381))) (.branch 4 1 (.branch 0 5 .skip (.bad r6807)) (.bad r1206))) (.bad r810)) (.bad r2816)) (.bad r1010)) (.bad r3857))) (.bad r4671))) (.bad r1205)) (.bad r1009)) (.bad r3858))
theorem valid6346 : node6346.valid ![2,3,7,2,0,0,0,0] ![5,3,7,5,3,2,2,1]=true := by decide +kernel
def node6347 : Tree := .branch 3 2 node6345 node6346
theorem valid6347 : node6347.valid ![2,3,7,1,0,0,0,0] ![5,3,7,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6345,valid6346⟩
def node6348 : Tree := .branch 0 2 node6344 node6347
theorem valid6348 : node6348.valid ![1,3,7,1,0,0,0,0] ![5,3,7,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6344,valid6347⟩
def node6349 : Tree := (.bad r808)
theorem valid6349 : node6349.valid ![1,3,7,1,4,0,0,0] ![5,3,7,5,4,2,2,1]=true := by decide +kernel
def node6350 : Tree := .branch 4 4 node6348 node6349
theorem valid6350 : node6350.valid ![1,3,7,1,0,0,0,0] ![5,3,7,5,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6348,valid6349⟩
def node6351 : Tree := (.bad r1006)
theorem valid6351 : node6351.valid ![1,3,7,1,0,3,0,0] ![5,3,7,5,4,3,2,1]=true := by decide +kernel
def node6352 : Tree := .branch 5 3 node6350 node6351
theorem valid6352 : node6352.valid ![1,3,7,1,0,0,0,0] ![5,3,7,5,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6350,valid6351⟩
def node6353 : Tree := (.bad r1204)
theorem valid6353 : node6353.valid ![1,3,7,1,0,0,0,2] ![5,3,7,5,4,3,2,2]=true := by decide +kernel
def node6354 : Tree := .branch 7 2 node6352 node6353
theorem valid6354 : node6354.valid ![1,3,7,1,0,0,0,0] ![5,3,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6352,valid6353⟩
def node6355 : Tree := .branch 3 1 node6341 node6354
theorem valid6355 : node6355.valid ![1,3,7,0,0,0,0,0] ![5,3,7,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6341,valid6354⟩
def node6356 : Tree := (.bad r2745)
theorem valid6356 : node6356.valid ![1,3,7,0,0,0,3,0] ![5,3,7,5,4,3,3,2]=true := by decide +kernel
def node6357 : Tree := .branch 6 3 node6355 node6356
theorem valid6357 : node6357.valid ![1,3,7,0,0,0,0,0] ![5,3,7,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6355,valid6356⟩
def node6358 : Tree := .branch 0 1 node6334 node6357
theorem valid6358 : node6358.valid ![0,3,7,0,0,0,0,0] ![5,3,7,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6334,valid6357⟩
def node6359 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1202))) (.branch 5 2 (.branch 7 1 .skip (.bad r816)) (.bad r1011))) (.bad r605)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r818)))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r1013))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r1005)) (.bad r1203))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6359 : node6359.valid ![0,3,8,0,0,0,0,0] ![0,3,8,0,3,3,2,2]=true := by decide +kernel
def node6360 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r1014))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r1007)) (.bad r1211))) (.bad r617)) (.bad r820))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1015)) (.bad r1215)))) (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r1214))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r623)) (.bad r620)) (.bad r1213))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r810)) (.bad r622))) (.bad r1016)) (.bad r1010)) (.bad r822))) (.bad r621)) (.bad r1009)) (.bad r1212))) (.bad r1006)) (.bad r1204))
theorem valid6360 : node6360.valid ![0,3,8,1,0,0,0,0] ![0,3,8,4,3,3,2,2]=true := by decide +kernel
def node6361 : Tree := .branch 3 1 node6359 node6360
theorem valid6361 : node6361.valid ![0,3,8,0,0,0,0,0] ![0,3,8,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6359,valid6360⟩
def node6362 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1202))) (.branch 5 2 (.branch 7 1 .skip (.bad r816)) (.bad r1011))) (.bad r605)) (.bad r1201))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r818)))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r1013))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r1005)) (.bad r1203))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6362 : node6362.valid ![1,3,8,0,0,0,0,0] ![1,3,8,0,3,3,2,2]=true := by decide +kernel
def node6363 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1007))) (.branch 5 1 (.branch 6 1 .skip (.bad r821)) (.bad r1211))) (.bad r617)) (.bad r820))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r614)) (.bad r618))) (.bad r1008)) (.bad r1014))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1015)) (.bad r1215)))) (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r1214))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r1213)) (.bad r2819))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1016)) (.bad r1010)) (.bad r822)) (.bad r2818))) (.bad r1009)) (.bad r1212))) (.bad r1006)) (.bad r2817)) (.bad r1204))
theorem valid6363 : node6363.valid ![1,3,8,1,0,0,0,0] ![1,3,8,4,3,3,2,2]=true := by decide +kernel
def node6364 : Tree := .branch 3 1 node6362 node6363
theorem valid6364 : node6364.valid ![1,3,8,0,0,0,0,0] ![1,3,8,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6362,valid6363⟩
def node6365 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r816))) (.branch 6 1 (.branch 7 1 .skip (.bad r1202)) (.bad r1011))) (.bad r605)) (.bad r1201))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3866))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r3867))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r1013)) (.bad r3864))) (.bad r817)) (.bad r1012)) (.bad r3865))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1201)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r816)) (.bad r5562))) (.bad r1202))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6808))) (.bad r3866))) (.branch 4 2 (.branch 7 1 .skip (.bad r1203)) (.bad r3867))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r818)) (.bad r5384))) (.bad r1013)) (.bad r3864))) (.bad r1012)) (.bad r3865))) (.bad r4672)))
theorem valid6365 : node6365.valid ![2,3,8,0,0,0,0,0] ![5,3,8,0,3,2,2,2]=true := by decide +kernel
def node6366 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r1211)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3869)) (.bad r3871))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r1014)) (.bad r3870))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1214))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r2819))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r822)) (.bad r3873))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1215)) (.bad r823)) (.bad r1213)) (.bad r2818))) (.bad r1212)) (.bad r3872)))
theorem valid6366 : node6366.valid ![2,3,8,1,0,0,0,0] ![2,3,8,4,2,2,1,1]=true := by decide +kernel
def node6367 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5385))) (.branch 5 2 (.branch 0 5 .skip (.bad r6809)) (.bad r820))) (.bad r1211))) (.branch 4 1 (.branch 5 1 .skip (.bad r3869)) (.bad r3871))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r821)) (.bad r5386))) (.bad r1014)) (.bad r3870))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 .skip (.bad r5565))) (.branch 0 4 (.branch 3 3 .skip (.bad r1214)) (.bad r5387))) (.branch 3 3 (.branch 7 1 (.branch 0 5 .skip (.bad r6810)) (.bad r620)) (.bad r2819))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1010)) (.bad r822)) (.bad r3873))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r1213)) (.bad r2818)) (.bad r4673))) (.bad r1212)) (.bad r3872)))
theorem valid6367 : node6367.valid ![3,3,8,1,0,0,0,0] ![5,3,8,4,2,2,1,1]=true := by decide +kernel
def node6368 : Tree := .branch 0 3 node6366 node6367
theorem valid6368 : node6368.valid ![2,3,8,1,0,0,0,0] ![5,3,8,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6366,valid6367⟩
def node6369 : Tree := (.bad r2817)
theorem valid6369 : node6369.valid ![2,3,8,1,3,0,0,0] ![5,3,8,4,3,2,1,1]=true := by decide +kernel
def node6370 : Tree := .branch 4 3 node6368 node6369
theorem valid6370 : node6370.valid ![2,3,8,1,0,0,0,0] ![5,3,8,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6368,valid6369⟩
def node6371 : Tree := (.bad r1204)
theorem valid6371 : node6371.valid ![2,3,8,1,0,0,0,2] ![5,3,8,4,3,2,1,2]=true := by decide +kernel
def node6372 : Tree := .branch 7 2 node6370 node6371
theorem valid6372 : node6372.valid ![2,3,8,1,0,0,0,0] ![5,3,8,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6370,valid6371⟩
def node6373 : Tree := (.bad r3868)
theorem valid6373 : node6373.valid ![2,3,8,1,0,0,2,0] ![5,3,8,4,3,2,2,2]=true := by decide +kernel
def node6374 : Tree := .branch 6 2 node6372 node6373
theorem valid6374 : node6374.valid ![2,3,8,1,0,0,0,0] ![5,3,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6372,valid6373⟩
def node6375 : Tree := .branch 3 1 node6365 node6374
theorem valid6375 : node6375.valid ![2,3,8,0,0,0,0,0] ![5,3,8,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6365,valid6374⟩
def node6376 : Tree := (.bad r3863)
theorem valid6376 : node6376.valid ![2,3,8,0,0,3,0,0] ![5,3,8,4,3,3,2,2]=true := by decide +kernel
def node6377 : Tree := .branch 5 3 node6375 node6376
theorem valid6377 : node6377.valid ![2,3,8,0,0,0,0,0] ![5,3,8,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6375,valid6376⟩
def node6378 : Tree := .branch 0 2 node6364 node6377
theorem valid6378 : node6378.valid ![1,3,8,0,0,0,0,0] ![5,3,8,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6364,valid6377⟩
def node6379 : Tree := .branch 0 1 node6361 node6378
theorem valid6379 : node6379.valid ![0,3,8,0,0,0,0,0] ![5,3,8,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6361,valid6378⟩
def node6380 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r1218))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r1013)) (.bad r826))) (.bad r1012)) (.bad r1217))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r831)) (.bad r1220))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r1014)) (.bad r1219))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r1021))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r822)) (.bad r1222))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r637)) (.bad r1020)) (.bad r1223))) (.bad r636)) (.bad r1221))) (.bad r1019)) (.bad r830)))
theorem valid6380 : node6380.valid ![0,3,9,0,0,0,0,0] ![0,3,9,4,3,2,2,1]=true := by decide +kernel
def node6381 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r1024)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r1225))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r835)) (.bad r826))) (.bad r643)) (.bad r834))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1027))) (.branch 3 2 (.branch 7 1 .skip (.bad r834)) (.bad r1229))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r645)) (.bad r1230))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1028)) (.bad r647)) (.bad r1026)) (.bad r1227))) (.bad r1025)) (.bad r1228)))
theorem valid6381 : node6381.valid ![0,3,10,0,0,0,0,0] ![0,3,10,3,2,2,1,1]=true := by decide +kernel
def node6382 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1032)) (.bad r1034)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1031)) (.bad r1234))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r1232)) (.bad r1235))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1033)) (.bad r655)) (.bad r1030)) (.bad r1233))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 13 .skip (.bad r1041))) (.branch 2 13 (.branch 6 1 .skip (.bad r852)) (.bad r1240))) (.branch 2 13 (.branch 5 1 (.branch 6 1 .skip (.bad r855)) (.bad r1035)) (.bad r1241))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 14 .skip (.bad r1044)) (.bad r1037)) (.bad r1038)) (.bad r1238))) (.bad r1036)) (.bad r1239)) (.bad r1237))) (.bad r1236)) (.bad r1231))
theorem valid6382 : node6382.valid ![0,3,11,0,0,0,0,0] ![0,3,14,3,2,2,1,1]=true := by decide +kernel
def node6383 : Tree := .branch 2 11 node6381 node6382
theorem valid6383 : node6383.valid ![0,3,10,0,0,0,0,0] ![0,3,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6381,valid6382⟩
def node6384 : Tree := (.bad r1029)
theorem valid6384 : node6384.valid ![0,3,10,4,0,0,0,0] ![0,3,14,4,2,2,1,1]=true := by decide +kernel
def node6385 : Tree := .branch 3 4 node6383 node6384
theorem valid6385 : node6385.valid ![0,3,10,0,0,0,0,0] ![0,3,14,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6383,valid6384⟩
def node6386 : Tree := (.bad r1226)
theorem valid6386 : node6386.valid ![0,3,10,0,3,0,0,0] ![0,3,14,4,3,2,1,1]=true := by decide +kernel
def node6387 : Tree := .branch 4 3 node6385 node6386
theorem valid6387 : node6387.valid ![0,3,10,0,0,0,0,0] ![0,3,14,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6385,valid6386⟩
def node6388 : Tree := (.bad r1224)
theorem valid6388 : node6388.valid ![0,3,10,0,0,0,2,0] ![0,3,14,4,3,2,2,1]=true := by decide +kernel
def node6389 : Tree := .branch 6 2 node6387 node6388
theorem valid6389 : node6389.valid ![0,3,10,0,0,0,0,0] ![0,3,14,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6387,valid6388⟩

end
end Profile61

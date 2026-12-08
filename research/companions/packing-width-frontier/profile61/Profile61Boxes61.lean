import Profile61Boxes60
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows28
import Profile61Rows3
import Profile61Rows32
import Profile61Rows37
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5490 : Tree := .branch 0 2 node5486 node5489
theorem valid5490 : node5490.valid ![1,0,6,0,1,0,0,0] ![5,0,6,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5486,valid5489⟩
def node5491 : Tree := (.bad r529)
theorem valid5491 : node5491.valid ![1,0,6,0,1,4,0,0] ![5,0,6,0,5,4,3,2]=true := by decide +kernel
def node5492 : Tree := .branch 5 4 node5490 node5491
theorem valid5492 : node5492.valid ![1,0,6,0,1,0,0,0] ![5,0,6,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5490,valid5491⟩
def node5493 : Tree := (.bad r419)
theorem valid5493 : node5493.valid ![1,0,6,0,1,0,0,3] ![5,0,6,0,5,4,3,3]=true := by decide +kernel
def node5494 : Tree := .branch 7 3 node5492 node5493
theorem valid5494 : node5494.valid ![1,0,6,0,1,0,0,0] ![5,0,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5492,valid5493⟩
def node5495 : Tree := .branch 4 1 node5485 node5494
theorem valid5495 : node5495.valid ![1,0,6,0,0,0,0,0] ![5,0,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5485,valid5494⟩
def node5496 : Tree := .branch 0 1 node5484 node5495
theorem valid5496 : node5496.valid ![0,0,6,0,0,0,0,0] ![5,0,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5484,valid5495⟩
def node5497 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r368)) (.bad r487))) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r541)) (.bad r542))) (.bad r432)) (.bad r540))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r546))) (.branch 5 1 (.branch 4 4 .skip (.bad r494)) (.bad r545))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r492))) (.bad r495)) (.bad r543))) (.bad r491)) (.bad r490)) (.bad r544))) (.bad r488)))
theorem valid5497 : node5497.valid ![0,0,6,1,0,0,0,0] ![0,0,6,1,4,3,3,2]=true := by decide +kernel
def node5498 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r541)) (.bad r542))) (.bad r432)) (.bad r540))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r493))) (.branch 5 1 (.branch 4 4 .skip (.bad r494)) (.bad r545))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r492))) (.bad r495)) (.bad r543))) (.bad r491)) (.bad r490)) (.bad r544))) (.bad r488)))
theorem valid5498 : node5498.valid ![1,0,6,1,0,0,0,0] ![1,0,6,1,4,3,3,2]=true := by decide +kernel
def node5499 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.bad r429))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r4415))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r429)) (.bad r4416))))
theorem valid5499 : node5499.valid ![2,0,6,1,0,0,0,0] ![5,0,6,1,0,3,3,2]=true := by decide +kernel
def node5500 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r541))) (.bad r540))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r546)))) (.branch 4 3 (.branch 5 1 .skip (.bad r545)) (.bad r3569))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r543)) (.bad r3568))) (.bad r490)) (.bad r544)))
theorem valid5500 : node5500.valid ![2,0,6,1,1,0,0,0] ![2,0,6,1,4,2,2,2]=true := by decide +kernel
def node5501 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r541))) (.bad r540))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r489))) (.branch 6 1 (.branch 7 1 .skip (.bad r541)) (.bad r542))) (.bad r432)) (.bad r540))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r541))) (.bad r6367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r546)))) (.branch 4 3 (.branch 5 1 .skip (.bad r545)) (.bad r3569))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r543)) (.bad r3568))) (.bad r490)) (.bad r544)))
theorem valid5501 : node5501.valid ![3,0,6,1,1,0,0,0] ![5,0,6,1,4,2,2,2]=true := by decide +kernel
def node5502 : Tree := .branch 0 3 node5500 node5501
theorem valid5502 : node5502.valid ![2,0,6,1,1,0,0,0] ![5,0,6,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5500,valid5501⟩
def node5503 : Tree := (.bad r488)
theorem valid5503 : node5503.valid ![2,0,6,1,1,0,3,0] ![5,0,6,1,4,2,3,2]=true := by decide +kernel
def node5504 : Tree := .branch 6 3 node5502 node5503
theorem valid5504 : node5504.valid ![2,0,6,1,1,0,0,0] ![5,0,6,1,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5502,valid5503⟩
def node5505 : Tree := (.bad r3567)
theorem valid5505 : node5505.valid ![2,0,6,1,1,3,0,0] ![5,0,6,1,4,3,3,2]=true := by decide +kernel
def node5506 : Tree := .branch 5 3 node5504 node5505
theorem valid5506 : node5506.valid ![2,0,6,1,1,0,0,0] ![5,0,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5504,valid5505⟩
def node5507 : Tree := .branch 4 1 node5499 node5506
theorem valid5507 : node5507.valid ![2,0,6,1,0,0,0,0] ![5,0,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5499,valid5506⟩
def node5508 : Tree := .branch 0 2 node5498 node5507
theorem valid5508 : node5508.valid ![1,0,6,1,0,0,0,0] ![5,0,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5498,valid5507⟩
def node5509 : Tree := .branch 0 1 node5497 node5508
theorem valid5509 : node5509.valid ![0,0,6,1,0,0,0,0] ![5,0,6,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5497,valid5508⟩
def node5510 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r551))) (.bad r497)) (.bad r550))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r553))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r555))) (.branch 4 3 (.branch 7 1 .skip (.bad r502)) (.bad r556))) (.bad r501)) (.bad r554))) (.bad r500)) (.bad r552)))
theorem valid5510 : node5510.valid ![0,0,6,2,0,0,0,0] ![0,0,6,2,4,3,2,2]=true := by decide +kernel
def node5511 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r506))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r507))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r562))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r512)) (.bad r511)) (.bad r559))) (.bad r510)) (.bad r560))) (.branch 6 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565))) (.branch 7 1 (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r517))) (.branch 4 2 (.branch 6 1 .skip (.bad r459)) (.bad r518))) (.bad r516)) (.bad r566))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.bad r567))) (.branch 3 6 (.branch 4 1 .skip (.bad r521)) (.bad r523))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.bad r471)) (.bad r462)) (.bad r522))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 3 6 .skip (.branch 4 1 (.branch 3 7 .skip (.row 0)) (.bad r469))) (.bad r465)) (.bad r464)) (.bad r519))) (.bad r466)) (.bad r520))) (.bad r563))) (.bad r513)) (.bad r558)) (.bad r557))
theorem valid5511 : node5511.valid ![0,0,6,3,0,0,0,0] ![0,0,6,7,4,3,2,2]=true := by decide +kernel
def node5512 : Tree := .branch 3 3 node5510 node5511
theorem valid5512 : node5512.valid ![0,0,6,2,0,0,0,0] ![0,0,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5510,valid5511⟩
def node5513 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r439))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r551))) (.bad r497)) (.bad r550))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r501)) (.bad r503)) (.bad r555))) (.bad r554))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r442)) (.bad r502))) (.bad r504)) (.bad r553))) (.bad r500)) (.bad r552)))
theorem valid5513 : node5513.valid ![1,0,6,2,0,0,0,0] ![1,0,6,2,3,3,2,2]=true := by decide +kernel
def node5514 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r551)) (.bad r3570))) (.bad r497)) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r554))) (.branch 5 1 (.branch 4 3 .skip (.bad r504)) (.bad r3572))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r499)) (.bad r503))) (.bad r555)) (.bad r553))) (.bad r500)) (.bad r552)) (.bad r3571)))
theorem valid5514 : node5514.valid ![2,0,6,2,0,0,0,0] ![2,0,6,2,3,3,2,2]=true := by decide +kernel
def node5515 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r551))) (.branch 5 2 (.branch 7 1 .skip (.bad r549)) (.bad r3570))) (.bad r497)) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r554)) (.bad r556)))) (.branch 5 1 (.branch 4 3 .skip (.bad r504)) (.bad r3572))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r499)) (.bad r503)) (.bad r5124))) (.bad r555)) (.bad r553))) (.bad r500)) (.bad r552)) (.bad r3571)))
theorem valid5515 : node5515.valid ![3,0,6,2,0,0,0,0] ![5,0,6,2,3,3,2,2]=true := by decide +kernel
def node5516 : Tree := .branch 0 3 node5514 node5515
theorem valid5516 : node5516.valid ![2,0,6,2,0,0,0,0] ![5,0,6,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5514,valid5515⟩
def node5517 : Tree := .branch 0 2 node5513 node5516
theorem valid5517 : node5517.valid ![1,0,6,2,0,0,0,0] ![5,0,6,2,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5513,valid5516⟩
def node5518 : Tree := (.branch 3 4 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r507))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r562))) (.branch 4 2 (.branch 7 1 .skip (.bad r511)) (.bad r2612))) (.bad r510)) (.bad r560))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r460))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r518)) (.bad r564)) (.bad r565))) (.branch 7 1 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.bad r567))) (.branch 3 6 (.branch 4 1 .skip (.bad r522)) (.bad r2610))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r2607)) (.bad r519)) (.bad r2609))) (.bad r2615))) (.bad r2608)) (.bad r563)) (.bad r2613)))
theorem valid5518 : node5518.valid ![1,0,6,3,0,0,0,0] ![1,0,6,7,3,2,2,1]=true := by decide +kernel
def node5519 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 6 1 (.branch 5 2 .skip (.bad r507)) (.bad r3573))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r561))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r562))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r559)) (.bad r2612))) (.bad r510)) (.bad r560))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 6 1 (.branch 5 2 .skip (.bad r507)) (.bad r3573))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6373))) (.bad r561))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r562))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r511)) (.bad r559)) (.bad r2612))) (.bad r510)) (.bad r560))))
theorem valid5519 : node5519.valid ![2,0,6,3,0,0,0,0] ![5,0,6,3,3,2,2,1]=true := by decide +kernel
def node5520 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r460))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r518)) (.bad r564)) (.bad r565))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r2610))) (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r3575))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r522)) (.bad r2609)) (.bad r567))) (.bad r3574)) (.bad r2615))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r566))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r2614))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6374)) (.bad r518))) (.bad r564)) (.bad r565))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r2610))) (.branch 0 4 (.branch 3 6 (.branch 6 1 .skip (.bad r519)) (.bad r3575)) (.bad r5129))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r522)) (.bad r2609)) (.bad r567))) (.bad r3574)) (.bad r2615)))) (.bad r2608)) (.bad r563)) (.bad r2613))
theorem valid5520 : node5520.valid ![2,0,6,4,0,0,0,0] ![5,0,6,7,3,2,2,1]=true := by decide +kernel
def node5521 : Tree := .branch 3 4 node5519 node5520
theorem valid5521 : node5521.valid ![2,0,6,3,0,0,0,0] ![5,0,6,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5519,valid5520⟩
def node5522 : Tree := .branch 0 2 node5518 node5521
theorem valid5522 : node5522.valid ![1,0,6,3,0,0,0,0] ![5,0,6,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5518,valid5521⟩
def node5523 : Tree := (.bad r558)
theorem valid5523 : node5523.valid ![1,0,6,3,0,3,0,0] ![5,0,6,7,3,3,2,1]=true := by decide +kernel
def node5524 : Tree := .branch 5 3 node5522 node5523
theorem valid5524 : node5524.valid ![1,0,6,3,0,0,0,0] ![5,0,6,7,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5522,valid5523⟩
def node5525 : Tree := (.bad r557)
theorem valid5525 : node5525.valid ![1,0,6,3,0,0,0,2] ![5,0,6,7,3,3,2,2]=true := by decide +kernel
def node5526 : Tree := .branch 7 2 node5524 node5525
theorem valid5526 : node5526.valid ![1,0,6,3,0,0,0,0] ![5,0,6,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5524,valid5525⟩
def node5527 : Tree := .branch 3 3 node5517 node5526
theorem valid5527 : node5527.valid ![1,0,6,2,0,0,0,0] ![5,0,6,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5517,valid5526⟩
def node5528 : Tree := (.bad r2611)
theorem valid5528 : node5528.valid ![1,0,6,2,4,0,0,0] ![5,0,6,7,4,3,2,2]=true := by decide +kernel
def node5529 : Tree := .branch 4 4 node5527 node5528
theorem valid5529 : node5529.valid ![1,0,6,2,0,0,0,0] ![5,0,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5527,valid5528⟩
def node5530 : Tree := .branch 0 1 node5512 node5529
theorem valid5530 : node5530.valid ![0,0,6,2,0,0,0,0] ![5,0,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5512,valid5529⟩
def node5531 : Tree := (.bad r548)
theorem valid5531 : node5531.valid ![0,0,6,2,0,0,3,0] ![5,0,6,7,4,3,3,2]=true := by decide +kernel
def node5532 : Tree := .branch 6 3 node5530 node5531
theorem valid5532 : node5532.valid ![0,0,6,2,0,0,0,0] ![5,0,6,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5530,valid5531⟩
def node5533 : Tree := .branch 3 2 node5509 node5532
theorem valid5533 : node5533.valid ![0,0,6,1,0,0,0,0] ![5,0,6,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5509,valid5532⟩
def node5534 : Tree := (.bad r547)
theorem valid5534 : node5534.valid ![0,0,6,1,5,0,0,0] ![5,0,6,7,5,3,3,2]=true := by decide +kernel
def node5535 : Tree := .branch 4 5 node5533 node5534
theorem valid5535 : node5535.valid ![0,0,6,1,0,0,0,0] ![5,0,6,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5533,valid5534⟩
def node5536 : Tree := (.bad r539)
theorem valid5536 : node5536.valid ![0,0,6,1,0,4,0,0] ![5,0,6,7,5,4,3,2]=true := by decide +kernel
def node5537 : Tree := .branch 5 4 node5535 node5536
theorem valid5537 : node5537.valid ![0,0,6,1,0,0,0,0] ![5,0,6,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5535,valid5536⟩
def node5538 : Tree := (.bad r485)
theorem valid5538 : node5538.valid ![0,0,6,1,0,0,0,3] ![5,0,6,7,5,4,3,3]=true := by decide +kernel
def node5539 : Tree := .branch 7 3 node5537 node5538
theorem valid5539 : node5539.valid ![0,0,6,1,0,0,0,0] ![5,0,6,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5537,valid5538⟩
def node5540 : Tree := .branch 3 1 node5496 node5539
theorem valid5540 : node5540.valid ![0,0,6,0,0,0,0,0] ![5,0,6,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5496,valid5539⟩
def node5541 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r353))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r570)) (.bad r571))) (.bad r475)) (.bad r569))) (.bad r525))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r575))) (.bad r528)) (.bad r574))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r577))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r579))) (.branch 4 4 (.branch 7 1 .skip (.bad r533)) (.bad r580))) (.bad r532)) (.bad r578))) (.bad r531)) (.bad r576))) (.bad r529)) (.bad r572)))
theorem valid5541 : node5541.valid ![0,0,7,0,0,0,0,0] ![0,0,7,0,5,4,3,2]=true := by decide +kernel
def node5542 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r570)) (.bad r571))) (.bad r475)) (.bad r569))) (.bad r525))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r575))) (.bad r528)) (.bad r574))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r532)) (.bad r534)) (.bad r579))) (.bad r578))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r480)) (.bad r533))) (.bad r535)) (.bad r577))) (.bad r531)) (.bad r576))) (.bad r529)) (.bad r572)))
theorem valid5542 : node5542.valid ![1,0,7,0,0,0,0,0] ![1,0,7,0,4,4,3,2]=true := by decide +kernel
def node5543 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r475)) (.bad r570))) (.bad r569))) (.bad r525))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r570))) (.bad r569))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r570))) (.bad r569))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r570))) (.bad r6378)))) (.bad r525))))
theorem valid5543 : node5543.valid ![2,0,7,0,0,0,0,0] ![5,0,7,0,0,3,3,2]=true := by decide +kernel
def node5544 : Tree := (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r575)) (.bad r3577))) (.bad r528)) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r578))) (.branch 5 1 (.branch 4 4 .skip (.bad r535)) (.bad r3579))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r530)) (.bad r534))) (.bad r579)) (.bad r577))) (.bad r531)) (.bad r576)) (.bad r3578))) (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r575))) (.branch 5 2 (.branch 7 1 .skip (.bad r573)) (.bad r3577))) (.bad r528)) (.bad r574))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r578)) (.bad r580)))) (.branch 5 1 (.branch 4 4 .skip (.bad r535)) (.bad r3579))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r530)) (.bad r534)) (.bad r5132))) (.bad r579)) (.bad r577))) (.bad r531)) (.bad r576)) (.bad r3578))))
theorem valid5544 : node5544.valid ![2,0,7,0,1,0,0,0] ![5,0,7,0,4,3,2,2]=true := by decide +kernel
def node5545 : Tree := (.bad r572)
theorem valid5545 : node5545.valid ![2,0,7,0,1,0,3,0] ![5,0,7,0,4,3,3,2]=true := by decide +kernel
def node5546 : Tree := .branch 6 3 node5544 node5545
theorem valid5546 : node5546.valid ![2,0,7,0,1,0,0,0] ![5,0,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5544,valid5545⟩
def node5547 : Tree := .branch 4 1 node5543 node5546
theorem valid5547 : node5547.valid ![2,0,7,0,0,0,0,0] ![5,0,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5543,valid5546⟩
def node5548 : Tree := (.bad r3576)
theorem valid5548 : node5548.valid ![2,0,7,0,0,4,0,0] ![5,0,7,0,4,4,3,2]=true := by decide +kernel
def node5549 : Tree := .branch 5 4 node5547 node5548
theorem valid5549 : node5549.valid ![2,0,7,0,0,0,0,0] ![5,0,7,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5547,valid5548⟩
def node5550 : Tree := .branch 0 2 node5542 node5549
theorem valid5550 : node5550.valid ![1,0,7,0,0,0,0,0] ![5,0,7,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5542,valid5549⟩
def node5551 : Tree := (.bad r2616)
theorem valid5551 : node5551.valid ![1,0,7,0,5,0,0,0] ![5,0,7,0,5,4,3,2]=true := by decide +kernel
def node5552 : Tree := .branch 4 5 node5550 node5551
theorem valid5552 : node5552.valid ![1,0,7,0,0,0,0,0] ![5,0,7,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5550,valid5551⟩
def node5553 : Tree := .branch 0 1 node5541 node5552
theorem valid5553 : node5553.valid ![0,0,7,0,0,0,0,0] ![5,0,7,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5541,valid5552⟩
def node5554 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r581))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r584))) (.bad r583))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r540))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r541))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r590))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r546)) (.bad r545)) (.bad r587))) (.bad r544)) (.bad r588))) (.bad r586)) (.bad r585)))
theorem valid5554 : node5554.valid ![0,0,7,1,0,0,0,0] ![0,0,7,1,4,3,2,2]=true := by decide +kernel
def node5555 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r581))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r584))) (.bad r583))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r541))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r590))) (.branch 4 3 (.branch 7 1 .skip (.bad r545)) (.bad r2617))) (.bad r544)) (.bad r588))) (.bad r586)) (.bad r585)))
theorem valid5555 : node5555.valid ![1,0,7,1,0,0,0,0] ![1,0,7,1,4,3,2,2]=true := by decide +kernel
def node5556 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r581))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r538))) (.bad r3581))) (.bad r583)) (.bad r3580))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r487))) (.branch 7 1 (.branch 5 3 .skip (.bad r538)) (.bad r584))) (.bad r583)) (.bad r3580))))
theorem valid5556 : node5556.valid ![2,0,7,1,0,0,0,0] ![5,0,7,1,0,3,2,2]=true := by decide +kernel
def node5557 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 6 1 (.branch 5 2 .skip (.bad r541)) (.bad r3582))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r589))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r590))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r587)) (.bad r2617))) (.bad r544)) (.bad r588))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 6 1 (.branch 5 2 .skip (.bad r541)) (.bad r3582))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r6384))) (.bad r589))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r590))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r587)) (.bad r2617))) (.bad r544)) (.bad r588)))) (.bad r586)) (.bad r585))
theorem valid5557 : node5557.valid ![2,0,7,1,1,0,0,0] ![5,0,7,1,4,3,2,2]=true := by decide +kernel
def node5558 : Tree := .branch 4 1 node5556 node5557
theorem valid5558 : node5558.valid ![2,0,7,1,0,0,0,0] ![5,0,7,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5556,valid5557⟩
def node5559 : Tree := .branch 0 2 node5555 node5558
theorem valid5559 : node5559.valid ![1,0,7,1,0,0,0,0] ![5,0,7,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5555,valid5558⟩
def node5560 : Tree := .branch 0 1 node5554 node5559
theorem valid5560 : node5560.valid ![0,0,7,1,0,0,0,0] ![5,0,7,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5554,valid5559⟩
def node5561 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r549)) (.bad r551))) (.bad r550))) (.branch 6 2 (.branch 7 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595))) (.branch 7 1 (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r555))) (.branch 4 3 (.branch 6 1 .skip (.bad r503)) (.bad r556))) (.bad r554)) (.bad r596))) (.bad r552)) (.bad r593)))
theorem valid5561 : node5561.valid ![0,0,7,2,0,0,0,0] ![0,0,7,2,4,2,2,2]=true := by decide +kernel
def node5562 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 4 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r508))) (.bad r599))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r561))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r562))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r512)) (.bad r511)) (.bad r559))) (.bad r560))) (.branch 4 2 (.branch 3 5 (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r564))) (.branch 5 1 (.branch 7 1 .skip (.bad r515)) (.bad r565))) (.branch 7 1 (.branch 5 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r459)) (.bad r516))) (.bad r566))) (.branch 5 1 (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r523))) (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r602))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r521)) (.bad r522)) (.bad r567))) (.bad r601))) (.bad r600))) (.bad r513)) (.bad r557)) (.bad r598))
theorem valid5562 : node5562.valid ![0,0,7,3,0,0,0,0] ![0,0,7,7,4,2,2,2]=true := by decide +kernel
def node5563 : Tree := .branch 3 3 node5561 node5562
theorem valid5563 : node5563.valid ![0,0,7,2,0,0,0,0] ![0,0,7,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5561,valid5562⟩
def node5564 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r497)) (.bad r549)) (.bad r551))) (.bad r550))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r504))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r594)) (.bad r595))) (.bad r552)) (.bad r593)) (.bad r2618)))
theorem valid5564 : node5564.valid ![1,0,7,2,0,0,0,0] ![1,0,7,2,3,2,2,2]=true := by decide +kernel
def node5565 : Tree := (.branch 7 2 (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549))) (.bad r551))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r504))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r594)) (.bad r595))) (.bad r593)) (.bad r2618))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r591)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549)) (.bad r5137))) (.bad r551))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r2619))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r6387)) (.bad r556))) (.bad r594)) (.bad r595))) (.bad r593)) (.bad r2618)))) (.bad r3583))
theorem valid5565 : node5565.valid ![2,0,7,2,0,0,0,0] ![5,0,7,2,3,2,2,2]=true := by decide +kernel
def node5566 : Tree := .branch 0 2 node5564 node5565
theorem valid5566 : node5566.valid ![1,0,7,2,0,0,0,0] ![5,0,7,2,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5564,valid5565⟩
def node5567 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r2620))) (.branch 7 1 (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r562))) (.branch 4 2 (.branch 6 1 .skip (.bad r559)) (.bad r2612))) (.bad r560)) (.bad r2621))) (.branch 4 2 (.branch 5 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r515))) (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565))) (.branch 6 1 (.branch 7 1 .skip (.bad r566)) (.bad r2614))) (.branch 5 1 (.branch 7 1 (.branch 4 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r602))) (.branch 3 6 (.branch 6 1 .skip (.bad r522)) (.bad r567))) (.bad r2615)) (.bad r601))) (.bad r2613)) (.bad r600)))
theorem valid5567 : node5567.valid ![1,0,7,3,0,0,0,0] ![1,0,7,7,3,2,1,1]=true := by decide +kernel
def node5568 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r2612)))) (.branch 4 1 (.branch 5 1 .skip (.bad r599)) (.bad r2621))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r597)) (.bad r2620))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r2615))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r3586))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r601))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r567)) (.bad r566)) (.bad r2614)) (.bad r3585))) (.bad r2613)) (.bad r600)))
theorem valid5568 : node5568.valid ![2,0,7,3,0,0,0,0] ![2,0,7,6,2,2,1,1]=true := by decide +kernel
def node5569 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r6388)) (.bad r560))) (.bad r2612))) (.branch 4 1 (.branch 5 1 .skip (.bad r599)) (.bad r2621))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6389)) (.bad r562))) (.bad r597)) (.bad r2620))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r2615))) (.branch 0 4 (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r3586)) (.bad r5140))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r601))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r567)) (.bad r5141))) (.bad r566)) (.bad r2614)) (.bad r3585))) (.bad r2613)) (.bad r600)))
theorem valid5569 : node5569.valid ![3,0,7,3,0,0,0,0] ![5,0,7,6,2,2,1,1]=true := by decide +kernel
def node5570 : Tree := .branch 0 3 node5568 node5569
theorem valid5570 : node5570.valid ![2,0,7,3,0,0,0,0] ![5,0,7,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5568,valid5569⟩
def node5571 : Tree := (.bad r3587)
theorem valid5571 : node5571.valid ![2,0,7,7,0,0,0,0] ![5,0,7,7,2,2,1,1]=true := by decide +kernel
def node5572 : Tree := .branch 3 7 node5570 node5571
theorem valid5572 : node5572.valid ![2,0,7,3,0,0,0,0] ![5,0,7,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5570,valid5571⟩
def node5573 : Tree := (.bad r3584)
theorem valid5573 : node5573.valid ![2,0,7,3,3,0,0,0] ![5,0,7,7,3,2,1,1]=true := by decide +kernel
def node5574 : Tree := .branch 4 3 node5572 node5573
theorem valid5574 : node5574.valid ![2,0,7,3,0,0,0,0] ![5,0,7,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5572,valid5573⟩
def node5575 : Tree := .branch 0 2 node5567 node5574
theorem valid5575 : node5575.valid ![1,0,7,3,0,0,0,0] ![5,0,7,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5567,valid5574⟩
def node5576 : Tree := (.bad r557)
theorem valid5576 : node5576.valid ![1,0,7,3,0,0,0,2] ![5,0,7,7,3,2,1,2]=true := by decide +kernel
def node5577 : Tree := .branch 7 2 node5575 node5576
theorem valid5577 : node5577.valid ![1,0,7,3,0,0,0,0] ![5,0,7,7,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5575,valid5576⟩
def node5578 : Tree := (.bad r598)
theorem valid5578 : node5578.valid ![1,0,7,3,0,0,2,0] ![5,0,7,7,3,2,2,2]=true := by decide +kernel
def node5579 : Tree := .branch 6 2 node5577 node5578
theorem valid5579 : node5579.valid ![1,0,7,3,0,0,0,0] ![5,0,7,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5577,valid5578⟩

end
end Profile61

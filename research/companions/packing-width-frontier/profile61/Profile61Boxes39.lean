import Profile61Boxes38
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows28
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3510 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r47))) (.branch 5 2 (.branch 7 1 .skip (.bad r218)) (.bad r362))) (.bad r45)) (.bad r295)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.bad r364))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r365))) (.bad r298))) (.branch 4 7 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r365)))) (.branch 5 1 (.branch 4 6 .skip (.bad r222)) (.bad r364))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r221))) (.bad r299)) (.bad r297))) (.bad r4374))) (.bad r220)) (.bad r219)) (.bad r363)))
theorem valid3510 : node3510.valid ![2,0,3,0,3,0,0,0] ![5,0,3,0,7,3,2,2]=true := by decide +kernel
def node3511 : Tree := .branch 0 2 node3509 node3510
theorem valid3511 : node3511.valid ![1,0,3,0,3,0,0,0] ![5,0,3,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3509,valid3510⟩
def node3512 : Tree := (.bad r217)
theorem valid3512 : node3512.valid ![1,0,3,0,3,0,3,0] ![5,0,3,0,7,3,3,2]=true := by decide +kernel
def node3513 : Tree := .branch 6 3 node3511 node3512
theorem valid3513 : node3513.valid ![1,0,3,0,3,0,0,0] ![5,0,3,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3511,valid3512⟩
def node3514 : Tree := .branch 4 3 node3508 node3513
theorem valid3514 : node3514.valid ![1,0,3,0,2,0,0,0] ![5,0,3,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3508,valid3513⟩
def node3515 : Tree := .branch 0 1 node3507 node3514
theorem valid3515 : node3515.valid ![0,0,3,0,2,0,0,0] ![5,0,3,0,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3507,valid3514⟩
def node3516 : Tree := (.bad r361)
theorem valid3516 : node3516.valid ![0,0,3,0,2,4,0,0] ![5,0,3,0,7,4,3,2]=true := by decide +kernel
def node3517 : Tree := .branch 5 4 node3515 node3516
theorem valid3517 : node3517.valid ![0,0,3,0,2,0,0,0] ![5,0,3,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3515,valid3516⟩
def node3518 : Tree := (.bad r214)
theorem valid3518 : node3518.valid ![0,0,3,0,2,0,0,3] ![5,0,3,0,7,4,3,3]=true := by decide +kernel
def node3519 : Tree := .branch 7 3 node3517 node3518
theorem valid3519 : node3519.valid ![0,0,3,0,2,0,0,0] ![5,0,3,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3517,valid3518⟩
def node3520 : Tree := .branch 4 2 node3506 node3519
theorem valid3520 : node3520.valid ![0,0,3,0,1,0,0,0] ![5,0,3,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3506,valid3519⟩
def node3521 : Tree := (.bad r292)
theorem valid3521 : node3521.valid ![0,0,3,0,1,5,0,0] ![5,0,3,0,7,5,3,3]=true := by decide +kernel
def node3522 : Tree := .branch 5 5 node3520 node3521
theorem valid3522 : node3522.valid ![0,0,3,0,1,0,0,0] ![5,0,3,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3520,valid3521⟩
def node3523 : Tree := (.bad r289)
theorem valid3523 : node3523.valid ![0,0,3,0,1,0,4,0] ![5,0,3,0,7,5,4,3]=true := by decide +kernel
def node3524 : Tree := .branch 6 4 node3522 node3523
theorem valid3524 : node3524.valid ![0,0,3,0,1,0,0,0] ![5,0,3,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3522,valid3523⟩
def node3525 : Tree := .branch 4 1 node3503 node3524
theorem valid3525 : node3525.valid ![0,0,3,0,0,0,0,0] ![5,0,3,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3503,valid3524⟩
def node3526 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r226))) (.bad r302))) (.bad r368))) (.bad r225))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r226))) (.bad r302))) (.bad r368))) (.bad r225))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r70)) (.bad r226))) (.bad r302))) (.bad r368))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r226))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r368)))) (.bad r225)))))
theorem valid3526 : node3526.valid ![0,0,3,1,0,0,0,0] ![5,0,3,1,0,4,3,3]=true := by decide +kernel
def node3527 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r307)) (.bad r373))) (.bad r372))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r233)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r311)) (.bad r376))) (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r310))) (.bad r234)) (.bad r375))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid3527 : node3527.valid ![0,0,3,1,1,0,0,0] ![0,0,3,1,6,4,3,2]=true := by decide +kernel
def node3528 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r371))) (.bad r78)) (.bad r304))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r229)) (.bad r371))) (.bad r78)) (.bad r304)))) (.bad r228))))
theorem valid3528 : node3528.valid ![1,0,3,1,1,0,0,0] ![5,0,3,1,1,4,3,2]=true := by decide +kernel
def node3529 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r307)) (.bad r373))) (.bad r372))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r233)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r311)) (.bad r376))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r310))) (.bad r234)) (.bad r375))) (.bad r309)) (.bad r308)))
theorem valid3529 : node3529.valid ![1,0,3,1,2,0,0,0] ![1,0,3,1,6,3,2,2]=true := by decide +kernel
def node3530 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r373))) (.bad r231)) (.bad r372))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r373))) (.bad r231)) (.bad r372))))
theorem valid3530 : node3530.valid ![2,0,3,1,2,0,0,0] ![5,0,3,1,2,3,2,2]=true := by decide +kernel
def node3531 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r376))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r310))) (.bad r234)) (.bad r375))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r374))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r311))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r376))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r310)) (.bad r4375))) (.bad r234)) (.bad r375)))) (.bad r309)) (.bad r308))
theorem valid3531 : node3531.valid ![2,0,3,1,3,0,0,0] ![5,0,3,1,6,3,2,2]=true := by decide +kernel
def node3532 : Tree := .branch 4 3 node3530 node3531
theorem valid3532 : node3532.valid ![2,0,3,1,2,0,0,0] ![5,0,3,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3530,valid3531⟩
def node3533 : Tree := .branch 0 2 node3529 node3532
theorem valid3533 : node3533.valid ![1,0,3,1,2,0,0,0] ![5,0,3,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3529,valid3532⟩
def node3534 : Tree := (.bad r232)
theorem valid3534 : node3534.valid ![1,0,3,1,2,4,0,0] ![5,0,3,1,6,4,2,2]=true := by decide +kernel
def node3535 : Tree := .branch 5 4 node3533 node3534
theorem valid3535 : node3535.valid ![1,0,3,1,2,0,0,0] ![5,0,3,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3533,valid3534⟩
def node3536 : Tree := (.bad r306)
theorem valid3536 : node3536.valid ![1,0,3,1,2,0,3,0] ![5,0,3,1,6,4,3,2]=true := by decide +kernel
def node3537 : Tree := .branch 6 3 node3535 node3536
theorem valid3537 : node3537.valid ![1,0,3,1,2,0,0,0] ![5,0,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3535,valid3536⟩
def node3538 : Tree := .branch 4 2 node3528 node3537
theorem valid3538 : node3538.valid ![1,0,3,1,1,0,0,0] ![5,0,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3528,valid3537⟩
def node3539 : Tree := .branch 0 1 node3527 node3538
theorem valid3539 : node3539.valid ![0,0,3,1,1,0,0,0] ![5,0,3,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3527,valid3538⟩
def node3540 : Tree := (.bad r303)
theorem valid3540 : node3540.valid ![0,0,3,1,1,0,0,3] ![5,0,3,1,6,4,3,3]=true := by decide +kernel
def node3541 : Tree := .branch 7 3 node3539 node3540
theorem valid3541 : node3541.valid ![0,0,3,1,1,0,0,0] ![5,0,3,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3539,valid3540⟩
def node3542 : Tree := .branch 4 1 node3526 node3541
theorem valid3542 : node3542.valid ![0,0,3,1,0,0,0,0] ![5,0,3,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3526,valid3541⟩
def node3543 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r242)) (.bad r381))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r321))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r385))) (.branch 5 1 (.branch 7 1 .skip (.bad r245)) (.bad r384))) (.bad r319))) (.bad r383)) (.bad r382))) (.bad r317)) (.bad r380)))
theorem valid3543 : node3543.valid ![0,0,3,2,0,0,0,0] ![0,0,3,2,5,4,3,2]=true := by decide +kernel
def node3544 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r379))) (.bad r239)) (.bad r378))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r379))) (.bad r239)) (.bad r378)))) (.bad r313))))
theorem valid3544 : node3544.valid ![1,0,3,2,0,0,0,0] ![5,0,3,2,0,4,3,2]=true := by decide +kernel
def node3545 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r242)) (.bad r381))) (.bad r316))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.bad r318))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r246))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r385))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r384))) (.bad r319))) (.bad r383)) (.bad r382)))
theorem valid3545 : node3545.valid ![1,0,3,2,1,0,0,0] ![1,0,3,2,5,3,2,2]=true := by decide +kernel
def node3546 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r381))) (.bad r316))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r381))) (.bad r316))))
theorem valid3546 : node3546.valid ![2,0,3,2,1,0,0,0] ![5,0,3,2,1,3,2,2]=true := by decide +kernel
def node3547 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r318))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r321)))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r385))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r384))) (.bad r319))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r385))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r4377))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r384))) (.bad r319)) (.bad r4376)))) (.bad r383)) (.bad r382))
theorem valid3547 : node3547.valid ![2,0,3,2,2,0,0,0] ![5,0,3,2,5,3,2,2]=true := by decide +kernel
def node3548 : Tree := .branch 4 2 node3546 node3547
theorem valid3548 : node3548.valid ![2,0,3,2,1,0,0,0] ![5,0,3,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3546,valid3547⟩
def node3549 : Tree := .branch 0 2 node3545 node3548
theorem valid3549 : node3549.valid ![1,0,3,2,1,0,0,0] ![5,0,3,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3545,valid3548⟩
def node3550 : Tree := (.bad r317)
theorem valid3550 : node3550.valid ![1,0,3,2,1,4,0,0] ![5,0,3,2,5,4,2,2]=true := by decide +kernel
def node3551 : Tree := .branch 5 4 node3549 node3550
theorem valid3551 : node3551.valid ![1,0,3,2,1,0,0,0] ![5,0,3,2,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3549,valid3550⟩
def node3552 : Tree := (.bad r380)
theorem valid3552 : node3552.valid ![1,0,3,2,1,0,3,0] ![5,0,3,2,5,4,3,2]=true := by decide +kernel
def node3553 : Tree := .branch 6 3 node3551 node3552
theorem valid3553 : node3553.valid ![1,0,3,2,1,0,0,0] ![5,0,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3551,valid3552⟩
def node3554 : Tree := .branch 4 1 node3544 node3553
theorem valid3554 : node3554.valid ![1,0,3,2,0,0,0,0] ![5,0,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3544,valid3553⟩
def node3555 : Tree := .branch 0 1 node3543 node3554
theorem valid3555 : node3555.valid ![0,0,3,2,0,0,0,0] ![5,0,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3543,valid3554⟩
def node3556 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r126)) (.bad r249))) (.bad r323))) (.bad r388))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r390))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392))) (.branch 7 1 (.branch 4 4 (.branch 5 2 .skip (.bad r137)) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r391))) (.bad r251)))
theorem valid3556 : node3556.valid ![0,0,3,3,0,0,0,0] ![0,0,3,3,4,3,3,2]=true := by decide +kernel
def node3557 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r125)) (.bad r249))) (.bad r323))) (.bad r388))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r390))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r393))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r392))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r391))) (.bad r251)))
theorem valid3557 : node3557.valid ![1,0,3,3,0,0,0,0] ![1,0,3,3,4,3,3,2]=true := by decide +kernel
def node3558 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r126)) (.bad r323))) (.bad r388))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r388))))
theorem valid3558 : node3558.valid ![2,0,3,3,0,0,0,0] ![5,0,3,3,0,3,3,2]=true := by decide +kernel
def node3559 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r390))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r327))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r392))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r391)))
theorem valid3559 : node3559.valid ![2,0,3,3,1,0,0,0] ![2,0,3,3,4,3,2,2]=true := by decide +kernel
def node3560 : Tree := (.branch 5 3 (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r252))) (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r390))) (.bad r132)) (.bad r324))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r393)))) (.branch 4 3 (.branch 5 1 .skip (.bad r392)) (.bad r4380))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r4379))) (.bad r253)) (.bad r391))) (.bad r4378))
theorem valid3560 : node3560.valid ![3,0,3,3,1,0,0,0] ![5,0,3,3,4,3,2,2]=true := by decide +kernel
def node3561 : Tree := .branch 0 3 node3559 node3560
theorem valid3561 : node3561.valid ![2,0,3,3,1,0,0,0] ![5,0,3,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3559,valid3560⟩
def node3562 : Tree := (.bad r251)
theorem valid3562 : node3562.valid ![2,0,3,3,1,0,3,0] ![5,0,3,3,4,3,3,2]=true := by decide +kernel
def node3563 : Tree := .branch 6 3 node3561 node3562
theorem valid3563 : node3563.valid ![2,0,3,3,1,0,0,0] ![5,0,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3561,valid3562⟩
def node3564 : Tree := .branch 4 1 node3558 node3563
theorem valid3564 : node3564.valid ![2,0,3,3,0,0,0,0] ![5,0,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3558,valid3563⟩
def node3565 : Tree := .branch 0 2 node3557 node3564
theorem valid3565 : node3565.valid ![1,0,3,3,0,0,0,0] ![5,0,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3557,valid3564⟩
def node3566 : Tree := .branch 0 1 node3556 node3565
theorem valid3566 : node3566.valid ![0,0,3,3,0,0,0,0] ![5,0,3,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3556,valid3565⟩
def node3567 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r396))) (.bad r259)) (.bad r395))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r397))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r399))) (.branch 4 3 (.branch 6 1 .skip (.bad r333)) (.bad r400))) (.bad r262)) (.bad r398))) (.bad r332)) (.bad r331)))
theorem valid3567 : node3567.valid ![0,0,3,4,0,0,0,0] ![0,0,3,4,4,3,2,2]=true := by decide +kernel
def node3568 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r396))) (.bad r259)) (.bad r395))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r397))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r399))) (.branch 4 3 (.branch 7 1 .skip (.bad r263)) (.bad r400))) (.bad r262)) (.bad r398))) (.bad r332)) (.bad r331)))
theorem valid3568 : node3568.valid ![1,0,3,4,0,0,0,0] ![1,0,3,4,4,3,2,2]=true := by decide +kernel
def node3569 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r396))) (.bad r259)) (.bad r395))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r262)) (.bad r333)) (.bad r399))) (.bad r398))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r263))) (.bad r334)) (.bad r397))) (.bad r332)) (.bad r331)))
theorem valid3569 : node3569.valid ![2,0,3,4,0,0,0,0] ![2,0,3,4,3,3,2,2]=true := by decide +kernel
def node3570 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r396))) (.branch 5 2 (.branch 7 1 .skip (.bad r330)) (.bad r4381))) (.bad r259)) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r398)) (.bad r400)))) (.branch 5 1 (.branch 4 3 .skip (.bad r334)) (.bad r4383))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r333))) (.bad r399)) (.bad r397))) (.bad r332)) (.bad r331)) (.bad r4382)))
theorem valid3570 : node3570.valid ![3,0,3,4,0,0,0,0] ![5,0,3,4,3,3,2,2]=true := by decide +kernel
def node3571 : Tree := .branch 0 3 node3569 node3570
theorem valid3571 : node3571.valid ![2,0,3,4,0,0,0,0] ![5,0,3,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3569,valid3570⟩
def node3572 : Tree := (.bad r3544)
theorem valid3572 : node3572.valid ![2,0,3,4,4,0,0,0] ![5,0,3,4,4,3,2,2]=true := by decide +kernel
def node3573 : Tree := .branch 4 4 node3571 node3572
theorem valid3573 : node3573.valid ![2,0,3,4,0,0,0,0] ![5,0,3,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3571,valid3572⟩
def node3574 : Tree := .branch 0 2 node3568 node3573
theorem valid3574 : node3574.valid ![1,0,3,4,0,0,0,0] ![5,0,3,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3568,valid3573⟩
def node3575 : Tree := .branch 0 1 node3567 node3574
theorem valid3575 : node3575.valid ![0,0,3,4,0,0,0,0] ![5,0,3,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3567,valid3574⟩
def node3576 : Tree := (.branch 3 6 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r336))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r405)) (.bad r406))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338)) (.bad r403))) (.bad r337)) (.bad r404))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r342))) (.branch 4 1 (.branch 5 1 .skip (.bad r408)) (.bad r410))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r409))) (.branch 4 2 (.branch 5 2 (.branch 3 8 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r185))) (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345))) (.branch 5 1 (.branch 7 1 .skip (.bad r347)) (.bad r412))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.branch 4 1 .skip (.bad r284))) (.bad r349)) (.bad r414)) (.bad r415))) (.bad r346)) (.bad r413))) (.bad r411)) (.bad r407)))
theorem valid3576 : node3576.valid ![0,0,3,5,0,0,0,0] ![0,0,3,10,3,2,2,1]=true := by decide +kernel
def node3577 : Tree := (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r265))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r406))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338)) (.bad r403))) (.bad r337)) (.bad r404))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r342)) (.bad r344)))) (.branch 4 1 (.branch 5 1 .skip (.bad r408)) (.bad r410))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r409))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 7 1 .skip (.bad r282))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r414))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345)) (.bad r415))) (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r347)) (.bad r348)) (.bad r412)) (.bad r2605))) (.bad r346)) (.bad r413))) (.bad r411)) (.bad r407)))
theorem valid3577 : node3577.valid ![1,0,3,5,0,0,0,0] ![1,0,3,9,3,2,2,1]=true := by decide +kernel
def node3578 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r406))) (.branch 4 2 (.branch 7 1 .skip (.bad r338)) (.bad r3545))) (.bad r337)) (.bad r404))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r4384))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r405))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r406))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r338)) (.bad r403)) (.bad r3545))) (.bad r337)) (.bad r404))))
theorem valid3578 : node3578.valid ![2,0,3,5,0,0,0,0] ![5,0,3,5,3,2,2,1]=true := by decide +kernel
def node3579 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r3547))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r344)) (.bad r408)) (.bad r409))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r283))) (.branch 3 8 (.branch 6 1 .skip (.bad r345)) (.bad r415))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r348)) (.bad r412)) (.bad r2605))) (.bad r413)) (.bad r3548))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r410))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r3547))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r344)) (.bad r408)) (.bad r409))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r414))) (.branch 3 8 (.branch 6 1 .skip (.bad r345)) (.bad r415))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r348)) (.bad r412)) (.bad r2605))) (.bad r413)) (.bad r3548)))) (.bad r411)) (.bad r407)) (.bad r3546))
theorem valid3579 : node3579.valid ![2,0,3,6,0,0,0,0] ![5,0,3,9,3,2,2,1]=true := by decide +kernel
def node3580 : Tree := .branch 3 6 node3578 node3579
theorem valid3580 : node3580.valid ![2,0,3,5,0,0,0,0] ![5,0,3,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3578,valid3579⟩
def node3581 : Tree := .branch 0 2 node3577 node3580
theorem valid3581 : node3581.valid ![1,0,3,5,0,0,0,0] ![5,0,3,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3577,valid3580⟩
def node3582 : Tree := (.bad r2604)
theorem valid3582 : node3582.valid ![1,0,3,10,0,0,0,0] ![5,0,3,10,3,2,2,1]=true := by decide +kernel
def node3583 : Tree := .branch 3 10 node3581 node3582
theorem valid3583 : node3583.valid ![1,0,3,5,0,0,0,0] ![5,0,3,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3581,valid3582⟩
def node3584 : Tree := .branch 0 1 node3576 node3583
theorem valid3584 : node3584.valid ![0,0,3,5,0,0,0,0] ![5,0,3,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3576,valid3583⟩
def node3585 : Tree := (.bad r340)
theorem valid3585 : node3585.valid ![0,0,3,5,4,0,0,0] ![5,0,3,10,4,2,2,1]=true := by decide +kernel
def node3586 : Tree := .branch 4 4 node3584 node3585
theorem valid3586 : node3586.valid ![0,0,3,5,0,0,0,0] ![5,0,3,10,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3584,valid3585⟩
def node3587 : Tree := (.bad r402)
theorem valid3587 : node3587.valid ![0,0,3,5,0,3,0,0] ![5,0,3,10,4,3,2,1]=true := by decide +kernel
def node3588 : Tree := .branch 5 3 node3586 node3587
theorem valid3588 : node3588.valid ![0,0,3,5,0,0,0,0] ![5,0,3,10,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3586,valid3587⟩
def node3589 : Tree := (.bad r401)
theorem valid3589 : node3589.valid ![0,0,3,5,0,0,0,2] ![5,0,3,10,4,3,2,2]=true := by decide +kernel
def node3590 : Tree := .branch 7 2 node3588 node3589
theorem valid3590 : node3590.valid ![0,0,3,5,0,0,0,0] ![5,0,3,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3588,valid3589⟩
def node3591 : Tree := .branch 3 5 node3575 node3590
theorem valid3591 : node3591.valid ![0,0,3,4,0,0,0,0] ![5,0,3,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3575,valid3590⟩
def node3592 : Tree := (.bad r329)
theorem valid3592 : node3592.valid ![0,0,3,4,0,0,3,0] ![5,0,3,10,4,3,3,2]=true := by decide +kernel
def node3593 : Tree := .branch 6 3 node3591 node3592
theorem valid3593 : node3593.valid ![0,0,3,4,0,0,0,0] ![5,0,3,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3591,valid3592⟩
def node3594 : Tree := .branch 3 4 node3566 node3593
theorem valid3594 : node3594.valid ![0,0,3,3,0,0,0,0] ![5,0,3,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3566,valid3593⟩
def node3595 : Tree := (.bad r394)
theorem valid3595 : node3595.valid ![0,0,3,3,5,0,0,0] ![5,0,3,10,5,3,3,2]=true := by decide +kernel
def node3596 : Tree := .branch 4 5 node3594 node3595
theorem valid3596 : node3596.valid ![0,0,3,3,0,0,0,0] ![5,0,3,10,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3594,valid3595⟩
def node3597 : Tree := (.bad r389)
theorem valid3597 : node3597.valid ![0,0,3,3,0,4,0,0] ![5,0,3,10,5,4,3,2]=true := by decide +kernel
def node3598 : Tree := .branch 5 4 node3596 node3597
theorem valid3598 : node3598.valid ![0,0,3,3,0,0,0,0] ![5,0,3,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3596,valid3597⟩
def node3599 : Tree := .branch 3 3 node3555 node3598
theorem valid3599 : node3599.valid ![0,0,3,2,0,0,0,0] ![5,0,3,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3555,valid3598⟩

end
end Profile61

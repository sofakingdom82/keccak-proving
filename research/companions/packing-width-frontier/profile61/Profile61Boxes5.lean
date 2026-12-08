import Profile61Boxes4
import Profile61Rows0
import Profile61Rows24
import Profile61Rows29
import Profile61Rows30
import Profile61Rows6
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node450 : Tree := (.bad r124)
theorem valid450 : node450.valid ![0,0,0,3,0,0,4,0] ![5,0,0,11,6,5,4,3]=true := by decide +kernel
def node451 : Tree := .branch 6 4 node449 node450
theorem valid451 : node451.valid ![0,0,0,3,0,0,0,0] ![5,0,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid449,valid450⟩
def node452 : Tree := .branch 3 3 node382 node451
theorem valid452 : node452.valid ![0,0,0,2,0,0,0,0] ![5,0,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid382,valid451⟩
def node453 : Tree := (.bad r123)
theorem valid453 : node453.valid ![0,0,0,2,7,0,0,0] ![5,0,0,11,7,5,4,3]=true := by decide +kernel
def node454 : Tree := .branch 4 7 node452 node453
theorem valid454 : node454.valid ![0,0,0,2,0,0,0,0] ![5,0,0,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid452,valid453⟩
def node455 : Tree := .branch 3 2 node363 node454
theorem valid455 : node455.valid ![0,0,0,1,0,0,0,0] ![5,0,0,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid363,valid454⟩
def node456 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r7))) (.branch 6 3 (.branch 7 3 (.branch 5 3 .skip (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.bad r10)) (.bad r70))) (.bad r68)))
theorem valid456 : node456.valid ![0,1,0,1,0,0,0,0] ![0,1,0,1,0,5,4,3]=true := by decide +kernel
def node457 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 .skip (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.bad r10)) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r72))) (.bad r71)))) (.bad r10)) (.bad r70)))) (.bad r68)))
theorem valid457 : node457.valid ![1,1,0,1,0,0,0,0] ![5,1,0,1,0,5,4,3]=true := by decide +kernel
def node458 : Tree := .branch 0 1 node456 node457
theorem valid458 : node458.valid ![0,1,0,1,0,0,0,0] ![5,1,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid456,valid457⟩
def node459 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24))) (.branch 0 2 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r22))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r26)) (.bad r30))) (.bad r79))) (.bad r78)))) (.bad r24)))))
theorem valid459 : node459.valid ![0,1,0,1,1,0,0,0] ![5,1,0,1,1,4,3,3]=true := by decide +kernel
def node460 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r96))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90))) (.bad r49)) (.bad r86)))
theorem valid460 : node460.valid ![0,1,0,1,2,0,0,0] ![0,1,0,1,7,4,3,2]=true := by decide +kernel
def node461 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83)))) (.bad r37))))
theorem valid461 : node461.valid ![1,1,0,1,2,0,0,0] ![5,1,0,1,2,4,3,2]=true := by decide +kernel
def node462 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r95))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90)))
theorem valid462 : node462.valid ![1,1,0,1,3,0,0,0] ![1,1,0,1,7,3,2,2]=true := by decide +kernel
def node463 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94)))) (.bad r92)) (.bad r90)))
theorem valid463 : node463.valid ![2,1,0,1,3,0,0,0] ![5,1,0,1,7,3,2,2]=true := by decide +kernel
def node464 : Tree := .branch 0 2 node462 node463
theorem valid464 : node464.valid ![1,1,0,1,3,0,0,0] ![5,1,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid462,valid463⟩
def node465 : Tree := (.bad r49)
theorem valid465 : node465.valid ![1,1,0,1,3,4,0,0] ![5,1,0,1,7,4,2,2]=true := by decide +kernel
def node466 : Tree := .branch 5 4 node464 node465
theorem valid466 : node466.valid ![1,1,0,1,3,0,0,0] ![5,1,0,1,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid464,valid465⟩
def node467 : Tree := (.bad r86)
theorem valid467 : node467.valid ![1,1,0,1,3,0,3,0] ![5,1,0,1,7,4,3,2]=true := by decide +kernel
def node468 : Tree := .branch 6 3 node466 node467
theorem valid468 : node468.valid ![1,1,0,1,3,0,0,0] ![5,1,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid466,valid467⟩
def node469 : Tree := .branch 4 3 node461 node468
theorem valid469 : node469.valid ![1,1,0,1,2,0,0,0] ![5,1,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid461,valid468⟩
def node470 : Tree := .branch 0 1 node460 node469
theorem valid470 : node470.valid ![0,1,0,1,2,0,0,0] ![5,1,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid460,valid469⟩
def node471 : Tree := (.bad r81)
theorem valid471 : node471.valid ![0,1,0,1,2,0,0,3] ![5,1,0,1,7,4,3,3]=true := by decide +kernel
def node472 : Tree := .branch 7 3 node470 node471
theorem valid472 : node472.valid ![0,1,0,1,2,0,0,0] ![5,1,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid470,valid471⟩
def node473 : Tree := .branch 4 2 node459 node472
theorem valid473 : node473.valid ![0,1,0,1,1,0,0,0] ![5,1,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid459,valid472⟩
def node474 : Tree := (.bad r80)
theorem valid474 : node474.valid ![0,1,0,1,1,5,0,0] ![5,1,0,1,7,5,3,3]=true := by decide +kernel
def node475 : Tree := .branch 5 5 node473 node474
theorem valid475 : node475.valid ![0,1,0,1,1,0,0,0] ![5,1,0,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid473,valid474⟩
def node476 : Tree := (.bad r75)
theorem valid476 : node476.valid ![0,1,0,1,1,0,4,0] ![5,1,0,1,7,5,4,3]=true := by decide +kernel
def node477 : Tree := .branch 6 4 node475 node476
theorem valid477 : node477.valid ![0,1,0,1,1,0,0,0] ![5,1,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid475,valid476⟩
def node478 : Tree := .branch 4 1 node458 node477
theorem valid478 : node478.valid ![0,1,0,1,0,0,0,0] ![5,1,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid458,valid477⟩
def node479 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.bad r10)) (.bad r70))) (.bad r68)))
theorem valid479 : node479.valid ![0,2,0,1,0,0,0,0] ![0,2,0,1,0,5,4,3]=true := by decide +kernel
def node480 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r71))) (.bad r10)) (.bad r70))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7)))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r72))) (.bad r71))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71)))) (.bad r10)) (.bad r70)))) (.bad r68)))
theorem valid480 : node480.valid ![1,2,0,1,0,0,0,0] ![5,2,0,1,0,5,4,3]=true := by decide +kernel
def node481 : Tree := .branch 0 1 node479 node480
theorem valid481 : node481.valid ![0,2,0,1,0,0,0,0] ![5,2,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid479,valid480⟩
def node482 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r78)))) (.bad r24)))))
theorem valid482 : node482.valid ![0,2,0,1,1,0,0,0] ![5,2,0,1,1,4,3,3]=true := by decide +kernel
def node483 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90))) (.bad r49)) (.bad r86)))
theorem valid483 : node483.valid ![0,2,0,1,2,0,0,0] ![0,2,0,1,7,4,3,2]=true := by decide +kernel
def node484 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r39)) (.bad r85))) (.bad r38)) (.bad r83)))) (.bad r37))))
theorem valid484 : node484.valid ![1,2,0,1,2,0,0,0] ![5,2,0,1,2,4,3,2]=true := by decide +kernel
def node485 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r87)) (.bad r89))) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r95)) (.bad r96))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90)))
theorem valid485 : node485.valid ![1,2,0,1,3,0,0,0] ![1,2,0,1,7,3,2,2]=true := by decide +kernel
def node486 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88))))
theorem valid486 : node486.valid ![2,2,0,1,3,0,0,0] ![5,2,0,1,3,3,2,2]=true := by decide +kernel
def node487 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r93))) (.bad r57)) (.bad r94))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r95))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r93)) (.bad r4510))) (.bad r57)) (.bad r94)))) (.bad r92)) (.bad r90))
theorem valid487 : node487.valid ![2,2,0,1,4,0,0,0] ![5,2,0,1,7,3,2,2]=true := by decide +kernel
def node488 : Tree := .branch 4 4 node486 node487
theorem valid488 : node488.valid ![2,2,0,1,3,0,0,0] ![5,2,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid486,valid487⟩
def node489 : Tree := .branch 0 2 node485 node488
theorem valid489 : node489.valid ![1,2,0,1,3,0,0,0] ![5,2,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid485,valid488⟩
def node490 : Tree := (.bad r49)
theorem valid490 : node490.valid ![1,2,0,1,3,4,0,0] ![5,2,0,1,7,4,2,2]=true := by decide +kernel
def node491 : Tree := .branch 5 4 node489 node490
theorem valid491 : node491.valid ![1,2,0,1,3,0,0,0] ![5,2,0,1,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid489,valid490⟩
def node492 : Tree := (.bad r86)
theorem valid492 : node492.valid ![1,2,0,1,3,0,3,0] ![5,2,0,1,7,4,3,2]=true := by decide +kernel
def node493 : Tree := .branch 6 3 node491 node492
theorem valid493 : node493.valid ![1,2,0,1,3,0,0,0] ![5,2,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid491,valid492⟩
def node494 : Tree := .branch 4 3 node484 node493
theorem valid494 : node494.valid ![1,2,0,1,2,0,0,0] ![5,2,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid484,valid493⟩
def node495 : Tree := .branch 0 1 node483 node494
theorem valid495 : node495.valid ![0,2,0,1,2,0,0,0] ![5,2,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid483,valid494⟩
def node496 : Tree := (.bad r81)
theorem valid496 : node496.valid ![0,2,0,1,2,0,0,3] ![5,2,0,1,7,4,3,3]=true := by decide +kernel
def node497 : Tree := .branch 7 3 node495 node496
theorem valid497 : node497.valid ![0,2,0,1,2,0,0,0] ![5,2,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid495,valid496⟩
def node498 : Tree := .branch 4 2 node482 node497
theorem valid498 : node498.valid ![0,2,0,1,1,0,0,0] ![5,2,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid482,valid497⟩
def node499 : Tree := (.bad r80)
theorem valid499 : node499.valid ![0,2,0,1,1,5,0,0] ![5,2,0,1,7,5,3,3]=true := by decide +kernel
def node500 : Tree := .branch 5 5 node498 node499
theorem valid500 : node500.valid ![0,2,0,1,1,0,0,0] ![5,2,0,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid498,valid499⟩
def node501 : Tree := (.bad r75)
theorem valid501 : node501.valid ![0,2,0,1,1,0,4,0] ![5,2,0,1,7,5,4,3]=true := by decide +kernel
def node502 : Tree := .branch 6 4 node500 node501
theorem valid502 : node502.valid ![0,2,0,1,1,0,0,0] ![5,2,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid500,valid501⟩
def node503 : Tree := .branch 4 1 node481 node502
theorem valid503 : node503.valid ![0,2,0,1,0,0,0,0] ![5,2,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid481,valid502⟩
def node504 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r72))) (.bad r71))) (.bad r10)) (.bad r70))) (.bad r68)))
theorem valid504 : node504.valid ![0,3,0,1,0,0,0,0] ![0,3,0,1,0,5,4,3]=true := by decide +kernel
def node505 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r72))) (.bad r71))) (.bad r10)) (.bad r70))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71)))) (.bad r10)) (.bad r70)))) (.bad r68)))
theorem valid505 : node505.valid ![1,3,0,1,0,0,0,0] ![5,3,0,1,0,5,4,3]=true := by decide +kernel
def node506 : Tree := .branch 0 1 node504 node505
theorem valid506 : node506.valid ![0,3,0,1,0,0,0,0] ![5,3,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid504,valid505⟩
def node507 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24)))
theorem valid507 : node507.valid ![0,3,0,1,1,0,0,0] ![0,3,0,1,1,4,3,3]=true := by decide +kernel
def node508 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r26)) (.bad r30))) (.bad r79))) (.bad r78))) (.bad r24))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 4 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22)))) (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r27)) (.bad r79))) (.bad r78))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r78)))) (.bad r24))))
theorem valid508 : node508.valid ![1,3,0,1,1,0,0,0] ![5,3,0,1,1,4,3,3]=true := by decide +kernel
def node509 : Tree := .branch 0 1 node507 node508
theorem valid509 : node509.valid ![0,3,0,1,1,0,0,0] ![5,3,0,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid507,valid508⟩
def node510 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 6 1 .skip (.bad r93)) (.bad r1046))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90))) (.bad r49)) (.bad r86)))
theorem valid510 : node510.valid ![0,3,0,1,2,0,0,0] ![0,3,0,1,7,4,3,2]=true := by decide +kernel
def node511 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))) (.bad r37)))
theorem valid511 : node511.valid ![1,3,0,1,2,0,0,0] ![1,3,0,1,2,4,3,2]=true := by decide +kernel
def node512 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r84))) (.bad r83))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r84))) (.bad r83))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r39))) (.branch 6 1 (.branch 7 1 .skip (.bad r84)) (.bad r85))) (.bad r38)) (.bad r83))))) (.bad r4595))) (.bad r37)))
theorem valid512 : node512.valid ![2,3,0,1,2,0,0,0] ![5,3,0,1,2,4,3,2]=true := by decide +kernel
def node513 : Tree := .branch 0 2 node511 node512
theorem valid513 : node513.valid ![1,3,0,1,2,0,0,0] ![5,3,0,1,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid511,valid512⟩
def node514 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r91))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r96))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r1046))) (.bad r57)) (.bad r94))) (.bad r92)) (.bad r90)))
theorem valid514 : node514.valid ![1,3,0,1,3,0,0,0] ![1,3,0,1,7,3,2,2]=true := by decide +kernel
def node515 : Tree := (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r89))) (.bad r45)) (.bad r88))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r57)) (.bad r93)) (.bad r96))) (.bad r94))) (.branch 6 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r53)) (.bad r58))) (.bad r95)) (.bad r91))) (.bad r92)) (.bad r90)))
theorem valid515 : node515.valid ![2,3,0,1,3,0,0,0] ![2,3,0,1,6,3,2,2]=true := by decide +kernel
def node516 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r89))) (.branch 5 2 (.branch 7 1 .skip (.bad r87)) (.bad r4596))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r1046)))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r4598))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r4597)))
theorem valid516 : node516.valid ![3,3,0,1,3,0,0,0] ![5,3,0,1,6,3,2,2]=true := by decide +kernel
def node517 : Tree := .branch 0 3 node515 node516
theorem valid517 : node517.valid ![2,3,0,1,3,0,0,0] ![5,3,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid515,valid516⟩
def node518 : Tree := (.bad r3776)
theorem valid518 : node518.valid ![2,3,0,1,7,0,0,0] ![5,3,0,1,7,3,2,2]=true := by decide +kernel
def node519 : Tree := .branch 4 7 node517 node518
theorem valid519 : node519.valid ![2,3,0,1,3,0,0,0] ![5,3,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid517,valid518⟩
def node520 : Tree := .branch 0 2 node514 node519
theorem valid520 : node520.valid ![1,3,0,1,3,0,0,0] ![5,3,0,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid514,valid519⟩
def node521 : Tree := (.bad r49)
theorem valid521 : node521.valid ![1,3,0,1,3,4,0,0] ![5,3,0,1,7,4,2,2]=true := by decide +kernel
def node522 : Tree := .branch 5 4 node520 node521
theorem valid522 : node522.valid ![1,3,0,1,3,0,0,0] ![5,3,0,1,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid520,valid521⟩
def node523 : Tree := (.bad r86)
theorem valid523 : node523.valid ![1,3,0,1,3,0,3,0] ![5,3,0,1,7,4,3,2]=true := by decide +kernel
def node524 : Tree := .branch 6 3 node522 node523
theorem valid524 : node524.valid ![1,3,0,1,3,0,0,0] ![5,3,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid522,valid523⟩
def node525 : Tree := .branch 4 3 node513 node524
theorem valid525 : node525.valid ![1,3,0,1,2,0,0,0] ![5,3,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid513,valid524⟩
def node526 : Tree := .branch 0 1 node510 node525
theorem valid526 : node526.valid ![0,3,0,1,2,0,0,0] ![5,3,0,1,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid510,valid525⟩
def node527 : Tree := (.bad r81)
theorem valid527 : node527.valid ![0,3,0,1,2,0,0,3] ![5,3,0,1,7,4,3,3]=true := by decide +kernel
def node528 : Tree := .branch 7 3 node526 node527
theorem valid528 : node528.valid ![0,3,0,1,2,0,0,0] ![5,3,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid526,valid527⟩
def node529 : Tree := .branch 4 2 node509 node528
theorem valid529 : node529.valid ![0,3,0,1,1,0,0,0] ![5,3,0,1,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid509,valid528⟩
def node530 : Tree := (.bad r80)
theorem valid530 : node530.valid ![0,3,0,1,1,5,0,0] ![5,3,0,1,7,5,3,3]=true := by decide +kernel
def node531 : Tree := .branch 5 5 node529 node530
theorem valid531 : node531.valid ![0,3,0,1,1,0,0,0] ![5,3,0,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid529,valid530⟩
def node532 : Tree := (.bad r75)
theorem valid532 : node532.valid ![0,3,0,1,1,0,4,0] ![5,3,0,1,7,5,4,3]=true := by decide +kernel
def node533 : Tree := .branch 6 4 node531 node532
theorem valid533 : node533.valid ![0,3,0,1,1,0,0,0] ![5,3,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid531,valid532⟩
def node534 : Tree := .branch 4 1 node506 node533
theorem valid534 : node534.valid ![0,3,0,1,0,0,0,0] ![5,3,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid506,valid533⟩
def node535 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71))) (.bad r10)) (.bad r70))) (.bad r68)))
theorem valid535 : node535.valid ![0,4,0,1,0,0,0,0] ![0,4,0,1,0,5,4,3]=true := by decide +kernel
def node536 : Tree := (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4))))
theorem valid536 : node536.valid ![1,4,0,1,0,0,0,0] ![5,4,0,1,0,0,4,3]=true := by decide +kernel
def node537 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71))) (.bad r10)) (.bad r70))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r72))) (.bad r71))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r72))) (.bad r71)) (.bad r4688)))) (.bad r10)) (.bad r70)))) (.bad r68))
theorem valid537 : node537.valid ![1,4,0,1,0,1,0,0] ![5,4,0,1,0,5,4,3]=true := by decide +kernel
def node538 : Tree := .branch 5 1 node536 node537
theorem valid538 : node538.valid ![1,4,0,1,0,0,0,0] ![5,4,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid536,valid537⟩
def node539 : Tree := .branch 0 1 node535 node538
theorem valid539 : node539.valid ![0,4,0,1,0,0,0,0] ![5,4,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid535,valid538⟩

end
end Profile61

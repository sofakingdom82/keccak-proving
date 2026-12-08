import Profile60Boxes5
import Profile60Rows0
import Profile60Rows11
import Profile60Rows12
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows21
import Profile60Rows3
import Profile60Rows4
import Profile60Rows5
import Profile60Rows6
import Profile60Rows7
import Profile60Rows8
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node540 : Tree := .branch 4 4 node538 node539
theorem valid540 : node540.valid ![1,0,1,6,0,0,0] ![5,0,1,10,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid538,valid539⟩
def node541 : Tree := (.bad r76)
theorem valid541 : node541.valid ![1,0,1,6,0,3,0] ![5,0,1,10,4,3,2]=true := by decide +kernel
def node542 : Tree := .branch 5 3 node540 node541
theorem valid542 : node542.valid ![1,0,1,6,0,0,0] ![5,0,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid540,valid541⟩
def node543 : Tree := .branch 3 6 node533 node542
theorem valid543 : node543.valid ![1,0,1,5,0,0,0] ![5,0,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid533,valid542⟩
def node544 : Tree := .branch 0 1 node532 node543
theorem valid544 : node544.valid ![0,0,1,5,0,0,0] ![5,0,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid532,valid543⟩
def node545 : Tree := .branch 3 5 node531 node544
theorem valid545 : node545.valid ![0,0,1,4,0,0,0] ![5,0,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid531,valid544⟩
def node546 : Tree := (.bad r120)
theorem valid546 : node546.valid ![0,0,1,4,5,0,0] ![5,0,1,10,5,3,2]=true := by decide +kernel
def node547 : Tree := .branch 4 5 node545 node546
theorem valid547 : node547.valid ![0,0,1,4,0,0,0] ![5,0,1,10,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid545,valid546⟩
def node548 : Tree := (.bad r61)
theorem valid548 : node548.valid ![0,0,1,4,0,4,0] ![5,0,1,10,5,4,2]=true := by decide +kernel
def node549 : Tree := .branch 5 4 node547 node548
theorem valid549 : node549.valid ![0,0,1,4,0,0,0] ![5,0,1,10,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid547,valid548⟩
def node550 : Tree := (.bad r117)
theorem valid550 : node550.valid ![0,0,1,4,0,0,3] ![5,0,1,10,5,4,3]=true := by decide +kernel
def node551 : Tree := .branch 6 3 node549 node550
theorem valid551 : node551.valid ![0,0,1,4,0,0,0] ![5,0,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid549,valid550⟩
def node552 : Tree := .branch 3 4 node530 node551
theorem valid552 : node552.valid ![0,0,1,3,0,0,0] ![5,0,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid530,valid551⟩
def node553 : Tree := (.bad r59)
theorem valid553 : node553.valid ![0,0,1,3,6,0,0] ![5,0,1,10,6,4,3]=true := by decide +kernel
def node554 : Tree := .branch 4 6 node552 node553
theorem valid554 : node554.valid ![0,0,1,3,0,0,0] ![5,0,1,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid552,valid553⟩
def node555 : Tree := .branch 3 3 node527 node554
theorem valid555 : node555.valid ![0,0,1,2,0,0,0] ![5,0,1,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid527,valid554⟩
def node556 : Tree := (.bad r40)
theorem valid556 : node556.valid ![0,0,1,2,0,5,0] ![5,0,1,10,6,5,3]=true := by decide +kernel
def node557 : Tree := .branch 5 5 node555 node556
theorem valid557 : node557.valid ![0,0,1,2,0,0,0] ![5,0,1,10,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid555,valid556⟩
def node558 : Tree := (.bad r38)
theorem valid558 : node558.valid ![0,0,1,2,0,0,4] ![5,0,1,10,6,5,4]=true := by decide +kernel
def node559 : Tree := .branch 6 4 node557 node558
theorem valid559 : node559.valid ![0,0,1,2,0,0,0] ![5,0,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid557,valid558⟩
def node560 : Tree := .branch 3 2 node526 node559
theorem valid560 : node560.valid ![0,0,1,1,0,0,0] ![5,0,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid526,valid559⟩
def node561 : Tree := (.bad r107)
theorem valid561 : node561.valid ![0,0,1,1,7,0,0] ![5,0,1,10,7,5,4]=true := by decide +kernel
def node562 : Tree := .branch 4 7 node560 node561
theorem valid562 : node562.valid ![0,0,1,1,0,0,0] ![5,0,1,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid560,valid561⟩
def node563 : Tree := .branch 3 1 node517 node562
theorem valid563 : node563.valid ![0,0,1,0,0,0,0] ![5,0,1,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid517,valid562⟩
def node564 : Tree := (.branch 6 2 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r1))))
theorem valid564 : node564.valid ![0,1,1,0,0,0,0] ![5,1,1,0,0,5,4]=true := by decide +kernel
def node565 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r7))))
theorem valid565 : node565.valid ![0,1,1,0,1,0,0] ![5,1,1,0,1,4,3]=true := by decide +kernel
def node566 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid566 : node566.valid ![0,1,1,0,2,0,0] ![0,1,1,0,7,4,3]=true := by decide +kernel
def node567 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.bad r18))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23))) (.bad r101))) (.bad r19)) (.bad r100)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid567 : node567.valid ![1,1,1,0,2,0,0] ![5,1,1,0,7,4,3]=true := by decide +kernel
def node568 : Tree := .branch 0 1 node566 node567
theorem valid568 : node568.valid ![0,1,1,0,2,0,0] ![5,1,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid566,valid567⟩
def node569 : Tree := .branch 4 2 node565 node568
theorem valid569 : node569.valid ![0,1,1,0,1,0,0] ![5,1,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid565,valid568⟩
def node570 : Tree := (.bad r97)
theorem valid570 : node570.valid ![0,1,1,0,1,5,0] ![5,1,1,0,7,5,3]=true := by decide +kernel
def node571 : Tree := .branch 5 5 node569 node570
theorem valid571 : node571.valid ![0,1,1,0,1,0,0] ![5,1,1,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid569,valid570⟩
def node572 : Tree := (.bad r96)
theorem valid572 : node572.valid ![0,1,1,0,1,0,4] ![5,1,1,0,7,5,4]=true := by decide +kernel
def node573 : Tree := .branch 6 4 node571 node572
theorem valid573 : node573.valid ![0,1,1,0,1,0,0] ![5,1,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid571,valid572⟩
def node574 : Tree := .branch 4 1 node564 node573
theorem valid574 : node574.valid ![0,1,1,0,0,0,0] ![5,1,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid564,valid573⟩
def node575 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r4))) (.bad r1))))
theorem valid575 : node575.valid ![0,2,1,0,0,0,0] ![5,2,1,0,0,5,4]=true := by decide +kernel
def node576 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))))
theorem valid576 : node576.valid ![0,2,1,0,1,0,0] ![5,2,1,0,1,4,3]=true := by decide +kernel
def node577 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid577 : node577.valid ![0,2,1,0,2,0,0] ![0,2,1,0,7,4,3]=true := by decide +kernel
def node578 : Tree := (.branch 4 3 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r10)) (.bad r98)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23))) (.bad r101))) (.bad r19)) (.bad r100))) (.bad r18))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r16))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23))) (.bad r101))) (.bad r19)) (.bad r100))) (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r101))) (.branch 4 6 (.branch 6 1 .skip (.bad r20)) (.bad r2579))) (.bad r19)) (.bad r100)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid578 : node578.valid ![1,2,1,0,2,0,0] ![5,2,1,0,7,4,3]=true := by decide +kernel
def node579 : Tree := .branch 0 1 node577 node578
theorem valid579 : node579.valid ![0,2,1,0,2,0,0] ![5,2,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid577,valid578⟩
def node580 : Tree := .branch 4 2 node576 node579
theorem valid580 : node580.valid ![0,2,1,0,1,0,0] ![5,2,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid576,valid579⟩
def node581 : Tree := (.bad r97)
theorem valid581 : node581.valid ![0,2,1,0,1,5,0] ![5,2,1,0,7,5,3]=true := by decide +kernel
def node582 : Tree := .branch 5 5 node580 node581
theorem valid582 : node582.valid ![0,2,1,0,1,0,0] ![5,2,1,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid580,valid581⟩
def node583 : Tree := (.bad r96)
theorem valid583 : node583.valid ![0,2,1,0,1,0,4] ![5,2,1,0,7,5,4]=true := by decide +kernel
def node584 : Tree := .branch 6 4 node582 node583
theorem valid584 : node584.valid ![0,2,1,0,1,0,0] ![5,2,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid582,valid583⟩
def node585 : Tree := .branch 4 1 node575 node584
theorem valid585 : node585.valid ![0,2,1,0,0,0,0] ![5,2,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid575,valid584⟩
def node586 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))) (.bad r4))) (.bad r1))))
theorem valid586 : node586.valid ![0,3,1,0,0,0,0] ![5,3,1,0,0,5,4]=true := by decide +kernel
def node587 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid587 : node587.valid ![0,3,1,0,1,0,0] ![5,3,1,0,1,4,3]=true := by decide +kernel
def node588 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r16))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r580))) (.bad r19)) (.bad r100))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid588 : node588.valid ![0,3,1,0,2,0,0] ![0,3,1,0,7,4,3]=true := by decide +kernel
def node589 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r98))))
theorem valid589 : node589.valid ![1,3,1,0,2,0,0] ![5,3,1,0,2,4,3]=true := by decide +kernel
def node590 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r580))) (.bad r19)) (.bad r100))) (.bad r18))) (.branch 4 7 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r14)))) (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r16)) (.bad r17)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 (.branch 6 2 .skip (.bad r19)) (.bad r20)) (.bad r101))) (.bad r100))) (.bad r18))) (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r99)))) (.bad r2626))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r580)))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r101))) (.bad r18)) (.bad r2627)))) (.bad r2155))) (.bad r15)) (.bad r13))
theorem valid590 : node590.valid ![1,3,1,0,3,0,0] ![5,3,1,0,7,4,3]=true := by decide +kernel
def node591 : Tree := .branch 4 3 node589 node590
theorem valid591 : node591.valid ![1,3,1,0,2,0,0] ![5,3,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid589,valid590⟩
def node592 : Tree := .branch 0 1 node588 node591
theorem valid592 : node592.valid ![0,3,1,0,2,0,0] ![5,3,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid588,valid591⟩
def node593 : Tree := .branch 4 2 node587 node592
theorem valid593 : node593.valid ![0,3,1,0,1,0,0] ![5,3,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid587,valid592⟩
def node594 : Tree := (.bad r97)
theorem valid594 : node594.valid ![0,3,1,0,1,5,0] ![5,3,1,0,7,5,3]=true := by decide +kernel
def node595 : Tree := .branch 5 5 node593 node594
theorem valid595 : node595.valid ![0,3,1,0,1,0,0] ![5,3,1,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid593,valid594⟩
def node596 : Tree := (.bad r96)
theorem valid596 : node596.valid ![0,3,1,0,1,0,4] ![5,3,1,0,7,5,4]=true := by decide +kernel
def node597 : Tree := .branch 6 4 node595 node596
theorem valid597 : node597.valid ![0,3,1,0,1,0,0] ![5,3,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid595,valid596⟩
def node598 : Tree := .branch 4 1 node586 node597
theorem valid598 : node598.valid ![0,3,1,0,0,0,0] ![5,3,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid586,valid597⟩
def node599 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 4 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r3)) (.bad r4))) (.bad r95))) (.bad r1))))
theorem valid599 : node599.valid ![0,4,1,0,0,0,0] ![5,4,1,0,0,5,4]=true := by decide +kernel
def node600 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7)))) (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r699))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 3 (.branch 6 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r18)) (.bad r580))) (.bad r700))) (.bad r13))) (.bad r698)))
theorem valid600 : node600.valid ![0,4,1,0,1,0,0] ![0,4,1,0,6,4,3]=true := by decide +kernel
def node601 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid601 : node601.valid ![1,4,1,0,1,0,0] ![5,4,1,0,1,4,3]=true := by decide +kernel
def node602 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r699))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r100))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r101))) (.bad r18)) (.bad r700))) (.bad r13))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r98)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r699))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r580)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r2223))) (.bad r700))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r580)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r2223))) (.bad r700)))) (.bad r13)) (.bad r2222)))) (.bad r698))
theorem valid602 : node602.valid ![1,4,1,0,2,0,0] ![5,4,1,0,6,4,3]=true := by decide +kernel
def node603 : Tree := .branch 4 2 node601 node602
theorem valid603 : node603.valid ![1,4,1,0,1,0,0] ![5,4,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid601,valid602⟩
def node604 : Tree := .branch 0 1 node600 node603
theorem valid604 : node604.valid ![0,4,1,0,1,0,0] ![5,4,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid600,valid603⟩
def node605 : Tree := (.bad r97)
theorem valid605 : node605.valid ![0,4,1,0,1,5,0] ![5,4,1,0,6,5,3]=true := by decide +kernel
def node606 : Tree := .branch 5 5 node604 node605
theorem valid606 : node606.valid ![0,4,1,0,1,0,0] ![5,4,1,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid604,valid605⟩
def node607 : Tree := (.bad r96)
theorem valid607 : node607.valid ![0,4,1,0,1,0,4] ![5,4,1,0,6,5,4]=true := by decide +kernel
def node608 : Tree := .branch 6 4 node606 node607
theorem valid608 : node608.valid ![0,4,1,0,1,0,0] ![5,4,1,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid606,valid607⟩
def node609 : Tree := .branch 4 1 node599 node608
theorem valid609 : node609.valid ![0,4,1,0,0,0,0] ![5,4,1,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid599,valid608⟩
def node610 : Tree := (.branch 1 6 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r817))) (.bad r1)))) (.branch 5 1 (.branch 6 4 .skip (.branch 1 8 .skip (.branch 1 9 .skip (.bad r1262)))) (.branch 6 4 (.branch 1 7 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r4))) (.bad r817))) (.branch 5 2 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1159))) (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 5 4 (.branch 5 3 .skip (.branch 6 2 .skip (.bad r817))) (.bad r929))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 10 .skip (.bad r1389)) (.bad r817))) (.bad r929))) (.bad r1135))) (.bad r95)))) (.bad r1))))
theorem valid610 : node610.valid ![0,5,1,0,0,0,0] ![0,10,1,0,0,5,4]=true := by decide +kernel
def node611 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 0 2 (.branch 5 5 .skip (.bad r4)) (.bad r2291))) (.bad r817))) (.bad r95))) (.bad r1))))
theorem valid611 : node611.valid ![1,5,1,0,0,0,0] ![5,5,1,0,0,5,4]=true := by decide +kernel
def node612 : Tree := (.branch 6 1 .skip (.branch 5 4 (.branch 1 7 (.branch 6 3 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 4 .skip (.bad r1))) (.bad r95))) (.branch 6 4 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r817)))) (.branch 6 3 (.branch 5 2 .skip (.branch 5 3 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1389))) (.branch 6 2 (.branch 1 10 .skip (.bad r1390)) (.bad r817)))) (.bad r1159)))) (.bad r1806))) (.bad r929)))
theorem valid612 : node612.valid ![1,6,1,0,0,0,0] ![1,10,1,0,0,4,4]=true := by decide +kernel
def node613 : Tree := (.branch 1 10 (.branch 5 1 (.branch 6 4 .skip (.branch 1 7 .skip (.bad r1806))) (.branch 6 4 (.branch 0 3 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 7 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r95))) (.branch 5 2 (.branch 1 9 .skip (.branch 6 3 .skip (.bad r1159))) (.branch 6 3 (.branch 1 9 .skip (.bad r1931)) (.bad r95)))) (.bad r817))) (.bad r929))) (.branch 1 9 (.branch 6 1 .skip (.branch 5 4 (.branch 0 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 1 8 .skip (.bad r1159)) (.bad r95))) (.bad r817))) (.branch 1 8 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r95)) (.bad r4047))) (.bad r817))) .skip)) (.bad r929))) .skip)) (.bad r1))) .skip)
theorem valid613 : node613.valid ![2,6,1,0,0,0,0] ![5,10,1,0,0,4,4]=true := by decide +kernel
def node614 : Tree := .branch 0 2 node612 node613
theorem valid614 : node614.valid ![1,6,1,0,0,0,0] ![5,10,1,0,0,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid612,valid613⟩
def node615 : Tree := (.bad r1736)
theorem valid615 : node615.valid ![1,6,1,0,0,5,0] ![5,10,1,0,0,5,4]=true := by decide +kernel
def node616 : Tree := .branch 5 5 node614 node615
theorem valid616 : node616.valid ![1,6,1,0,0,0,0] ![5,10,1,0,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid614,valid615⟩
def node617 : Tree := .branch 1 6 node611 node616
theorem valid617 : node617.valid ![1,5,1,0,0,0,0] ![5,10,1,0,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid611,valid616⟩
def node618 : Tree := .branch 0 1 node610 node617
theorem valid618 : node618.valid ![0,5,1,0,0,0,0] ![5,10,1,0,0,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid610,valid617⟩
def node619 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8)))) (.branch 5 4 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r699))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r580)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r820))) (.bad r700))) (.bad r13)) (.bad r819))) (.bad r698)))
theorem valid619 : node619.valid ![0,5,1,0,1,0,0] ![0,5,1,0,6,4,3]=true := by decide +kernel
def node620 : Tree := (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r930))) (.branch 5 4 (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r818))) (.bad r930))) (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1391)) (.bad r818))) (.bad r930))) (.bad r1136)))) (.bad r1052)))
theorem valid620 : node620.valid ![0,6,1,0,1,0,0] ![0,10,1,0,1,4,3]=true := by decide +kernel
def node621 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r932))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r820))) (.bad r700))) (.bad r819)))
theorem valid621 : node621.valid ![0,6,1,0,2,0,0] ![0,6,1,0,6,3,2]=true := by decide +kernel
def node622 : Tree := (.branch 4 3 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1053))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1286))) (.bad r1053))) (.bad r1137)))) (.branch 6 2 (.branch 5 3 (.branch 1 8 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r699))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r1031))) (.branch 4 5 (.branch 6 1 .skip (.bad r820)) (.bad r932))) (.bad r1030))) (.branch 4 6 (.branch 6 1 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1288))) (.branch 5 2 (.branch 1 10 .skip (.bad r1393)) (.bad r1030))) (.bad r932))) (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1287))) (.branch 1 9 (.branch 5 1 .skip (.bad r820)) (.bad r1289))) (.bad r699)) (.bad r1031))) (.bad r1160))) (.bad r819)) (.bad r1054)))
theorem valid622 : node622.valid ![0,7,1,0,2,0,0] ![0,10,1,0,6,3,2]=true := by decide +kernel
def node623 : Tree := .branch 1 7 node621 node622
theorem valid623 : node623.valid ![0,6,1,0,2,0,0] ![0,10,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid621,valid622⟩
def node624 : Tree := (.bad r698)
theorem valid624 : node624.valid ![0,6,1,0,2,4,0] ![0,10,1,0,6,4,2]=true := by decide +kernel
def node625 : Tree := .branch 5 4 node623 node624
theorem valid625 : node625.valid ![0,6,1,0,2,0,0] ![0,10,1,0,6,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid623,valid624⟩
def node626 : Tree := (.bad r931)
theorem valid626 : node626.valid ![0,6,1,0,2,0,3] ![0,10,1,0,6,4,3]=true := by decide +kernel
def node627 : Tree := .branch 6 3 node625 node626
theorem valid627 : node627.valid ![0,6,1,0,2,0,0] ![0,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid625,valid626⟩
def node628 : Tree := .branch 4 2 node620 node627
theorem valid628 : node628.valid ![0,6,1,0,1,0,0] ![0,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid620,valid627⟩
def node629 : Tree := .branch 1 6 node619 node628
theorem valid629 : node629.valid ![0,5,1,0,1,0,0] ![0,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid619,valid628⟩

end
end Profile60

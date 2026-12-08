import Profile61Boxes5
import Profile61Rows0
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows25
import Profile61Rows26
import Profile61Rows30
import Profile61Rows32
import Profile61Rows35
import Profile61Rows37
import Profile61Rows38
import Profile61Rows6
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node540 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r27)) (.bad r79))) (.bad r78))) (.bad r24)))
theorem valid540 : node540.valid ![0,4,0,1,1,0,0,0] ![0,4,0,1,1,4,3,3]=true := by decide +kernel
def node541 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r38)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r1247))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r1046))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r1249))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r1248))) (.bad r86))) (.bad r1246)) (.bad r81))
theorem valid541 : node541.valid ![0,4,0,1,2,0,0,0] ![0,4,0,1,6,4,3,3]=true := by decide +kernel
def node542 : Tree := .branch 4 2 node540 node541
theorem valid542 : node542.valid ![0,4,0,1,1,0,0,0] ![0,4,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid540,valid541⟩
def node543 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r78))) (.bad r24))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r26)) (.bad r29))) (.bad r31))) (.bad r27)) (.bad r78))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r4691))) (.bad r78))) (.bad r4690))) (.bad r24))))
theorem valid543 : node543.valid ![1,4,0,1,1,0,0,0] ![5,4,0,1,1,4,3,3]=true := by decide +kernel
def node544 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r1247))) (.bad r45)) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 5 1 (.branch 4 6 .skip (.bad r95)) (.bad r1249))) (.branch 7 1 (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r54)) (.bad r93))) (.bad r96)) (.bad r91))) (.bad r92)) (.bad r90)) (.bad r1248))) (.bad r86)))
theorem valid544 : node544.valid ![1,4,0,1,2,0,0,0] ![1,4,0,1,6,3,3,2]=true := by decide +kernel
def node545 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r38)) (.bad r39)) (.bad r84))) (.bad r83))) (.bad r37))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r82)))) (.bad r4692))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r4693))))
theorem valid545 : node545.valid ![2,4,0,1,2,0,0,0] ![5,4,0,1,2,3,3,2]=true := by decide +kernel
def node546 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r1046)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1249)) (.bad r3891))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r3890))) (.bad r90)) (.bad r1248)))
theorem valid546 : node546.valid ![2,4,0,1,3,0,0,0] ![2,4,0,1,6,2,2,2]=true := by decide +kernel
def node547 : Tree := (.branch 4 4 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r87))) (.branch 6 1 (.branch 7 1 .skip (.bad r89)) (.bad r1247))) (.bad r45)) (.bad r88))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.bad r6829)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r1046)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1249)) (.bad r3891))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r3890))) (.bad r90)) (.bad r1248)))
theorem valid547 : node547.valid ![3,4,0,1,3,0,0,0] ![5,4,0,1,6,2,2,2]=true := by decide +kernel
def node548 : Tree := .branch 0 3 node546 node547
theorem valid548 : node548.valid ![2,4,0,1,3,0,0,0] ![5,4,0,1,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid546,valid547⟩
def node549 : Tree := (.bad r86)
theorem valid549 : node549.valid ![2,4,0,1,3,0,3,0] ![5,4,0,1,6,2,3,2]=true := by decide +kernel
def node550 : Tree := .branch 6 3 node548 node549
theorem valid550 : node550.valid ![2,4,0,1,3,0,0,0] ![5,4,0,1,6,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid548,valid549⟩
def node551 : Tree := (.bad r3889)
theorem valid551 : node551.valid ![2,4,0,1,3,3,0,0] ![5,4,0,1,6,3,3,2]=true := by decide +kernel
def node552 : Tree := .branch 5 3 node550 node551
theorem valid552 : node552.valid ![2,4,0,1,3,0,0,0] ![5,4,0,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid550,valid551⟩
def node553 : Tree := .branch 4 3 node545 node552
theorem valid553 : node553.valid ![2,4,0,1,2,0,0,0] ![5,4,0,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid545,valid552⟩
def node554 : Tree := .branch 0 2 node544 node553
theorem valid554 : node554.valid ![1,4,0,1,2,0,0,0] ![5,4,0,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid544,valid553⟩
def node555 : Tree := (.bad r1246)
theorem valid555 : node555.valid ![1,4,0,1,2,4,0,0] ![5,4,0,1,6,4,3,2]=true := by decide +kernel
def node556 : Tree := .branch 5 4 node554 node555
theorem valid556 : node556.valid ![1,4,0,1,2,0,0,0] ![5,4,0,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid554,valid555⟩
def node557 : Tree := (.bad r81)
theorem valid557 : node557.valid ![1,4,0,1,2,0,0,3] ![5,4,0,1,6,4,3,3]=true := by decide +kernel
def node558 : Tree := .branch 7 3 node556 node557
theorem valid558 : node558.valid ![1,4,0,1,2,0,0,0] ![5,4,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid556,valid557⟩
def node559 : Tree := .branch 4 2 node543 node558
theorem valid559 : node559.valid ![1,4,0,1,1,0,0,0] ![5,4,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid543,valid558⟩
def node560 : Tree := .branch 0 1 node542 node559
theorem valid560 : node560.valid ![0,4,0,1,1,0,0,0] ![5,4,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid542,valid559⟩
def node561 : Tree := (.bad r80)
theorem valid561 : node561.valid ![0,4,0,1,1,5,0,0] ![5,4,0,1,6,5,3,3]=true := by decide +kernel
def node562 : Tree := .branch 5 5 node560 node561
theorem valid562 : node562.valid ![0,4,0,1,1,0,0,0] ![5,4,0,1,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid560,valid561⟩
def node563 : Tree := (.bad r75)
theorem valid563 : node563.valid ![0,4,0,1,1,0,4,0] ![5,4,0,1,6,5,4,3]=true := by decide +kernel
def node564 : Tree := .branch 6 4 node562 node563
theorem valid564 : node564.valid ![0,4,0,1,1,0,0,0] ![5,4,0,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid562,valid563⟩
def node565 : Tree := .branch 4 1 node539 node564
theorem valid565 : node565.valid ![0,4,0,1,0,0,0,0] ![5,4,0,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid539,valid564⟩
def node566 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4)))) (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r1458))) (.bad r71)) (.bad r1457))) (.bad r10)) (.bad r70))) (.bad r68)))
theorem valid566 : node566.valid ![0,5,0,1,0,0,0,0] ![0,5,0,1,0,5,4,3]=true := by decide +kernel
def node567 : Tree := (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 1 7 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.branch 7 1 (.branch 1 9 .skip (.branch 6 4 .skip (.bad r2284))) (.bad r1879)))) (.bad r1661))) (.bad r67)))
theorem valid567 : node567.valid ![0,6,0,1,0,0,0,0] ![0,10,0,1,0,0,4,3]=true := by decide +kernel
def node568 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1458)) (.bad r1663))) (.bad r71)) (.bad r1457))) (.bad r70)))
theorem valid568 : node568.valid ![0,6,0,1,0,1,0,0] ![0,6,0,1,0,5,3,2]=true := by decide +kernel
def node569 : Tree := (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 1 8 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2285))) (.bad r2066)))) (.bad r1880))) (.branch 6 3 (.branch 1 8 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r1458))) (.branch 5 4 (.branch 7 1 .skip (.bad r72)) (.bad r1663))) (.bad r71)) (.bad r1457))) (.branch 5 5 (.branch 1 9 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r2067))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r72))) (.branch 6 1 (.branch 7 1 .skip (.bad r1458)) (.bad r1663))) (.bad r71)) (.bad r1457))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1457)) (.bad r1663)))) (.branch 6 1 (.branch 5 4 .skip (.bad r1458)) (.bad r2067))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2463))) (.branch 5 3 (.branch 7 1 .skip (.bad r2067)) (.bad r2464))) (.bad r2462))) (.bad r2286))) (.bad r2068))) (.bad r70)))
theorem valid569 : node569.valid ![0,7,0,1,0,1,0,0] ![0,10,0,1,0,5,3,2]=true := by decide +kernel
def node570 : Tree := .branch 1 7 node568 node569
theorem valid570 : node570.valid ![0,6,0,1,0,1,0,0] ![0,10,0,1,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid568,valid569⟩
def node571 : Tree := (.bad r68)
theorem valid571 : node571.valid ![0,6,0,1,0,1,4,0] ![0,10,0,1,0,5,4,2]=true := by decide +kernel
def node572 : Tree := .branch 6 4 node570 node571
theorem valid572 : node572.valid ![0,6,0,1,0,1,0,0] ![0,10,0,1,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid570,valid571⟩
def node573 : Tree := (.bad r1662)
theorem valid573 : node573.valid ![0,6,0,1,0,1,0,3] ![0,10,0,1,0,5,4,3]=true := by decide +kernel
def node574 : Tree := .branch 7 3 node572 node573
theorem valid574 : node574.valid ![0,6,0,1,0,1,0,0] ![0,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid572,valid573⟩
def node575 : Tree := .branch 5 1 node567 node574
theorem valid575 : node575.valid ![0,6,0,1,0,0,0,0] ![0,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid567,valid574⟩
def node576 : Tree := .branch 1 6 node566 node575
theorem valid576 : node576.valid ![0,5,0,1,0,0,0,0] ![0,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid566,valid575⟩
def node577 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 3 (.branch 6 3 .skip (.branch 6 4 (.branch 7 2 .skip (.bad r3)) (.bad r4))) (.bad r67))))
theorem valid577 : node577.valid ![1,5,0,1,0,0,0,0] ![5,5,0,1,0,0,4,3]=true := by decide +kernel
def node578 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r1458))) (.bad r71)) (.bad r1457))) (.bad r10)) (.bad r70))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1458)) (.bad r4012))) (.bad r71)) (.bad r1457))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r1458))) (.branch 5 4 (.branch 7 1 .skip (.bad r72)) (.bad r4012))) (.bad r71)) (.bad r1457)))) (.bad r10)) (.bad r70)))) (.bad r68))
theorem valid578 : node578.valid ![1,5,0,1,0,1,0,0] ![5,5,0,1,0,5,4,3]=true := by decide +kernel
def node579 : Tree := .branch 5 1 node577 node578
theorem valid579 : node579.valid ![1,5,0,1,0,0,0,0] ![5,5,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid577,valid578⟩
def node580 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r1661))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r1458))) (.bad r1457))) (.bad r70))) (.bad r68)) (.bad r1662)))
theorem valid580 : node580.valid ![1,6,0,1,0,0,0,0] ![1,6,0,1,0,4,4,3]=true := by decide +kernel
def node581 : Tree := (.branch 6 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r1661))) (.bad r1879)))) (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3186))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1457)) (.bad r1663)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r1458))) (.bad r70)) (.bad r3187))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1880)) (.bad r3186)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 4 (.branch 5 3 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2462))) (.branch 6 2 (.branch 1 10 .skip (.bad r2464)) (.bad r1457))) (.bad r1663))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 (.branch 5 4 .skip (.bad r1458)) (.bad r3398))) (.bad r2067))) (.bad r3187))) (.bad r2066))) (.bad r1662))) (.bad r3185))
theorem valid581 : node581.valid ![1,7,0,1,0,0,0,0] ![1,10,0,1,0,4,4,3]=true := by decide +kernel
def node582 : Tree := .branch 1 7 node580 node581
theorem valid582 : node582.valid ![1,6,0,1,0,0,0,0] ![1,10,0,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid580,valid581⟩
def node583 : Tree := (.branch 6 1 (.branch 1 9 .skip (.branch 0 3 .skip .skip)) (.branch 7 3 (.branch 0 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 (.branch 1 8 .skip (.branch 6 4 .skip (.bad r3185))) (.bad r4087))) (.bad r1661))) (.branch 1 9 (.branch 6 2 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 (.branch 6 4 .skip (.branch 1 7 .skip (.bad r3185))) (.bad r4087))) (.bad r1661))) .skip)) (.bad r67)))
theorem valid583 : node583.valid ![2,6,0,1,0,0,0,0] ![5,9,0,1,0,0,4,3]=true := by decide +kernel
def node584 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r1458))) (.bad r1457))) (.bad r70))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 6 3 .skip (.bad r2066))) (.bad r3186))) (.bad r1880))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 9 .skip (.bad r3397)) (.bad r1457))) (.bad r1663))) (.branch 5 4 (.branch 6 2 (.branch 5 3 (.branch 1 9 .skip (.branch 6 1 .skip (.bad r2067))) (.branch 6 1 (.branch 1 9 .skip (.bad r3398)) (.bad r72))) (.bad r69)) (.bad r1458))) (.bad r70)) (.bad r3187))))
theorem valid584 : node584.valid ![2,6,0,1,0,1,0,0] ![2,9,0,1,0,4,3,2]=true := by decide +kernel
def node585 : Tree := (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 1 7 .skip (.bad r3186))) (.branch 7 1 (.branch 0 5 (.branch 1 8 .skip (.bad r2066)) (.bad r7061)) (.bad r9)))) (.bad r4088)))
theorem valid585 : node585.valid ![3,6,0,1,0,1,0,0] ![5,8,0,1,0,1,3,2]=true := by decide +kernel
def node586 : Tree := (.branch 1 7 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r72))) (.branch 6 1 (.branch 7 1 .skip (.bad r1458)) (.bad r1663))) (.bad r71)) (.bad r1457))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1457)) (.bad r1663)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r1458))) (.branch 6 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r1458))) (.branch 7 1 (.branch 5 4 .skip (.bad r1663)) (.bad r2067))) (.bad r5027))) (.bad r3187)))
theorem valid586 : node586.valid ![3,6,0,1,0,2,0,0] ![3,8,0,1,0,4,2,2]=true := by decide +kernel
def node587 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1457)) (.bad r1663)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r1458))) (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r1663))) (.bad r6169))) (.bad r6168))) (.branch 1 7 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1457)) (.bad r1663)))) (.branch 6 1 (.branch 5 4 .skip (.bad r1458)) (.bad r7062))) .skip)) (.bad r5983)) .skip)
theorem valid587 : node587.valid ![4,6,0,1,0,2,0,0] ![5,8,0,1,0,4,2,2]=true := by decide +kernel
def node588 : Tree := .branch 0 4 node586 node587
theorem valid588 : node588.valid ![3,6,0,1,0,2,0,0] ![5,8,0,1,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid586,valid587⟩
def node589 : Tree := (.bad r70)
theorem valid589 : node589.valid ![3,6,0,1,0,2,3,0] ![5,8,0,1,0,4,3,2]=true := by decide +kernel
def node590 : Tree := .branch 6 3 node588 node589
theorem valid590 : node590.valid ![3,6,0,1,0,2,0,0] ![5,8,0,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid588,valid589⟩
def node591 : Tree := .branch 5 2 node585 node590
theorem valid591 : node591.valid ![3,6,0,1,0,1,0,0] ![5,8,0,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid585,valid590⟩
def node592 : Tree := .skip
theorem valid592 : node592.valid ![3,9,0,1,0,1,0,0] ![5,9,0,1,0,4,3,2]=true := by decide +kernel
def node593 : Tree := .branch 1 9 node591 node592
theorem valid593 : node593.valid ![3,6,0,1,0,1,0,0] ![5,9,0,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid591,valid592⟩
def node594 : Tree := .branch 0 3 node584 node593
theorem valid594 : node594.valid ![2,6,0,1,0,1,0,0] ![5,9,0,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid584,valid593⟩
def node595 : Tree := (.bad r68)
theorem valid595 : node595.valid ![2,6,0,1,0,1,4,0] ![5,9,0,1,0,4,4,2]=true := by decide +kernel
def node596 : Tree := .branch 6 4 node594 node595
theorem valid596 : node596.valid ![2,6,0,1,0,1,0,0] ![5,9,0,1,0,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid594,valid595⟩
def node597 : Tree := (.bad r1662)
theorem valid597 : node597.valid ![2,6,0,1,0,1,0,3] ![5,9,0,1,0,4,4,3]=true := by decide +kernel
def node598 : Tree := .branch 7 3 node596 node597
theorem valid598 : node598.valid ![2,6,0,1,0,1,0,0] ![5,9,0,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid596,valid597⟩
def node599 : Tree := .branch 5 1 node583 node598
theorem valid599 : node599.valid ![2,6,0,1,0,0,0,0] ![5,9,0,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid583,valid598⟩
def node600 : Tree := .skip
theorem valid600 : node600.valid ![2,10,0,1,0,0,0,0] ![5,10,0,1,0,4,4,3]=true := by decide +kernel
def node601 : Tree := .branch 1 10 node599 node600
theorem valid601 : node601.valid ![2,6,0,1,0,0,0,0] ![5,10,0,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid599,valid600⟩
def node602 : Tree := .branch 0 2 node582 node601
theorem valid602 : node602.valid ![1,6,0,1,0,0,0,0] ![5,10,0,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid582,valid601⟩
def node603 : Tree := (.bad r3059)
theorem valid603 : node603.valid ![1,6,0,1,0,5,0,0] ![5,10,0,1,0,5,4,3]=true := by decide +kernel
def node604 : Tree := .branch 5 5 node602 node603
theorem valid604 : node604.valid ![1,6,0,1,0,0,0,0] ![5,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid602,valid603⟩
def node605 : Tree := .branch 1 6 node579 node604
theorem valid605 : node605.valid ![1,5,0,1,0,0,0,0] ![5,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid579,valid604⟩
def node606 : Tree := .branch 0 1 node576 node605
theorem valid606 : node606.valid ![0,5,0,1,0,0,0,0] ![5,10,0,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid576,valid605⟩
def node607 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1460))) (.bad r78))) (.bad r24)) (.bad r1459)))
theorem valid607 : node607.valid ![0,5,0,1,1,0,0,0] ![0,5,0,1,1,4,3,3]=true := by decide +kernel
def node608 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1461))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r1462))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r1046)))) (.branch 4 5 (.branch 5 1 .skip (.bad r1249)) (.bad r1465))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r1464))) (.bad r90)) (.bad r1248))) (.bad r86)) (.bad r1463))) (.bad r1246)) (.bad r81))
theorem valid608 : node608.valid ![0,5,0,1,2,0,0,0] ![0,5,0,1,6,4,3,3]=true := by decide +kernel
def node609 : Tree := .branch 4 2 node607 node608
theorem valid609 : node609.valid ![0,5,0,1,1,0,0,0] ![0,5,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid607,valid608⟩
def node610 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r1665))) (.bad r78)) (.bad r1664))) (.bad r24)) (.bad r1459)))
theorem valid610 : node610.valid ![0,6,0,1,1,0,0,0] ![0,6,0,1,1,4,3,3]=true := by decide +kernel
def node611 : Tree := (.branch 7 3 (.branch 5 4 (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r1460)) (.bad r1665))) (.bad r1664))) (.bad r1459))) (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2069))) (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2465))) (.bad r2069))) (.bad r2287)))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1664)) (.bad r2071)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 (.branch 1 10 .skip (.bad r2466)) (.bad r77)) (.bad r1460))) (.bad r1665))) (.bad r1459)) (.bad r2070)))) (.bad r1882)) (.bad r1881))
theorem valid611 : node611.valid ![0,7,0,1,1,0,0,0] ![0,10,0,1,1,4,3,3]=true := by decide +kernel
def node612 : Tree := .branch 1 7 node610 node611
theorem valid612 : node612.valid ![0,6,0,1,1,0,0,0] ![0,10,0,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid610,valid611⟩
def node613 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1461))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r1667))) (.bad r1462))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r1669))) (.branch 4 5 (.branch 5 1 .skip (.bad r1249)) (.bad r1465))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r1464))) (.bad r1248))) (.bad r1463)) (.bad r1668)))
theorem valid613 : node613.valid ![0,6,0,1,2,0,0,0] ![0,6,0,1,6,3,2,2]=true := by decide +kernel
def node614 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r1461)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1883))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r1667))) (.bad r1462))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2469)) (.bad r82))) (.bad r1461))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2288))) (.bad r2073))) (.branch 5 2 (.branch 7 1 .skip (.bad r1667)) (.bad r1883))) (.bad r1462)) (.bad r2072))))
theorem valid614 : node614.valid ![0,7,0,1,2,0,0,0] ![0,10,0,1,2,3,2,2]=true := by decide +kernel
def node615 : Tree := (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1247))) (.bad r1885))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1465))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1887))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1249)) (.bad r1464)) (.bad r1669))) (.bad r1886))) (.branch 4 6 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2290))) (.branch 5 2 (.branch 1 10 .skip (.bad r2471)) (.bad r1886))) (.bad r1669))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1465)) (.bad r2291))) (.bad r1885))) (.branch 7 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2289))) (.branch 1 9 (.branch 5 1 .skip (.bad r1464)) (.bad r2292))) (.bad r1247)) (.bad r1887)) (.bad r2074))) (.bad r2075))) (.bad r1463)) (.bad r1668)) (.bad r1884))
theorem valid615 : node615.valid ![0,7,0,1,3,0,0,0] ![0,10,0,1,6,3,2,2]=true := by decide +kernel
def node616 : Tree := .branch 4 3 node614 node615
theorem valid616 : node616.valid ![0,7,0,1,2,0,0,0] ![0,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid614,valid615⟩
def node617 : Tree := .branch 1 7 node613 node616
theorem valid617 : node617.valid ![0,6,0,1,2,0,0,0] ![0,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid613,valid616⟩
def node618 : Tree := (.bad r1246)
theorem valid618 : node618.valid ![0,6,0,1,2,4,0,0] ![0,10,0,1,6,4,2,2]=true := by decide +kernel
def node619 : Tree := .branch 5 4 node617 node618
theorem valid619 : node619.valid ![0,6,0,1,2,0,0,0] ![0,10,0,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid617,valid618⟩
def node620 : Tree := (.bad r81)
theorem valid620 : node620.valid ![0,6,0,1,2,0,0,3] ![0,10,0,1,6,4,2,3]=true := by decide +kernel
def node621 : Tree := .branch 7 3 node619 node620
theorem valid621 : node621.valid ![0,6,0,1,2,0,0,0] ![0,10,0,1,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid619,valid620⟩
def node622 : Tree := (.bad r1666)
theorem valid622 : node622.valid ![0,6,0,1,2,0,3,0] ![0,10,0,1,6,4,3,3]=true := by decide +kernel
def node623 : Tree := .branch 6 3 node621 node622
theorem valid623 : node623.valid ![0,6,0,1,2,0,0,0] ![0,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid621,valid622⟩
def node624 : Tree := .branch 4 2 node612 node623
theorem valid624 : node624.valid ![0,6,0,1,1,0,0,0] ![0,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid612,valid623⟩
def node625 : Tree := .branch 1 6 node609 node624
theorem valid625 : node625.valid ![0,5,0,1,1,0,0,0] ![0,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid609,valid624⟩
def node626 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r1460))) (.bad r78))) (.bad r24)) (.bad r1459))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r4014))) (.bad r78)) (.bad r4013))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r4014))) (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r1460))) (.bad r78)) (.bad r4013)))) (.bad r24)) (.bad r1459))))
theorem valid626 : node626.valid ![1,5,0,1,1,0,0,0] ![5,5,0,1,1,4,3,3]=true := by decide +kernel
def node627 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1461))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r1462))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r2914))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1046)) (.bad r1249)) (.bad r1464))) (.bad r90)) (.bad r1248)) (.bad r2913))) (.bad r86)) (.bad r1463)))
theorem valid627 : node627.valid ![1,5,0,1,2,0,0,0] ![1,5,0,1,6,3,3,2]=true := by decide +kernel
def node628 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1461))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r4016))) (.bad r1462))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r1461)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r4016))) (.bad r1462))))
theorem valid628 : node628.valid ![2,5,0,1,2,0,0,0] ![5,5,0,1,2,3,2,2]=true := by decide +kernel
def node629 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r2914))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r1046)) (.bad r1249)) (.bad r1464))) (.bad r1248)) (.bad r2913))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87)) (.bad r5772))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1465))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r2914))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 0 4 (.branch 4 6 .skip (.bad r1046)) (.bad r5773))) (.bad r1249)) (.bad r1464))) (.bad r1248)) (.bad r2913)))) (.bad r1463)) (.bad r4017))
theorem valid629 : node629.valid ![2,5,0,1,3,0,0,0] ![5,5,0,1,6,3,2,2]=true := by decide +kernel

end
end Profile61

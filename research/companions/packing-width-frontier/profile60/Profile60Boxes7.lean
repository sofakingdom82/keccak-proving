import Profile60Boxes6
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
import Profile60Rows20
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
def node630 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 2 (.branch 5 3 .skip (.bad r7)) (.bad r2292))) (.bad r8))) (.bad r818))))
theorem valid630 : node630.valid ![1,5,1,0,1,0,0] ![5,5,1,0,1,4,3]=true := by decide +kernel
def node631 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r98)))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r580))) (.bad r1650))) (.bad r700)) (.bad r1649))) (.bad r13)) (.bad r819))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r580))) (.bad r1650))) (.bad r700)) (.bad r1649))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r1650))) (.branch 6 1 (.branch 4 5 .skip (.branch 0 4 (.branch 4 6 .skip (.bad r580)) (.bad r3326))) (.bad r820))) (.bad r700)) (.bad r1649)))) (.bad r819))) (.bad r2293))) (.bad r698))
theorem valid631 : node631.valid ![1,5,1,0,2,0,0] ![5,5,1,0,6,4,3]=true := by decide +kernel
def node632 : Tree := .branch 4 2 node630 node631
theorem valid632 : node632.valid ![1,5,1,0,1,0,0] ![5,5,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid630,valid631⟩
def node633 : Tree := (.branch 0 2 (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r930))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 8 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r818))) (.branch 5 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1391))) (.branch 6 3 (.branch 1 10 .skip (.bad r1392)) (.bad r818)))) (.bad r930))) (.bad r1737))) (.bad r1052))) (.branch 1 10 (.branch 5 1 (.branch 6 3 .skip (.branch 1 8 .skip (.branch 0 3 (.branch 1 9 .skip (.bad r1932)) (.bad r2868)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 4 .skip (.bad r1052))) (.bad r1737))) (.bad r930))) (.branch 1 9 (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 5 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1052)) (.bad r3445))) (.bad r1737))) (.bad r930))) .skip)) (.bad r818))) .skip))
theorem valid633 : node633.valid ![1,6,1,0,1,0,0] ![5,10,1,0,1,4,3]=true := by decide +kernel
def node634 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r101))) (.branch 4 5 (.branch 6 1 .skip (.bad r820)) (.bad r932))) (.bad r700)) (.bad r1649))) (.bad r819)))
theorem valid634 : node634.valid ![1,6,1,0,2,0,0] ![1,6,1,0,6,3,2]=true := by decide +kernel
def node635 : Tree := (.branch 4 6 (.branch 1 8 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1053))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1030)) (.bad r932)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r699)) (.bad r820))) (.bad r1031))) (.bad r819)) (.bad r1054))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1137)) (.bad r1053)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1030)) (.bad r932)))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 5 .skip (.bad r1394))) (.bad r1933))) (.bad r1288))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1031)) (.bad r1289))) (.bad r1878))) (.bad r1054))) (.bad r1877))) (.bad r1807))
theorem valid635 : node635.valid ![1,7,1,0,2,0,0] ![1,10,1,0,6,3,2]=true := by decide +kernel
def node636 : Tree := .branch 1 7 node634 node635
theorem valid636 : node636.valid ![1,6,1,0,2,0,0] ![1,10,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid634,valid635⟩
def node637 : Tree := (.branch 0 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r98))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r1877))) (.bad r1053)))) (.bad r1738))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1053)) (.bad r3446))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r98)) (.bad r2811)) (.bad r3447)))) (.bad r1738))) .skip))
theorem valid637 : node637.valid ![2,6,1,0,2,0,0] ![5,9,1,0,2,3,2]=true := by decide +kernel
def node638 : Tree := (.branch 1 7 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r1650))) (.branch 4 5 (.branch 6 1 .skip (.bad r820)) (.bad r932))) (.bad r700)) (.bad r1649))) (.branch 6 2 (.branch 4 6 (.branch 6 1 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r1288))) (.branch 5 2 (.branch 1 9 .skip (.bad r1933)) (.bad r1030))) (.bad r932))) (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r1878))) (.branch 1 8 (.branch 5 1 .skip (.bad r820)) (.bad r2409))) (.bad r699)) (.bad r1031))) (.bad r1807)) (.bad r1054)))
theorem valid638 : node638.valid ![2,6,1,0,3,0,0] ![2,9,1,0,6,2,2]=true := by decide +kernel
def node639 : Tree := (.branch 1 9 (.branch 4 6 (.branch 0 4 (.branch 1 7 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r699)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r820))) (.branch 5 1 (.branch 6 1 .skip (.bad r1650)) (.bad r932))) (.bad r700)) (.bad r1649))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1030)) (.bad r932)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1031)) (.bad r2812))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r2409))) (.branch 4 4 (.branch 6 1 .skip (.bad r1878)) (.bad r2869))) (.bad r2408))) (.bad r1054))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1649)) (.bad r932)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1650)) (.bad r3449))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r1031))) (.branch 4 4 (.branch 6 1 .skip (.bad r2812)) (.bad r3548))) (.bad r3546))) (.branch 1 7 (.branch 5 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r932))) (.bad r4049))) (.bad r4048)) .skip)) (.bad r3448)) .skip)) (.bad r2752)) .skip)
theorem valid639 : node639.valid ![3,6,1,0,3,0,0] ![5,9,1,0,6,2,2]=true := by decide +kernel
def node640 : Tree := .branch 0 3 node638 node639
theorem valid640 : node640.valid ![2,6,1,0,3,0,0] ![5,9,1,0,6,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid638,valid639⟩
def node641 : Tree := (.bad r819)
theorem valid641 : node641.valid ![2,6,1,0,3,3,0] ![5,9,1,0,6,3,2]=true := by decide +kernel
def node642 : Tree := .branch 5 3 node640 node641
theorem valid642 : node642.valid ![2,6,1,0,3,0,0] ![5,9,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid640,valid641⟩
def node643 : Tree := .branch 4 3 node637 node642
theorem valid643 : node643.valid ![2,6,1,0,2,0,0] ![5,9,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid637,valid642⟩
def node644 : Tree := .skip
theorem valid644 : node644.valid ![2,10,1,0,2,0,0] ![5,10,1,0,6,3,2]=true := by decide +kernel
def node645 : Tree := .branch 1 10 node643 node644
theorem valid645 : node645.valid ![2,6,1,0,2,0,0] ![5,10,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid643,valid644⟩
def node646 : Tree := .branch 0 2 node636 node645
theorem valid646 : node646.valid ![1,6,1,0,2,0,0] ![5,10,1,0,6,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid636,valid645⟩
def node647 : Tree := (.bad r698)
theorem valid647 : node647.valid ![1,6,1,0,2,4,0] ![5,10,1,0,6,4,2]=true := by decide +kernel
def node648 : Tree := .branch 5 4 node646 node647
theorem valid648 : node648.valid ![1,6,1,0,2,0,0] ![5,10,1,0,6,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid646,valid647⟩
def node649 : Tree := (.bad r931)
theorem valid649 : node649.valid ![1,6,1,0,2,0,3] ![5,10,1,0,6,4,3]=true := by decide +kernel
def node650 : Tree := .branch 6 3 node648 node649
theorem valid650 : node650.valid ![1,6,1,0,2,0,0] ![5,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid648,valid649⟩
def node651 : Tree := .branch 4 2 node633 node650
theorem valid651 : node651.valid ![1,6,1,0,1,0,0] ![5,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid633,valid650⟩
def node652 : Tree := .branch 1 6 node632 node651
theorem valid652 : node652.valid ![1,5,1,0,1,0,0] ![5,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid632,valid651⟩
def node653 : Tree := .branch 0 1 node629 node652
theorem valid653 : node653.valid ![0,5,1,0,1,0,0] ![5,10,1,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid629,valid652⟩
def node654 : Tree := (.bad r97)
theorem valid654 : node654.valid ![0,5,1,0,1,5,0] ![5,10,1,0,6,5,3]=true := by decide +kernel
def node655 : Tree := .branch 5 5 node653 node654
theorem valid655 : node655.valid ![0,5,1,0,1,0,0] ![5,10,1,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid653,valid654⟩
def node656 : Tree := (.bad r96)
theorem valid656 : node656.valid ![0,5,1,0,1,0,4] ![5,10,1,0,6,5,4]=true := by decide +kernel
def node657 : Tree := .branch 6 4 node655 node656
theorem valid657 : node657.valid ![0,5,1,0,1,0,0] ![5,10,1,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid655,valid656⟩
def node658 : Tree := .branch 4 1 node618 node657
theorem valid658 : node658.valid ![0,5,1,0,0,0,0] ![5,10,1,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid618,valid657⟩
def node659 : Tree := .branch 1 5 node609 node658
theorem valid659 : node659.valid ![0,4,1,0,0,0,0] ![5,10,1,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid609,valid658⟩
def node660 : Tree := (.bad r701)
theorem valid660 : node660.valid ![0,4,1,0,7,0,0] ![5,10,1,0,7,5,4]=true := by decide +kernel
def node661 : Tree := .branch 4 7 node659 node660
theorem valid661 : node661.valid ![0,4,1,0,0,0,0] ![5,10,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid659,valid660⟩
def node662 : Tree := .branch 1 4 node598 node661
theorem valid662 : node662.valid ![0,3,1,0,0,0,0] ![5,10,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid598,valid661⟩
def node663 : Tree := .branch 1 3 node585 node662
theorem valid663 : node663.valid ![0,2,1,0,0,0,0] ![5,10,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid585,valid662⟩
def node664 : Tree := .branch 1 2 node574 node663
theorem valid664 : node664.valid ![0,1,1,0,0,0,0] ![5,10,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid574,valid663⟩
def node665 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r102))) (.bad r1))))
theorem valid665 : node665.valid ![0,1,1,1,0,0,0] ![5,1,1,1,0,5,4]=true := by decide +kernel
def node666 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.bad r34))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid666 : node666.valid ![0,1,1,1,1,0,0] ![0,1,1,1,6,4,3]=true := by decide +kernel
def node667 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r37)) (.bad r106))) (.bad r34))) (.bad r105))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r37)) (.bad r106))) (.bad r34))) (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r106))) (.bad r34)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid667 : node667.valid ![1,1,1,1,1,0,0] ![5,1,1,1,6,4,3]=true := by decide +kernel
def node668 : Tree := .branch 0 1 node666 node667
theorem valid668 : node668.valid ![0,1,1,1,1,0,0] ![5,1,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid666,valid667⟩
def node669 : Tree := (.bad r29)
theorem valid669 : node669.valid ![0,1,1,1,1,5,0] ![5,1,1,1,6,5,3]=true := by decide +kernel
def node670 : Tree := .branch 5 5 node668 node669
theorem valid670 : node670.valid ![0,1,1,1,1,0,0] ![5,1,1,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid668,valid669⟩
def node671 : Tree := (.bad r27)
theorem valid671 : node671.valid ![0,1,1,1,1,0,4] ![5,1,1,1,6,5,4]=true := by decide +kernel
def node672 : Tree := .branch 6 4 node670 node671
theorem valid672 : node672.valid ![0,1,1,1,1,0,0] ![5,1,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid670,valid671⟩
def node673 : Tree := .branch 4 1 node665 node672
theorem valid673 : node673.valid ![0,1,1,1,0,0,0] ![5,1,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid665,valid672⟩
def node674 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r39))))
theorem valid674 : node674.valid ![0,1,1,2,0,0,0] ![5,1,1,2,0,4,3]=true := by decide +kernel
def node675 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 6 2 (.branch 5 3 (.branch 4 4 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r112))) (.bad r47))) (.bad r45)) (.bad r111))) (.bad r43)))
theorem valid675 : node675.valid ![0,1,1,2,1,0,0] ![0,1,1,2,6,3,3]=true := by decide +kernel
def node676 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r41))) (.branch 6 3 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 3 (.branch 4 4 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r112))) (.bad r47))) (.bad r45)) (.bad r111))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r112))) (.bad r47))) (.branch 4 6 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r48))) (.bad r2532))) (.bad r45)) (.bad r111)))) (.bad r43)))
theorem valid676 : node676.valid ![1,1,1,2,1,0,0] ![5,1,1,2,6,3,3]=true := by decide +kernel
def node677 : Tree := .branch 0 1 node675 node676
theorem valid677 : node677.valid ![0,1,1,2,1,0,0] ![5,1,1,2,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid675,valid676⟩
def node678 : Tree := (.bad r109)
theorem valid678 : node678.valid ![0,1,1,2,1,4,0] ![5,1,1,2,6,4,3]=true := by decide +kernel
def node679 : Tree := .branch 5 4 node677 node678
theorem valid679 : node679.valid ![0,1,1,2,1,0,0] ![5,1,1,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid677,valid678⟩
def node680 : Tree := .branch 4 1 node674 node679
theorem valid680 : node680.valid ![0,1,1,2,0,0,0] ![5,1,1,2,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid674,valid679⟩
def node681 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 .skip (.bad r57)) (.bad r116))) (.bad r115))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid681 : node681.valid ![0,1,1,3,0,0,0] ![0,1,1,3,5,4,3]=true := by decide +kernel
def node682 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r50)) (.bad r113)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r58))) (.bad r116))) (.bad r56)) (.bad r115))) (.bad r55))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r58))) (.bad r116))) (.bad r56)) (.bad r115))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r116))) (.branch 4 4 (.branch 6 1 .skip (.bad r57)) (.bad r2533))) (.bad r56)) (.bad r115)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid682 : node682.valid ![1,1,1,3,0,0,0] ![5,1,1,3,5,4,3]=true := by decide +kernel
def node683 : Tree := .branch 0 1 node681 node682
theorem valid683 : node683.valid ![0,1,1,3,0,0,0] ![5,1,1,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid681,valid682⟩
def node684 : Tree := (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 4 .skip (.bad r67)) (.bad r119))) (.bad r64))) (.bad r118)))
theorem valid684 : node684.valid ![0,1,1,4,0,0,0] ![0,1,1,4,4,3,2]=true := by decide +kernel
def node685 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r65))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r119))) (.bad r64))) (.bad r118))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r119))) (.bad r64))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r66))) (.branch 6 1 (.branch 4 4 .skip (.bad r67)) (.bad r119))) (.bad r64)) (.bad r2534)))) (.bad r118))))
theorem valid685 : node685.valid ![1,1,1,4,0,0,0] ![5,1,1,4,4,3,2]=true := by decide +kernel
def node686 : Tree := .branch 0 1 node684 node685
theorem valid686 : node686.valid ![0,1,1,4,0,0,0] ![5,1,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid684,valid685⟩
def node687 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r63)) (.bad r72))) (.bad r123))) (.bad r122))) (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r125)) (.bad r366))) (.bad r77)) (.bad r124))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r84))) (.bad r368))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r131))) (.branch 3 9 (.branch 6 1 .skip (.bad r87)) (.bad r369))) (.bad r129))) (.bad r127)) (.bad r81)) (.bad r367))) (.bad r76)))
theorem valid687 : node687.valid ![0,1,1,5,0,0,0] ![0,1,1,10,3,3,2]=true := by decide +kernel
def node688 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r70)) (.bad r123))) (.bad r122))) (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r125)) (.bad r366))) (.bad r77)) (.bad r124))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 4 1 .skip (.bad r369))) (.branch 4 1 (.branch 3 9 .skip (.bad r130)) (.bad r368))) (.branch 6 1 (.branch 3 9 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r84)) (.bad r128))) (.bad r131)) (.bad r126))) (.bad r127)) (.bad r81)) (.bad r367))) (.bad r76)))
theorem valid688 : node688.valid ![1,1,1,5,0,0,0] ![1,1,1,9,3,3,2]=true := by decide +kernel
def node689 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r72))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r73))) (.bad r70)) (.bad r122))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r123)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r2537))) (.bad r122))) (.bad r2536)))
theorem valid689 : node689.valid ![2,1,1,5,0,0,0] ![5,1,1,5,3,3,2]=true := by decide +kernel
def node690 : Tree := (.branch 4 3 (.branch 5 3 (.branch 0 3 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r77)) (.bad r78)) (.bad r125))) (.bad r124))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 8 .skip (.bad r129))) (.branch 3 8 (.branch 4 1 .skip (.bad r368)) (.bad r2058))) (.branch 4 1 (.branch 6 1 (.branch 3 9 .skip (.bad r131)) (.bad r126)) (.bad r2057))) (.bad r81)) (.bad r367))) (.branch 6 2 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r366)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r125))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r129)) (.bad r369)))) (.branch 3 8 (.branch 4 1 .skip (.bad r368)) (.bad r2058))) (.branch 4 1 (.branch 6 1 (.branch 3 9 .skip (.bad r131)) (.bad r126)) (.bad r2057))) (.bad r367))) (.bad r2538))) (.bad r76)) (.bad r2056))
theorem valid690 : node690.valid ![2,1,1,6,0,0,0] ![5,1,1,9,3,3,2]=true := by decide +kernel
def node691 : Tree := .branch 3 6 node689 node690
theorem valid691 : node691.valid ![2,1,1,5,0,0,0] ![5,1,1,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid689,valid690⟩
def node692 : Tree := .branch 0 2 node688 node691
theorem valid692 : node692.valid ![1,1,1,5,0,0,0] ![5,1,1,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid688,valid691⟩
def node693 : Tree := (.bad r1485)
theorem valid693 : node693.valid ![1,1,1,10,0,0,0] ![5,1,1,10,3,3,2]=true := by decide +kernel
def node694 : Tree := .branch 3 10 node692 node693
theorem valid694 : node694.valid ![1,1,1,5,0,0,0] ![5,1,1,10,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid692,valid693⟩
def node695 : Tree := .branch 0 1 node687 node694
theorem valid695 : node695.valid ![0,1,1,5,0,0,0] ![5,1,1,10,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid687,valid694⟩
def node696 : Tree := (.bad r365)
theorem valid696 : node696.valid ![0,1,1,5,4,0,0] ![5,1,1,10,4,3,2]=true := by decide +kernel
def node697 : Tree := .branch 4 4 node695 node696
theorem valid697 : node697.valid ![0,1,1,5,0,0,0] ![5,1,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid695,valid696⟩
def node698 : Tree := .branch 3 5 node686 node697
theorem valid698 : node698.valid ![0,1,1,4,0,0,0] ![5,1,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid686,valid697⟩
def node699 : Tree := (.bad r120)
theorem valid699 : node699.valid ![0,1,1,4,5,0,0] ![5,1,1,10,5,3,2]=true := by decide +kernel
def node700 : Tree := .branch 4 5 node698 node699
theorem valid700 : node700.valid ![0,1,1,4,0,0,0] ![5,1,1,10,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid698,valid699⟩
def node701 : Tree := (.bad r61)
theorem valid701 : node701.valid ![0,1,1,4,0,4,0] ![5,1,1,10,5,4,2]=true := by decide +kernel
def node702 : Tree := .branch 5 4 node700 node701
theorem valid702 : node702.valid ![0,1,1,4,0,0,0] ![5,1,1,10,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid700,valid701⟩
def node703 : Tree := (.bad r117)
theorem valid703 : node703.valid ![0,1,1,4,0,0,3] ![5,1,1,10,5,4,3]=true := by decide +kernel
def node704 : Tree := .branch 6 3 node702 node703
theorem valid704 : node704.valid ![0,1,1,4,0,0,0] ![5,1,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid702,valid703⟩
def node705 : Tree := .branch 3 4 node683 node704
theorem valid705 : node705.valid ![0,1,1,3,0,0,0] ![5,1,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid683,valid704⟩
def node706 : Tree := (.bad r59)
theorem valid706 : node706.valid ![0,1,1,3,6,0,0] ![5,1,1,10,6,4,3]=true := by decide +kernel
def node707 : Tree := .branch 4 6 node705 node706
theorem valid707 : node707.valid ![0,1,1,3,0,0,0] ![5,1,1,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid705,valid706⟩
def node708 : Tree := .branch 3 3 node680 node707
theorem valid708 : node708.valid ![0,1,1,2,0,0,0] ![5,1,1,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid680,valid707⟩
def node709 : Tree := (.bad r40)
theorem valid709 : node709.valid ![0,1,1,2,0,5,0] ![5,1,1,10,6,5,3]=true := by decide +kernel
def node710 : Tree := .branch 5 5 node708 node709
theorem valid710 : node710.valid ![0,1,1,2,0,0,0] ![5,1,1,10,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid708,valid709⟩
def node711 : Tree := (.bad r38)
theorem valid711 : node711.valid ![0,1,1,2,0,0,4] ![5,1,1,10,6,5,4]=true := by decide +kernel
def node712 : Tree := .branch 6 4 node710 node711
theorem valid712 : node712.valid ![0,1,1,2,0,0,0] ![5,1,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid710,valid711⟩
def node713 : Tree := .branch 3 2 node673 node712
theorem valid713 : node713.valid ![0,1,1,1,0,0,0] ![5,1,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid673,valid712⟩
def node714 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r25)) (.bad r102))) (.bad r1))))
theorem valid714 : node714.valid ![0,2,1,1,0,0,0] ![5,2,1,1,0,5,4]=true := by decide +kernel
def node715 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 6 .skip (.bad r37)) (.bad r106))) (.bad r34))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid715 : node715.valid ![0,2,1,1,1,0,0] ![0,2,1,1,6,4,3]=true := by decide +kernel
def node716 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r35))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r106))) (.bad r34))) (.bad r105))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r106))) (.bad r34))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r36))) (.branch 6 1 (.branch 4 6 .skip (.bad r37)) (.bad r106))) (.bad r34)) (.bad r2580)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid716 : node716.valid ![1,2,1,1,1,0,0] ![5,2,1,1,6,4,3]=true := by decide +kernel
def node717 : Tree := .branch 0 1 node715 node716
theorem valid717 : node717.valid ![0,2,1,1,1,0,0] ![5,2,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid715,valid716⟩
def node718 : Tree := (.bad r29)
theorem valid718 : node718.valid ![0,2,1,1,1,5,0] ![5,2,1,1,6,5,3]=true := by decide +kernel
def node719 : Tree := .branch 5 5 node717 node718
theorem valid719 : node719.valid ![0,2,1,1,1,0,0] ![5,2,1,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid717,valid718⟩

end
end Profile60

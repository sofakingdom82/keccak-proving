import Profile61Boxes5
import Profile61Boxes6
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
import Profile61Rows23
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows37
import Profile61Rows38
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node630 : Tree := .branch 4 3 node628 node629
theorem valid630 : node630.valid ![2,5,0,1,2,0,0,0] ![5,5,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid628,valid629⟩
def node631 : Tree := (.bad r4015)
theorem valid631 : node631.valid ![2,5,0,1,2,0,3,0] ![5,5,0,1,6,3,3,2]=true := by decide +kernel
def node632 : Tree := .branch 6 3 node630 node631
theorem valid632 : node632.valid ![2,5,0,1,2,0,0,0] ![5,5,0,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid630,valid631⟩
def node633 : Tree := .branch 0 2 node627 node632
theorem valid633 : node633.valid ![1,5,0,1,2,0,0,0] ![5,5,0,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid627,valid632⟩
def node634 : Tree := (.bad r1246)
theorem valid634 : node634.valid ![1,5,0,1,2,4,0,0] ![5,5,0,1,6,4,3,2]=true := by decide +kernel
def node635 : Tree := .branch 5 4 node633 node634
theorem valid635 : node635.valid ![1,5,0,1,2,0,0,0] ![5,5,0,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid633,valid634⟩
def node636 : Tree := (.bad r81)
theorem valid636 : node636.valid ![1,5,0,1,2,0,0,3] ![5,5,0,1,6,4,3,3]=true := by decide +kernel
def node637 : Tree := .branch 7 3 node635 node636
theorem valid637 : node637.valid ![1,5,0,1,2,0,0,0] ![5,5,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid635,valid636⟩
def node638 : Tree := .branch 4 2 node626 node637
theorem valid638 : node638.valid ![1,5,0,1,1,0,0,0] ![5,5,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid626,valid637⟩
def node639 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1665)) (.bad r3060))) (.bad r78)) (.bad r1664))) (.bad r24)) (.bad r1459)))
theorem valid639 : node639.valid ![1,6,0,1,1,0,0,0] ![1,6,0,1,1,4,3,3]=true := by decide +kernel
def node640 : Tree := (.branch 7 3 (.branch 5 4 (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r1460)) (.bad r1665))) (.bad r1664))) (.bad r1459))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2465))) (.bad r2069))) (.bad r3188))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 10 .skip (.bad r2467)) (.bad r1664))) (.bad r2071))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r2466))) (.branch 6 1 (.branch 1 10 .skip (.bad r2468)) (.bad r1460))) (.bad r77)) (.bad r1665))) (.bad r1459)) (.bad r2070)))) (.bad r1882)) (.bad r1881))
theorem valid640 : node640.valid ![1,7,0,1,1,0,0,0] ![1,10,0,1,1,4,3,3]=true := by decide +kernel
def node641 : Tree := .branch 1 7 node639 node640
theorem valid641 : node641.valid ![1,6,0,1,1,0,0,0] ![1,10,0,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid639,valid640⟩
def node642 : Tree := (.branch 6 1 .skip (.branch 0 3 (.branch 1 7 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 1 9 .skip (.branch 7 1 .skip (.bad r2069))) (.branch 7 1 (.branch 1 9 .skip (.bad r3399)) (.bad r74)))) (.bad r3188))) (.branch 1 9 (.branch 0 4 (.branch 7 1 .skip (.branch 6 3 (.branch 6 2 (.branch 1 8 .skip (.branch 7 2 .skip (.bad r3188))) (.branch 7 2 (.branch 1 8 .skip (.bad r2069)) (.bad r23))) (.bad r74))) (.branch 1 8 (.branch 7 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 0 5 (.branch 6 3 .skip (.bad r74)) (.bad r7063))) (.bad r5984))) .skip)) .skip)))
theorem valid642 : node642.valid ![2,6,0,1,1,0,0,0] ![5,9,0,1,1,0,3,2]=true := by decide +kernel
def node643 : Tree := (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 5 3 (.branch 7 1 .skip (.bad r1460)) (.bad r3060))) (.bad r78)) (.bad r1664))) (.branch 5 4 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1460))) (.branch 6 1 (.branch 7 1 .skip (.bad r1665)) (.bad r3060))) (.bad r78)) (.bad r1664))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1664)) (.bad r2071)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r1460))) (.bad r1665))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1665))) (.branch 7 1 (.branch 5 3 .skip (.bad r2071)) (.bad r3400))) (.bad r4290))) (.bad r2070))) (.bad r1882)))
theorem valid643 : node643.valid ![2,6,0,1,1,1,0,0] ![2,9,0,1,1,4,2,2]=true := by decide +kernel
def node644 : Tree := (.branch 1 9 (.branch 5 2 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r2070)) (.bad r76))) (.bad r77))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r76)) (.bad r7064))) (.bad r77))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1882)) (.bad r5985))) (.branch 5 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1665))) (.branch 5 3 (.branch 7 1 .skip (.bad r1460)) (.bad r3060))) (.bad r78)) (.bad r1664))) .skip)
theorem valid644 : node644.valid ![3,6,0,1,1,1,0,0] ![5,9,0,1,1,4,2,2]=true := by decide +kernel
def node645 : Tree := .branch 0 3 node643 node644
theorem valid645 : node645.valid ![2,6,0,1,1,1,0,0] ![5,9,0,1,1,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid643,valid644⟩
def node646 : Tree := (.bad r1459)
theorem valid646 : node646.valid ![2,6,0,1,1,1,3,0] ![5,9,0,1,1,4,3,2]=true := by decide +kernel
def node647 : Tree := .branch 6 3 node645 node646
theorem valid647 : node647.valid ![2,6,0,1,1,1,0,0] ![5,9,0,1,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid645,valid646⟩
def node648 : Tree := .branch 5 1 node642 node647
theorem valid648 : node648.valid ![2,6,0,1,1,0,0,0] ![5,9,0,1,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid642,valid647⟩
def node649 : Tree := .skip
theorem valid649 : node649.valid ![2,10,0,1,1,0,0,0] ![5,10,0,1,1,4,3,2]=true := by decide +kernel
def node650 : Tree := .branch 1 10 node648 node649
theorem valid650 : node650.valid ![2,6,0,1,1,0,0,0] ![5,10,0,1,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid648,valid649⟩
def node651 : Tree := (.bad r4089)
theorem valid651 : node651.valid ![2,6,0,1,1,0,0,3] ![5,10,0,1,1,4,3,3]=true := by decide +kernel
def node652 : Tree := .branch 7 3 node650 node651
theorem valid652 : node652.valid ![2,6,0,1,1,0,0,0] ![5,10,0,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid650,valid651⟩
def node653 : Tree := .branch 0 2 node641 node652
theorem valid653 : node653.valid ![1,6,0,1,1,0,0,0] ![5,10,0,1,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid641,valid652⟩
def node654 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r3062))) (.bad r1462)) (.bad r3061))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r3063))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1465))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r2914))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1249)) (.bad r1464)) (.bad r1669))) (.bad r1248)) (.bad r2913))) (.bad r1463)) (.bad r1668)))
theorem valid654 : node654.valid ![1,6,0,1,2,0,0,0] ![1,6,0,1,6,3,2,2]=true := by decide +kernel
def node655 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r1461)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 5 2 (.branch 7 1 .skip (.bad r1667)) (.bad r1883))) (.bad r1462)) (.bad r3061))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1886)) (.bad r1669)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1465)) (.bad r1885))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1247)) (.bad r1464))) (.bad r1887)) (.bad r3063))) (.bad r1463)) (.bad r1668)) (.bad r1884)))
theorem valid655 : node655.valid ![1,7,0,1,2,0,0,0] ![1,7,0,1,5,3,2,2]=true := by decide +kernel
def node656 : Tree := (.branch 5 3 (.branch 4 3 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r1461)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1667))) (.branch 6 1 (.branch 7 1 .skip (.bad r2073)) (.bad r1883))) (.bad r1462)) (.bad r2072))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2072)) (.bad r1883)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1461)) (.bad r1667))) (.bad r2073))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r2073))) (.branch 7 1 (.branch 5 2 .skip (.bad r1883)) (.bad r2470))) (.bad r3482))) (.bad r3401))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1886)) (.bad r1669)))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 5 .skip (.bad r2472))) (.bad r3402))) (.bad r2290))) (.branch 4 4 (.branch 5 1 .skip (.bad r1885)) (.bad r3306))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 9 (.branch 4 5 .skip (.bad r1887)) (.bad r2292))) (.bad r2074)) (.bad r3305))) (.bad r1668)) (.bad r1884))) (.bad r3304))
theorem valid656 : node656.valid ![1,8,0,1,2,0,0,0] ![1,10,0,1,5,3,2,2]=true := by decide +kernel
def node657 : Tree := .branch 1 8 node655 node656
theorem valid657 : node657.valid ![1,7,0,1,2,0,0,0] ![1,10,0,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid655,valid656⟩
def node658 : Tree := (.bad r3189)
theorem valid658 : node658.valid ![1,7,0,1,6,0,0,0] ![1,10,0,1,6,3,2,2]=true := by decide +kernel
def node659 : Tree := .branch 4 6 node657 node658
theorem valid659 : node659.valid ![1,7,0,1,2,0,0,0] ![1,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid657,valid658⟩
def node660 : Tree := .branch 1 7 node654 node659
theorem valid660 : node660.valid ![1,6,0,1,2,0,0,0] ![1,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid654,valid659⟩
def node661 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r1461)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r3062))) (.bad r1462)) (.bad r3061))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3401)) (.bad r82))) (.bad r1461))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r3304))) (.bad r3062))) (.branch 5 2 (.branch 7 1 .skip (.bad r1667)) (.bad r1883))) (.bad r1462)) (.bad r3061)))) (.branch 1 9 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r82))) (.bad r1461))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 7 .skip (.bad r4929))) (.bad r3062))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r85)) (.bad r1883)) (.bad r5986))) (.bad r1667))) (.bad r1462)) (.bad r3061))) .skip))
theorem valid661 : node661.valid ![2,6,0,1,2,0,0,0] ![5,9,0,1,2,3,2,2]=true := by decide +kernel
def node662 : Tree := (.branch 1 7 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r3063))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1465))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r2914))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1249)) (.bad r1464)) (.bad r1669))) (.bad r1248)) (.bad r2913))) (.branch 6 2 (.branch 4 6 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 4 4 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r2290))) (.branch 5 2 (.branch 1 9 .skip (.bad r3402)) (.bad r1886))) (.bad r1669))) (.branch 5 1 (.branch 4 4 .skip (.branch 1 8 (.branch 4 5 .skip (.bad r1465)) (.bad r3306))) (.bad r1885))) (.branch 7 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3305))) (.branch 1 8 (.branch 5 1 .skip (.bad r1464)) (.bad r4213))) (.bad r1247)) (.bad r1887)) (.bad r3063))) (.bad r3189)) (.bad r1884)))
theorem valid662 : node662.valid ![2,6,0,1,3,0,0,0] ![2,9,0,1,6,2,2,1]=true := by decide +kernel
def node663 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r1247)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1464))) (.branch 5 1 (.branch 6 1 .skip (.bad r2914)) (.bad r1669))) (.bad r1248)) (.bad r2913))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1886)) (.bad r1669)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1887)) (.bad r4930))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r4213))) (.branch 4 4 (.branch 6 1 .skip (.bad r3305)) (.bad r5032))) (.bad r4212))) (.bad r1884))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r2913)) (.bad r1669)))) (.branch 5 1 (.branch 4 5 .skip (.bad r2914)) (.bad r5990))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r1887))) (.branch 4 4 (.branch 6 1 .skip (.bad r4930)) (.bad r6177))) (.bad r6175))) (.branch 1 7 (.branch 5 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r1669))) (.bad r7066))) (.bad r7065)) .skip)) (.bad r5988)) .skip))
theorem valid663 : node663.valid ![3,6,0,1,3,0,0,0] ![5,8,0,1,5,2,2,0]=true := by decide +kernel
def node664 : Tree := (.branch 6 1 (.branch 4 5 (.branch 5 2 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1885)) (.bad r5989))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1249)) (.bad r4931)) (.bad r5991))) (.bad r89)) (.bad r1465)) (.bad r3063))
theorem valid664 : node664.valid ![3,6,0,1,3,0,0,1] ![5,8,0,1,5,2,2,1]=true := by decide +kernel
def node665 : Tree := .branch 7 1 node663 node664
theorem valid665 : node665.valid ![3,6,0,1,3,0,0,0] ![5,8,0,1,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid663,valid664⟩
def node666 : Tree := (.bad r4838)
theorem valid666 : node666.valid ![3,6,0,1,6,0,0,0] ![5,8,0,1,6,2,2,1]=true := by decide +kernel
def node667 : Tree := .branch 4 6 node665 node666
theorem valid667 : node667.valid ![3,6,0,1,3,0,0,0] ![5,8,0,1,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid665,valid666⟩
def node668 : Tree := .skip
theorem valid668 : node668.valid ![3,9,0,1,3,0,0,0] ![5,9,0,1,6,2,2,1]=true := by decide +kernel
def node669 : Tree := .branch 1 9 node667 node668
theorem valid669 : node669.valid ![3,6,0,1,3,0,0,0] ![5,9,0,1,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid667,valid668⟩
def node670 : Tree := .branch 0 3 node662 node669
theorem valid670 : node670.valid ![2,6,0,1,3,0,0,0] ![5,9,0,1,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid662,valid669⟩
def node671 : Tree := (.bad r1463)
theorem valid671 : node671.valid ![2,6,0,1,3,3,0,0] ![5,9,0,1,6,3,2,1]=true := by decide +kernel
def node672 : Tree := .branch 5 3 node670 node671
theorem valid672 : node672.valid ![2,6,0,1,3,0,0,0] ![5,9,0,1,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid670,valid671⟩
def node673 : Tree := (.bad r1668)
theorem valid673 : node673.valid ![2,6,0,1,3,0,0,2] ![5,9,0,1,6,3,2,2]=true := by decide +kernel
def node674 : Tree := .branch 7 2 node672 node673
theorem valid674 : node674.valid ![2,6,0,1,3,0,0,0] ![5,9,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid672,valid673⟩
def node675 : Tree := .branch 4 3 node661 node674
theorem valid675 : node675.valid ![2,6,0,1,2,0,0,0] ![5,9,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid661,valid674⟩
def node676 : Tree := .skip
theorem valid676 : node676.valid ![2,10,0,1,2,0,0,0] ![5,10,0,1,6,3,2,2]=true := by decide +kernel
def node677 : Tree := .branch 1 10 node675 node676
theorem valid677 : node677.valid ![2,6,0,1,2,0,0,0] ![5,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid675,valid676⟩
def node678 : Tree := .branch 0 2 node660 node677
theorem valid678 : node678.valid ![1,6,0,1,2,0,0,0] ![5,10,0,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid660,valid677⟩
def node679 : Tree := (.bad r1246)
theorem valid679 : node679.valid ![1,6,0,1,2,4,0,0] ![5,10,0,1,6,4,2,2]=true := by decide +kernel
def node680 : Tree := .branch 5 4 node678 node679
theorem valid680 : node680.valid ![1,6,0,1,2,0,0,0] ![5,10,0,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid678,valid679⟩
def node681 : Tree := (.bad r81)
theorem valid681 : node681.valid ![1,6,0,1,2,0,0,3] ![5,10,0,1,6,4,2,3]=true := by decide +kernel
def node682 : Tree := .branch 7 3 node680 node681
theorem valid682 : node682.valid ![1,6,0,1,2,0,0,0] ![5,10,0,1,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid680,valid681⟩
def node683 : Tree := (.bad r1666)
theorem valid683 : node683.valid ![1,6,0,1,2,0,3,0] ![5,10,0,1,6,4,3,3]=true := by decide +kernel
def node684 : Tree := .branch 6 3 node682 node683
theorem valid684 : node684.valid ![1,6,0,1,2,0,0,0] ![5,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid682,valid683⟩
def node685 : Tree := .branch 4 2 node653 node684
theorem valid685 : node685.valid ![1,6,0,1,1,0,0,0] ![5,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid653,valid684⟩
def node686 : Tree := .branch 1 6 node638 node685
theorem valid686 : node686.valid ![1,5,0,1,1,0,0,0] ![5,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid638,valid685⟩
def node687 : Tree := .branch 0 1 node625 node686
theorem valid687 : node687.valid ![0,5,0,1,1,0,0,0] ![5,10,0,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid625,valid686⟩
def node688 : Tree := (.bad r80)
theorem valid688 : node688.valid ![0,5,0,1,1,5,0,0] ![5,10,0,1,6,5,3,3]=true := by decide +kernel
def node689 : Tree := .branch 5 5 node687 node688
theorem valid689 : node689.valid ![0,5,0,1,1,0,0,0] ![5,10,0,1,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid687,valid688⟩
def node690 : Tree := (.bad r75)
theorem valid690 : node690.valid ![0,5,0,1,1,0,4,0] ![5,10,0,1,6,5,4,3]=true := by decide +kernel
def node691 : Tree := .branch 6 4 node689 node690
theorem valid691 : node691.valid ![0,5,0,1,1,0,0,0] ![5,10,0,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid689,valid690⟩
def node692 : Tree := .branch 4 1 node606 node691
theorem valid692 : node692.valid ![0,5,0,1,0,0,0,0] ![5,10,0,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid606,valid691⟩
def node693 : Tree := .branch 1 5 node565 node692
theorem valid693 : node693.valid ![0,4,0,1,0,0,0,0] ![5,10,0,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid565,valid692⟩
def node694 : Tree := (.bad r1250)
theorem valid694 : node694.valid ![0,4,0,1,7,0,0,0] ![5,10,0,1,7,5,4,3]=true := by decide +kernel
def node695 : Tree := .branch 4 7 node693 node694
theorem valid695 : node695.valid ![0,4,0,1,0,0,0,0] ![5,10,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid693,valid694⟩
def node696 : Tree := .branch 1 4 node534 node695
theorem valid696 : node696.valid ![0,3,0,1,0,0,0,0] ![5,10,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid534,valid695⟩
def node697 : Tree := .branch 1 3 node503 node696
theorem valid697 : node697.valid ![0,2,0,1,0,0,0,0] ![5,10,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid503,valid696⟩
def node698 : Tree := .branch 1 2 node478 node697
theorem valid698 : node698.valid ![0,1,0,1,0,0,0,0] ![5,10,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid478,valid697⟩
def node699 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100)))
theorem valid699 : node699.valid ![0,1,0,2,0,0,0,0] ![0,1,0,2,0,5,4,3]=true := by decide +kernel
def node700 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102)))) (.bad r70)))) (.bad r68)) (.bad r100)))
theorem valid700 : node700.valid ![1,1,0,2,0,0,0,0] ![5,1,0,2,0,5,4,3]=true := by decide +kernel
def node701 : Tree := .branch 0 1 node699 node700
theorem valid701 : node701.valid ![0,1,0,2,0,0,0,0] ![5,1,0,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid699,valid700⟩
def node702 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid702 : node702.valid ![0,1,0,2,1,0,0,0] ![0,1,0,2,6,4,3,2]=true := by decide +kernel
def node703 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108)))) (.bad r106))))
theorem valid703 : node703.valid ![1,1,0,2,1,0,0,0] ![5,1,0,2,1,4,3,2]=true := by decide +kernel
def node704 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115)))
theorem valid704 : node704.valid ![1,1,0,2,2,0,0,0] ![1,1,0,2,6,3,2,2]=true := by decide +kernel
def node705 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r113))) (.bad r112))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))))
theorem valid705 : node705.valid ![2,1,0,2,2,0,0,0] ![5,1,0,2,2,3,2,2]=true := by decide +kernel
def node706 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r122))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r120))) (.bad r118))) (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r122)))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r120))) (.bad r118)))) (.bad r117)) (.bad r115))
theorem valid706 : node706.valid ![2,1,0,2,3,0,0,0] ![5,1,0,2,6,3,2,2]=true := by decide +kernel
def node707 : Tree := .branch 4 3 node705 node706
theorem valid707 : node707.valid ![2,1,0,2,2,0,0,0] ![5,1,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid705,valid706⟩
def node708 : Tree := .branch 0 2 node704 node707
theorem valid708 : node708.valid ![1,1,0,2,2,0,0,0] ![5,1,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid704,valid707⟩
def node709 : Tree := (.bad r114)
theorem valid709 : node709.valid ![1,1,0,2,2,4,0,0] ![5,1,0,2,6,4,2,2]=true := by decide +kernel
def node710 : Tree := .branch 5 4 node708 node709
theorem valid710 : node710.valid ![1,1,0,2,2,0,0,0] ![5,1,0,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid708,valid709⟩
def node711 : Tree := (.bad r111)
theorem valid711 : node711.valid ![1,1,0,2,2,0,3,0] ![5,1,0,2,6,4,3,2]=true := by decide +kernel
def node712 : Tree := .branch 6 3 node710 node711
theorem valid712 : node712.valid ![1,1,0,2,2,0,0,0] ![5,1,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid710,valid711⟩
def node713 : Tree := .branch 4 2 node703 node712
theorem valid713 : node713.valid ![1,1,0,2,1,0,0,0] ![5,1,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid703,valid712⟩
def node714 : Tree := .branch 0 1 node702 node713
theorem valid714 : node714.valid ![0,1,0,2,1,0,0,0] ![5,1,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid702,valid713⟩
def node715 : Tree := (.bad r80)
theorem valid715 : node715.valid ![0,1,0,2,1,5,0,0] ![5,1,0,2,6,5,3,2]=true := by decide +kernel
def node716 : Tree := .branch 5 5 node714 node715
theorem valid716 : node716.valid ![0,1,0,2,1,0,0,0] ![5,1,0,2,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid714,valid715⟩
def node717 : Tree := (.bad r75)
theorem valid717 : node717.valid ![0,1,0,2,1,0,4,0] ![5,1,0,2,6,5,4,2]=true := by decide +kernel
def node718 : Tree := .branch 6 4 node716 node717
theorem valid718 : node718.valid ![0,1,0,2,1,0,0,0] ![5,1,0,2,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid716,valid717⟩
def node719 : Tree := (.bad r105)
theorem valid719 : node719.valid ![0,1,0,2,1,0,0,3] ![5,1,0,2,6,5,4,3]=true := by decide +kernel

end
end Profile61

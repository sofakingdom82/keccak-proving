import Bounds51
import Boxes51Part12
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node13 : Tree 2893 209 := .branch 7 2 node14 node517
theorem node13_ok : node13.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node14_ok,node517_ok⟩

def node534 : Tree 2893 209 := (.branch 1 1 (.branch 4 1 (.branch 5 1 (.branch 0 3 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 0 2 (.branch 10 1 (.branch 0 1 .skip (.row 81)) (.bad 26)) (.bad 0)) (.bad 24)) (.bad 22)) (.bad 20)) (.bad 17)) (.bad 0)) (.bad 14)) (.bad 11)) (.bad 1))
theorem node534_ok : node534.valid bad endpoint (put lower 2 13) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2)=true := by decide +kernel

def node12 : Tree 2893 209 := .branch 2 13 node13 node534
theorem node12_ok : node12.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node13_ok,node534_ok⟩

def node545 : Tree 2893 209 := (.branch 1 1 .skip (.branch 1 2 .skip (.branch 4 1 (.branch 2 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 3 .skip (.branch 1 9 (.branch 1 4 .skip (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.bad 883))))) (.branch 2 2 (.branch 0 3 .skip (.branch 0 4 (.branch 1 8 .skip (.bad 882)) (.bad 884))) (.bad 879))))) (.branch 0 1 (.branch 2 2 .skip (.bad 879)) (.bad 881))))) (.branch 1 6 (.branch 1 3 .skip (.branch 2 2 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 1 .skip (.bad 889)))) (.branch 0 3 (.branch 1 5 .skip (.bad 887)) (.bad 888)))) (.branch 1 9 (.branch 0 5 (.branch 1 7 (.branch 2 1 .skip (.bad 886)) (.branch 0 1 (.branch 2 1 .skip (.bad 886)) (.bad 890))) (.bad 885)) (.bad 874))))))
theorem node545_ok : node545.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5) 1 9) 10 0) 2 2)=true := by decide +kernel

def node546 : Tree 2893 209 := (.branch 1 5 (.branch 4 1 (.branch 2 4 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 893))) (.branch 1 2 (.branch 0 5 .skip (.branch 1 1 .skip (.branch 2 5 .skip (.bad 894)))) (.branch 0 1 (.branch 1 4 .skip (.bad 892)) (.branch 1 3 (.branch 2 5 .skip (.bad 895)) (.branch 0 2 (.branch 2 5 .skip (.bad 880)) (.bad 896)))))) (.bad 877)) (.branch 0 1 (.branch 1 7 (.branch 2 4 (.branch 4 1 .skip (.bad 877)) (.bad 892)) (.bad 879)) (.bad 891)))
theorem node546_ok : node546.valid bad endpoint (put (put lower 5 3) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5) 1 9) 10 0)=true := by decide +kernel

def node544 : Tree 2893 209 := .branch 2 3 node545 node546
theorem node544_ok : node544.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5) 1 9) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node545_ok,node546_ok⟩

def node547 : Tree 2893 209 := (.bad 85)
theorem node547_ok : node547.valid bad endpoint (put (put lower 5 3) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5) 1 9)=true := by decide +kernel

def node543 : Tree 2893 209 := .branch 10 1 node544 node547
theorem node543_ok : node543.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node544_ok,node547_ok⟩

def node548 : Tree 2893 209 := (.branch 0 3 (.branch 2 1 (.branch 4 1 (.branch 0 2 (.branch 10 1 .skip (.bad 85)) .skip) (.bad 874)) (.bad 873)) .skip)
theorem node548_ok : node548.valid bad endpoint (put (put lower 5 3) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5)=true := by decide +kernel

def node542 : Tree 2893 209 := .branch 1 10 node543 node548
theorem node542_ok : node542.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node543_ok,node548_ok⟩

def node549 : Tree 2893 209 := (.bad 137)
theorem node549_ok : node549.valid bad endpoint (put (put lower 5 3) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0)=true := by decide +kernel

def node541 : Tree 2893 209 := .branch 2 6 node542 node549
theorem node541_ok : node541.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node542_ok,node549_ok⟩

def node550 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 10 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 875)) (.branch 0 3 (.branch 1 6 .skip (.bad 898)) (.bad 897)))) (.bad 149)) (.bad 878)) (.bad 876))
theorem node550_ok : node550.valid bad endpoint (put (put lower 5 3) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1)=true := by decide +kernel

def node540 : Tree 2893 209 := .branch 6 1 node541 node550
theorem node540_ok : node540.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node541_ok,node550_ok⟩

def node551 : Tree 2893 209 := (.bad 138)
theorem node551_ok : node551.valid bad endpoint (put (put lower 5 3) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0)=true := by decide +kernel

def node539 : Tree 2893 209 := .branch 4 2 node540 node551
theorem node539_ok : node539.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node540_ok,node551_ok⟩

def node552 : Tree 2893 209 := (.bad 84)
theorem node552_ok : node552.valid bad endpoint (put (put lower 5 3) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0)=true := by decide +kernel

def node538 : Tree 2893 209 := .branch 9 1 node539 node552
theorem node538_ok : node538.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node539_ok,node552_ok⟩

def node553 : Tree 2893 209 := (.bad 83)
theorem node553_ok : node553.valid bad endpoint (put (put lower 5 3) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0)=true := by decide +kernel

def node537 : Tree 2893 209 := .branch 8 1 node538 node553
theorem node537_ok : node537.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node538_ok,node553_ok⟩

def node554 : Tree 2893 209 := (.bad 82)
theorem node554_ok : node554.valid bad endpoint (put (put lower 5 3) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6)=true := by decide +kernel

def node536 : Tree 2893 209 := .branch 7 1 node537 node554
theorem node536_ok : node536.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node537_ok,node554_ok⟩

def node555 : Tree 2893 209 := (.bad 137)
theorem node555_ok : node555.valid bad endpoint (put (put lower 5 3) 2 7) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2)=true := by decide +kernel

def node535 : Tree 2893 209 := .branch 2 7 node536 node555
theorem node535_ok : node535.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node536_ok,node555_ok⟩

def node11 : Tree 2893 209 := .branch 5 3 node12 node535
theorem node11_ok : node11.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node12_ok,node535_ok⟩

def node569 : Tree 2893 209 := (.branch 1 1 .skip (.branch 1 9 (.branch 2 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 2 .skip (.branch 1 5 .skip (.branch 1 7 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 4 4 .skip (.bad 921)))) (.branch 4 4 .skip (.branch 0 4 (.branch 1 6 .skip (.bad 923)) (.bad 922)))))) (.branch 0 3 (.branch 4 4 .skip (.branch 2 2 (.branch 0 1 .skip (.branch 1 8 .skip (.bad 925))) (.bad 923))) (.branch 4 4 (.branch 2 2 .skip (.branch 0 4 (.branch 1 8 .skip (.bad 927)) (.bad 926))) (.bad 924))))))) (.branch 2 2 (.branch 0 3 (.branch 4 4 .skip (.branch 0 2 (.branch 2 1 .skip (.bad 929)) (.bad 930))) .skip) (.branch 0 1 (.branch 4 4 .skip (.bad 923)) (.bad 928)))))
theorem node569_ok : node569.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4) 2 2) 6 0)=true := by decide +kernel

def node570 : Tree 2893 209 := (.branch 1 1 .skip (.branch 1 9 (.branch 4 4 (.branch 1 8 (.branch 2 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 934)))) (.branch 1 7 (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 936))) (.branch 1 4 .skip (.bad 937))))) (.branch 0 1 (.branch 2 2 .skip (.bad 931)) (.bad 935)))) (.branch 0 1 (.branch 2 2 .skip (.bad 931)) (.bad 935)))) (.bad 904)) (.branch 1 8 (.branch 2 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 933)) (.bad 938))) (.bad 932)) (.bad 933))) (.bad 904)))
theorem node570_ok : node570.valid bad endpoint (put (put lower 4 3) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4) 2 2)=true := by decide +kernel

def node568 : Tree 2893 209 := .branch 6 1 node569 node570
theorem node568_ok : node568.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4) 2 2)=true := Bool.and_eq_true_iff.mpr ⟨node569_ok,node570_ok⟩

def node572 : Tree 2893 209 := (.branch 6 1 (.branch 1 1 (.branch 0 5 .skip (.branch 2 5 .skip (.branch 4 4 .skip (.bad 942)))) (.branch 1 2 (.branch 0 3 .skip (.branch 2 5 .skip (.branch 4 4 .skip (.bad 943)))) (.branch 2 5 (.branch 0 5 (.branch 1 3 (.branch 0 4 .skip (.branch 2 4 .skip (.branch 4 4 .skip (.bad 946)))) (.branch 2 4 (.branch 1 4 .skip (.branch 4 4 (.branch 1 6 .skip (.branch 0 2 (.branch 1 8 .skip (.bad 919)) (.branch 0 4 (.branch 1 7 .skip (.bad 951)) (.bad 947)))) (.branch 0 1 (.branch 1 6 .skip (.bad 923)) (.bad 950)))) (.branch 1 8 (.branch 4 4 (.branch 1 5 .skip (.branch 0 1 (.branch 1 7 .skip (.bad 941)) (.branch 0 3 (.branch 1 6 .skip (.bad 952)) (.bad 954)))) (.bad 949)) (.bad 941)))) (.branch 4 4 (.branch 1 5 (.branch 1 4 .skip (.branch 2 4 .skip (.bad 953))) (.bad 939)) (.branch 1 3 (.branch 2 4 .skip (.bad 946)) (.bad 948)))) (.branch 1 3 (.branch 4 4 .skip (.bad 945)) (.branch 1 4 (.branch 4 4 (.branch 0 5 (.branch 0 4 .skip (.row 82)) (.bad 944)) (.bad 945)) (.bad 920)))))) (.branch 1 4 (.branch 2 4 (.branch 4 4 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 955))) (.bad 932)) (.bad 912)) (.bad 940)))
theorem node572_ok : node572.valid bad endpoint (put (put lower 4 3) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4) 1 8)=true := by decide +kernel

def node573 : Tree 2893 209 := (.bad 919)
theorem node573_ok : node573.valid bad endpoint (put (put (put lower 4 3) 2 3) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4)=true := by decide +kernel

def node571 : Tree 2893 209 := .branch 1 9 node572 node573
theorem node571_ok : node571.valid bad endpoint (put (put lower 4 3) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node572_ok,node573_ok⟩

def node567 : Tree 2893 209 := .branch 2 3 node568 node571
theorem node567_ok : node567.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node568_ok,node571_ok⟩

def node574 : Tree 2893 209 := (.branch 2 3 (.branch 1 9 (.branch 1 8 (.branch 6 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 2 .skip (.bad 960)))) (.branch 1 6 (.branch 2 1 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 956))) (.branch 0 3 (.branch 0 2 (.branch 2 2 .skip (.bad 958)) (.bad 961)) (.bad 961))) (.branch 0 1 (.branch 2 1 .skip (.bad 957)) (.bad 959)))) (.bad 67)) (.bad 3)) (.bad 3)) (.bad 13))
theorem node574_ok : node574.valid bad endpoint (put (put lower 4 3) 4 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0)=true := by decide +kernel

def node566 : Tree 2893 209 := .branch 4 5 node567 node574
theorem node566_ok : node566.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node567_ok,node574_ok⟩

def node575 : Tree 2893 209 := (.branch 4 5 (.branch 2 5 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 6 1 (.branch 2 2 (.branch 4 4 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 1 .skip (.bad 969))))) (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 1 .skip (.bad 970))) (.branch 1 5 (.branch 2 1 .skip (.bad 972)) (.bad 971))) (.bad 965)))) (.branch 4 4 (.branch 1 3 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 2 4 .skip (.bad 974)))) (.branch 1 5 (.branch 2 3 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 976))) (.branch 0 3 (.branch 0 2 (.branch 2 4 .skip (.bad 967)) (.bad 975)) (.bad 975))) (.branch 0 1 (.branch 2 3 .skip (.bad 963)) (.bad 973)))) (.bad 966))) (.bad 915)) (.branch 2 1 (.branch 4 4 (.branch 0 5 (.branch 6 1 .skip (.bad 915)) .skip) (.bad 965)) (.bad 964))) (.branch 0 3 (.branch 2 1 (.branch 4 4 (.branch 6 1 .skip (.bad 915)) (.bad 965)) (.bad 964)) (.bad 968))) (.branch 0 1 (.branch 2 1 (.branch 4 4 (.branch 6 1 .skip (.bad 915)) (.bad 965)) (.bad 964)) (.bad 962))) (.bad 911)) (.bad 65))
theorem node575_ok : node575.valid bad endpoint (put (put lower 4 3) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0)=true := by decide +kernel

def node565 : Tree 2893 209 := .branch 5 1 node566 node575
theorem node565_ok : node565.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node566_ok,node575_ok⟩

def node576 : Tree 2893 209 := (.bad 59)
theorem node576_ok : node576.valid bad endpoint (put (put lower 4 3) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5)=true := by decide +kernel

def node564 : Tree 2893 209 := .branch 10 1 node565 node576
theorem node564_ok : node564.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node565_ok,node576_ok⟩

def node577 : Tree 2893 209 := (.branch 1 5 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 1 2 (.branch 10 1 (.branch 0 5 .skip (.branch 1 1 .skip (.bad 977))) (.bad 59)) (.branch 0 1 (.branch 1 4 (.branch 10 1 .skip (.bad 59)) (.bad 920)) (.bad 978))) (.bad 912)) (.bad 911)) (.bad 910)) (.bad 920))
theorem node577_ok : node577.valid bad endpoint (put (put lower 4 3) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0)=true := by decide +kernel

def node563 : Tree 2893 209 := .branch 2 6 node564 node577
theorem node563_ok : node563.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node564_ok,node577_ok⟩
end Exhaustive51

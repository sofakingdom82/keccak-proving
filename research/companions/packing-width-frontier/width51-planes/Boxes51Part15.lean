import Bounds51
import Boxes51Part14
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node611 : Tree 2893 209 := (.bad 77)
theorem node611_ok : node611.valid bad endpoint (put (put lower 11 1) 5 2) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2)=true := by decide +kernel

def node587 : Tree 2893 209 := .branch 5 2 node588 node611
theorem node587_ok : node587.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node588_ok,node611_ok⟩

def node612 : Tree 2893 209 := (.bad 60)
theorem node612_ok : node612.valid bad endpoint (put (put lower 11 1) 4 3) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1)=true := by decide +kernel

def node586 : Tree 2893 209 := .branch 4 3 node587 node612
theorem node586_ok : node586.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node587_ok,node612_ok⟩

def node8 : Tree 2893 209 := .branch 11 1 node9 node586
theorem node8_ok : node8.valid bad endpoint lower (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node9_ok,node586_ok⟩

def node627 : Tree 2893 209 := (.branch 1 9 (.branch 4 2 (.branch 1 8 (.branch 5 1 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 2 1 .skip (.branch 0 4 .skip (.branch 4 1 .skip (.bad 1080)))))) (.branch 1 1 .skip (.branch 1 7 (.branch 4 1 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 2 1 .skip (.bad 1083)))) (.branch 1 4 .skip (.branch 0 3 (.branch 2 1 .skip (.bad 1082)) (.branch 1 5 (.branch 2 1 .skip (.bad 1082)) (.bad 1084))))) (.branch 2 1 (.branch 4 1 .skip (.bad 1081)) (.branch 0 1 (.branch 4 1 .skip (.bad 1082)) (.bad 1085)))))) (.branch 0 5 (.branch 2 1 (.branch 4 1 (.branch 0 4 .skip .skip) (.branch 5 1 .skip (.bad 1081))) (.branch 5 1 (.branch 4 1 .skip (.bad 1086)) (.branch 0 1 (.branch 4 1 .skip (.bad 1082)) (.bad 1085)))) .skip)) (.branch 5 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 1088))) (.branch 0 5 (.branch 1 7 (.branch 2 1 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 1087))) (.branch 0 1 .skip (.bad 1090))) (.bad 1074)) (.bad 1089)))) (.bad 1071))) (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 2 1 .skip (.branch 4 1 .skip (.bad 1086))) (.bad 1062)) (.bad 1074)) .skip))
theorem node627_ok : node627.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9) 11 0) 2 1)=true := by decide +kernel

def node629 : Tree 2893 209 := (.branch 4 2 (.branch 1 1 .skip (.branch 1 9 (.branch 4 1 (.branch 2 3 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 2 .skip (.branch 1 8 (.branch 1 3 .skip (.branch 1 4 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 0 4 .skip (.branch 2 4 .skip (.bad 1095))))) (.branch 2 4 (.branch 0 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad 1093)) (.bad 1094))) (.bad 1078))))) (.branch 0 1 (.branch 2 4 .skip (.bad 1078)) (.bad 1092))))) (.branch 1 5 (.branch 1 2 .skip (.branch 2 4 (.branch 0 3 .skip (.branch 1 4 .skip (.branch 2 3 .skip (.bad 1100)))) (.branch 0 3 (.branch 1 4 .skip (.bad 1098)) (.bad 1099)))) (.branch 1 8 (.branch 0 5 (.branch 1 6 (.branch 2 3 .skip (.bad 1097)) (.branch 0 1 (.branch 2 3 .skip (.bad 1097)) (.bad 1101))) (.bad 1096)) (.bad 1086)))) (.branch 0 3 (.branch 2 3 (.branch 0 2 (.branch 4 1 .skip (.bad 1086)) (.bad 1102)) (.bad 1076)) .skip))) (.bad 1075))
theorem node629_ok : node629.valid bad endpoint (put (put lower 6 2) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9) 11 0) 5 0)=true := by decide +kernel

def node630 : Tree 2893 209 := (.branch 2 4 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 4 1 (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 3 .skip (.bad 1104))) (.branch 1 5 (.branch 2 3 .skip (.bad 1105)) (.bad 1103))) (.bad 1091))) (.bad 1082)) (.bad 1091)) (.bad 1091)) (.bad 1091)) (.bad 1067))
theorem node630_ok : node630.valid bad endpoint (put (put (put lower 6 2) 2 2) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9) 11 0)=true := by decide +kernel

def node628 : Tree 2893 209 := .branch 5 1 node629 node630
theorem node628_ok : node628.valid bad endpoint (put (put lower 6 2) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node629_ok,node630_ok⟩

def node626 : Tree 2893 209 := .branch 2 2 node627 node628
theorem node626_ok : node626.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node627_ok,node628_ok⟩

def node631 : Tree 2893 209 := (.bad 93)
theorem node631_ok : node631.valid bad endpoint (put (put lower 6 2) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9)=true := by decide +kernel

def node625 : Tree 2893 209 := .branch 11 1 node626 node631
theorem node625_ok : node625.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node626_ok,node631_ok⟩

def node632 : Tree 2893 209 := (.branch 0 3 (.branch 2 2 (.branch 5 1 (.branch 4 1 (.branch 11 1 .skip (.bad 93)) (.branch 0 1 (.branch 2 1 (.branch 4 2 (.branch 11 1 .skip (.bad 93)) (.bad 1074)) (.bad 1086)) (.bad 1106))) (.bad 1062)) (.bad 1079)) .skip)
theorem node632_ok : node632.valid bad endpoint (put (put lower 6 2) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4)=true := by decide +kernel

def node624 : Tree 2893 209 := .branch 1 10 node625 node632
theorem node624_ok : node624.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node625_ok,node632_ok⟩

def node633 : Tree 2893 209 := (.branch 4 1 (.branch 5 1 (.branch 1 5 (.branch 11 1 (.branch 1 4 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 1108))) (.branch 0 1 .skip (.bad 1107))) (.bad 93)) (.branch 0 1 (.branch 1 6 (.branch 11 1 .skip (.bad 93)) (.bad 1078)) (.bad 1107))) (.bad 1067)) (.bad 1066))
theorem node633_ok : node633.valid bad endpoint (put (put lower 6 2) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5)=true := by decide +kernel

def node623 : Tree 2893 209 := .branch 2 5 node624 node633
theorem node623_ok : node623.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node624_ok,node633_ok⟩

def node634 : Tree 2893 209 := (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 1 2 (.branch 11 1 .skip (.bad 93)) (.branch 0 3 (.branch 1 3 (.branch 11 1 .skip (.bad 93)) (.bad 1077)) (.bad 1109))) (.bad 1067)) (.bad 1066)) (.bad 1077))
theorem node634_ok : node634.valid bad endpoint (put (put lower 6 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0)=true := by decide +kernel

def node622 : Tree 2893 209 := .branch 2 6 node623 node634
theorem node622_ok : node622.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node623_ok,node634_ok⟩

def node635 : Tree 2893 209 := (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 2 2 (.branch 11 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 1 .skip (.bad 1110))) (.branch 1 7 (.branch 2 1 .skip (.bad 1111)) (.bad 1112))) (.bad 1063))) (.bad 1014)) (.bad 1068)) (.bad 1072)) (.bad 1069)) (.bad 1068))
theorem node635_ok : node635.valid bad endpoint (put (put lower 6 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2)=true := by decide +kernel

def node621 : Tree 2893 209 := .branch 7 1 node622 node635
theorem node621_ok : node621.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6) 6 2)=true := Bool.and_eq_true_iff.mpr ⟨node622_ok,node635_ok⟩

def node636 : Tree 2893 209 := (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 1 10 (.branch 11 1 (.branch 1 9 (.branch 1 8 (.branch 2 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 4 .skip (.branch 1 7 (.branch 0 3 (.branch 1 6 .skip (.branch 2 2 .skip (.bad 1114))) (.branch 1 6 (.branch 2 2 .skip (.bad 1117)) (.bad 1116))) (.bad 1113)))) (.branch 0 1 (.branch 2 1 .skip (.bad 1113)) (.bad 1115))) (.branch 0 1 (.branch 2 1 .skip (.bad 1113)) (.bad 1115))) (.bad 93)) (.bad 5)) (.bad 96)) (.bad 71)) (.bad 54)) (.bad 19))
theorem node636_ok : node636.valid bad endpoint (put (put lower 6 2) 6 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6)=true := by decide +kernel

def node620 : Tree 2893 209 := .branch 6 3 node621 node636
theorem node620_ok : node620.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node621_ok,node636_ok⟩

def node637 : Tree 2893 209 := (.branch 2 8 (.branch 1 5 (.branch 1 2 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 3 (.branch 7 1 (.branch 11 1 .skip (.bad 93)) (.bad 1068)) (.bad 19)) (.bad 1067)) (.bad 1066)) (.bad 1060)) (.bad 1061)) (.bad 1061)) (.bad 18))
theorem node637_ok : node637.valid bad endpoint (put (put lower 6 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0)=true := by decide +kernel

def node619 : Tree 2893 209 := .branch 2 7 node620 node637
theorem node619_ok : node619.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node620_ok,node637_ok⟩

def node638 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 3 (.branch 7 1 (.branch 11 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1064)) (.branch 1 6 .skip (.bad 1118)))) (.bad 1015)) (.bad 153)) (.bad 97)) (.bad 1073)) (.bad 1070)) (.bad 1065))
theorem node638_ok : node638.valid bad endpoint (put (put lower 6 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1)=true := by decide +kernel

def node618 : Tree 2893 209 := .branch 8 1 node619 node638
theorem node618_ok : node618.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node619_ok,node638_ok⟩

def node639 : Tree 2893 209 := (.bad 90)
theorem node639_ok : node639.valid bad endpoint (put (put lower 6 2) 7 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0)=true := by decide +kernel

def node617 : Tree 2893 209 := .branch 7 2 node618 node639
theorem node617_ok : node617.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node618_ok,node639_ok⟩

def node640 : Tree 2893 209 := (.bad 92)
theorem node640_ok : node640.valid bad endpoint (put (put lower 6 2) 10 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0)=true := by decide +kernel

def node616 : Tree 2893 209 := .branch 10 1 node617 node640
theorem node616_ok : node616.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node617_ok,node640_ok⟩

def node641 : Tree 2893 209 := (.bad 91)
theorem node641_ok : node641.valid bad endpoint (put (put lower 6 2) 9 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1)=true := by decide +kernel

def node615 : Tree 2893 209 := .branch 9 1 node616 node641
theorem node615_ok : node615.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node616_ok,node641_ok⟩

def node642 : Tree 2893 209 := (.bad 75)
theorem node642_ok : node642.valid bad endpoint (put (put lower 6 2) 5 2) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2)=true := by decide +kernel

def node614 : Tree 2893 209 := .branch 5 2 node615 node642
theorem node614_ok : node614.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node615_ok,node642_ok⟩

def node643 : Tree 2893 209 := (.bad 56)
theorem node643_ok : node643.valid bad endpoint (put (put lower 6 2) 4 3) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1)=true := by decide +kernel

def node613 : Tree 2893 209 := .branch 4 3 node614 node643
theorem node613_ok : node613.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node614_ok,node643_ok⟩

def node7 : Tree 2893 209 := .branch 6 2 node8 node613
theorem node7_ok : node7.valid bad endpoint lower (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node8_ok,node613_ok⟩

def node644 : Tree 2893 209 := (.branch 5 1 (.branch 6 1 (.branch 4 1 (.branch 2 7 (.branch 7 1 (.branch 9 1 (.branch 10 1 (.branch 2 6 (.branch 2 5 (.branch 2 4 (.branch 1 10 (.branch 11 1 (.branch 1 9 (.branch 1 4 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 2 3 .skip (.bad 1123))) (.branch 2 1 .skip (.branch 2 2 (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 1 .skip (.bad 1125))) (.branch 0 3 (.branch 1 7 (.branch 2 3 .skip (.bad 1121)) (.bad 1122)) (.bad 1124)))))) (.branch 2 1 (.branch 0 3 .skip .skip) (.branch 0 1 (.branch 2 2 .skip (.bad 1122)) (.bad 1125)))) (.bad 115)) (.bad 6)) (.bad 23)) (.bad 23)) (.bad 23)) (.bad 114)) (.bad 113)) (.bad 98)) (.bad 23)) (.branch 2 1 (.branch 4 2 (.branch 7 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1120)) (.branch 1 6 .skip (.bad 1126)))) (.bad 115)) (.bad 114)) (.bad 113)) (.bad 98)) (.bad 58)) (.bad 1119))) (.bad 86)) (.bad 72))
theorem node644_ok : node644.valid bad endpoint (put lower 8 2) (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0)=true := by decide +kernel

def node6 : Tree 2893 209 := .branch 8 2 node7 node644
theorem node6_ok : node6.valid bad endpoint lower (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node7_ok,node644_ok⟩

def node658 : Tree 2893 209 := (.branch 4 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 1 8 .skip (.branch 0 3 .skip (.branch 0 4 .skip .skip))) (.branch 1 5 .skip (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 8 .skip (.bad 1137))) (.branch 1 7 .skip (.bad 1138)))) (.branch 1 6 .skip (.branch 1 7 (.branch 2 1 .skip (.bad 1139)) .skip))) (.bad 1133)))) (.branch 0 3 (.branch 2 2 (.branch 5 1 .skip (.bad 1127)) (.bad 1135)) .skip))) (.branch 0 3 (.branch 2 2 (.branch 5 1 .skip (.bad 1127)) (.bad 1135)) .skip)) (.branch 5 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 2 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 1142))) (.branch 1 7 (.branch 2 2 .skip (.bad 1144)) (.bad 1143))) (.bad 1141)))) (.branch 0 1 (.branch 2 1 .skip (.bad 1141)) (.bad 1140)))) (.branch 0 1 (.branch 2 1 .skip (.bad 1141)) (.bad 1140))) (.bad 1131)))
theorem node658_ok : node658.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0) 2 5) 11 0) 2 2)=true := by decide +kernel
end Exhaustive51

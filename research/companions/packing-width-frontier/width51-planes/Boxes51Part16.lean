import Bounds51
import Boxes51Part15
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node659 : Tree 2893 209 := (.branch 4 1 (.branch 1 10 (.branch 1 9 (.branch 5 1 (.branch 1 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 5 .skip (.bad 1147)))) (.branch 1 7 (.branch 2 4 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1149))) (.branch 0 3 (.branch 0 2 (.branch 2 5 .skip (.bad 1136)) (.bad 1148)) (.bad 1148))) (.branch 0 1 (.branch 2 4 .skip (.bad 1145)) (.bad 1146))))) (.bad 1133)) (.bad 1135)) (.bad 1135)) (.bad 1130))
theorem node659_ok : node659.valid bad endpoint (put (put lower 13 1) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0) 2 5) 11 0)=true := by decide +kernel

def node657 : Tree 2893 209 := .branch 2 3 node658 node659
theorem node657_ok : node657.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0) 2 5) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node658_ok,node659_ok⟩

def node660 : Tree 2893 209 := (.bad 128)
theorem node660_ok : node660.valid bad endpoint (put (put lower 13 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0) 2 5)=true := by decide +kernel

def node656 : Tree 2893 209 := .branch 11 1 node657 node660
theorem node656_ok : node656.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node657_ok,node660_ok⟩

def node661 : Tree 2893 209 := (.bad 29)
theorem node661_ok : node661.valid bad endpoint (put (put lower 13 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0)=true := by decide +kernel

def node655 : Tree 2893 209 := .branch 2 6 node656 node661
theorem node655_ok : node655.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node656_ok,node661_ok⟩

def node662 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 11 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 1151))) (.branch 0 1 (.branch 1 9 .skip (.bad 1128)) (.bad 1150))))) (.bad 128)) (.bad 1134)) (.bad 1132)) (.bad 1129))
theorem node662_ok : node662.valid bad endpoint (put (put lower 13 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1)=true := by decide +kernel

def node654 : Tree 2893 209 := .branch 6 1 node655 node662
theorem node654_ok : node654.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node655_ok,node662_ok⟩

def node663 : Tree 2893 209 := (.bad 62)
theorem node663_ok : node663.valid bad endpoint (put (put lower 13 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0)=true := by decide +kernel

def node653 : Tree 2893 209 := .branch 4 2 node654 node663
theorem node653_ok : node653.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node654_ok,node663_ok⟩

def node664 : Tree 2893 209 := (.bad 124)
theorem node664_ok : node664.valid bad endpoint (put (put lower 13 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0)=true := by decide +kernel

def node652 : Tree 2893 209 := .branch 10 1 node653 node664
theorem node652_ok : node652.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node653_ok,node664_ok⟩

def node665 : Tree 2893 209 := (.bad 118)
theorem node665_ok : node665.valid bad endpoint (put (put lower 13 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0)=true := by decide +kernel

def node651 : Tree 2893 209 := .branch 9 1 node652 node665
theorem node651_ok : node651.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node652_ok,node665_ok⟩

def node666 : Tree 2893 209 := (.bad 110)
theorem node666_ok : node666.valid bad endpoint (put (put lower 13 1) 8 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1)=true := by decide +kernel

def node650 : Tree 2893 209 := .branch 8 1 node651 node666
theorem node650_ok : node650.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node651_ok,node666_ok⟩

def node667 : Tree 2893 209 := (.bad 95)
theorem node667_ok : node667.valid bad endpoint (put (put lower 13 1) 6 2) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2)=true := by decide +kernel

def node649 : Tree 2893 209 := .branch 6 2 node650 node667
theorem node649_ok : node649.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node650_ok,node667_ok⟩

def node668 : Tree 2893 209 := (.bad 62)
theorem node668_ok : node668.valid bad endpoint (put (put lower 13 1) 4 3) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6)=true := by decide +kernel

def node648 : Tree 2893 209 := .branch 4 3 node649 node668
theorem node648_ok : node648.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node649_ok,node668_ok⟩

def node669 : Tree 2893 209 := (.bad 29)
theorem node669_ok : node669.valid bad endpoint (put (put lower 13 1) 2 7) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1)=true := by decide +kernel

def node647 : Tree 2893 209 := .branch 2 7 node648 node669
theorem node647_ok : node647.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node648_ok,node669_ok⟩

def node670 : Tree 2893 209 := (.bad 79)
theorem node670_ok : node670.valid bad endpoint (put (put lower 13 1) 5 2) (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0)=true := by decide +kernel

def node646 : Tree 2893 209 := .branch 5 2 node647 node670
theorem node646_ok : node646.valid bad endpoint (put lower 13 1) (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node647_ok,node670_ok⟩

def node671 : Tree 2893 209 := (.bad 100)
theorem node671_ok : node671.valid bad endpoint (put (put lower 13 1) 7 1) (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0)=true := by decide +kernel

def node645 : Tree 2893 209 := .branch 7 1 node646 node671
theorem node645_ok : node645.valid bad endpoint (put lower 13 1) (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node646_ok,node671_ok⟩

def node5 : Tree 2893 209 := .branch 13 1 node6 node645
theorem node5_ok : node5.valid bad endpoint lower (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node6_ok,node645_ok⟩

def node690 : Tree 2893 209 := (.branch 2 6 .skip (.branch 4 1 .skip (.bad 1156)))
theorem node690_ok : node690.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0) 5 0) 6 0) 1 0)=true := by decide +kernel

def node691 : Tree 2893 209 := (.branch 2 6 (.branch 1 2 (.branch 2 5 .skip (.branch 4 1 .skip (.bad 1156))) (.branch 1 3 (.branch 2 5 .skip (.branch 4 1 .skip (.bad 1156))) (.branch 2 5 (.branch 1 4 (.branch 2 4 .skip (.branch 4 1 .skip (.bad 1156))) (.branch 0 5 (.branch 1 5 (.branch 2 4 .skip (.branch 4 1 .skip (.bad 1156))) (.branch 2 1 .skip (.branch 2 4 (.branch 4 1 (.branch 0 4 .skip (.branch 1 7 .skip (.branch 2 3 .skip (.bad 1171)))) (.branch 2 2 .skip (.branch 0 1 (.branch 1 7 .skip (.bad 1174)) (.branch 1 6 (.branch 2 3 .skip (.bad 1172)) (.branch 0 2 (.branch 2 3 .skip (.bad 1173)) (.bad 1175)))))) (.branch 1 6 (.branch 4 1 .skip (.bad 1156)) (.branch 0 1 (.branch 4 1 .skip (.bad 1156)) (.bad 1176)))))) (.branch 1 7 (.branch 4 1 (.branch 1 5 .skip (.branch 2 4 .skip (.bad 1170))) (.branch 2 2 .skip (.branch 1 5 (.branch 2 3 .skip (.bad 1178)) (.bad 1177)))) .skip))) (.branch 1 5 (.branch 4 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 1179))) (.bad 1156)) (.bad 1169))))) (.branch 1 4 (.branch 0 3 (.branch 4 1 .skip (.bad 1156)) (.branch 1 2 (.branch 4 1 .skip (.bad 1156)) (.bad 1180))) (.bad 1166)))
theorem node691_ok : node691.valid bad endpoint (put (put lower 12 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0) 5 0) 6 0)=true := by decide +kernel

def node689 : Tree 2893 209 := .branch 1 1 node690 node691
theorem node689_ok : node689.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node690_ok,node691_ok⟩

def node692 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 .skip (.bad 1158)) (.branch 2 2 (.branch 1 4 .skip (.branch 4 1 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 1181))) (.bad 1158))) (.bad 1163)))
theorem node692_ok : node692.valid bad endpoint (put (put lower 12 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0) 5 0)=true := by decide +kernel

def node688 : Tree 2893 209 := .branch 6 1 node689 node692
theorem node688_ok : node688.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node689_ok,node692_ok⟩

def node693 : Tree 2893 209 := (.branch 2 3 (.branch 4 1 (.branch 6 1 (.branch 2 2 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 2 1 .skip (.bad 1183)))) (.branch 0 3 (.branch 1 7 .skip (.bad 1182)) (.branch 1 4 .skip (.branch 1 5 .skip (.bad 1184))))) (.bad 1161)) (.bad 1157)) (.bad 1160))
theorem node693_ok : node693.valid bad endpoint (put (put lower 12 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0)=true := by decide +kernel

def node687 : Tree 2893 209 := .branch 5 1 node688 node693
theorem node687_ok : node687.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node688_ok,node693_ok⟩

def node694 : Tree 2893 209 := (.bad 131)
theorem node694_ok : node694.valid bad endpoint (put (put lower 12 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7)=true := by decide +kernel

def node686 : Tree 2893 209 := .branch 13 1 node687 node694
theorem node686_ok : node686.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node687_ok,node694_ok⟩

def node695 : Tree 2893 209 := (.branch 2 3 (.branch 0 5 (.branch 0 4 (.branch 5 1 (.branch 6 1 (.branch 13 1 (.branch 2 2 (.branch 0 3 .skip (.branch 2 1 .skip (.branch 4 1 .skip (.bad 1188)))) (.branch 4 1 .skip (.bad 1174))) (.bad 131)) (.branch 0 2 (.branch 2 1 (.branch 4 1 (.branch 13 1 .skip (.bad 131)) (.bad 1158)) (.bad 1187)) (.bad 1185))) (.branch 2 1 (.branch 4 1 (.branch 6 1 (.branch 13 1 .skip (.bad 131)) (.bad 1161)) (.bad 1157)) (.bad 1186))) .skip) .skip) (.bad 1165))
theorem node695_ok : node695.valid bad endpoint (put (put lower 12 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8)=true := by decide +kernel

def node685 : Tree 2893 209 := .branch 1 8 node686 node695
theorem node685_ok : node685.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node686_ok,node695_ok⟩

def node696 : Tree 2893 209 := (.branch 0 3 (.branch 2 3 (.branch 6 1 (.branch 5 1 (.branch 13 1 (.branch 2 1 .skip (.branch 4 1 .skip (.branch 0 1 (.branch 2 2 .skip (.bad 1174)) (.bad 1188)))) (.bad 131)) (.branch 0 1 (.branch 2 1 (.branch 4 1 (.branch 13 1 .skip (.bad 131)) (.bad 1157)) (.bad 1186)) (.bad 1189))) (.bad 1153)) (.bad 1165)) .skip)
theorem node696_ok : node696.valid bad endpoint (put (put lower 12 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9)=true := by decide +kernel

def node684 : Tree 2893 209 := .branch 1 9 node685 node696
theorem node684_ok : node684.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node685_ok,node696_ok⟩
end Exhaustive51

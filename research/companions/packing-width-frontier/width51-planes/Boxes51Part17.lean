import Bounds51
import Boxes51Part16
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node697 : Tree 2893 209 := (.branch 0 3 (.branch 2 3 (.branch 4 1 (.branch 6 1 (.branch 0 2 (.branch 13 1 (.branch 5 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 1190))) (.branch 0 1 (.branch 2 1 .skip (.bad 1186)) (.bad 1189))) (.bad 131)) .skip) (.bad 1153)) (.bad 1152)) (.bad 1165)) .skip)
theorem node697_ok : node697.valid bad endpoint (put (put lower 12 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1)=true := by decide +kernel

def node683 : Tree 2893 209 := .branch 1 10 node684 node697
theorem node683_ok : node683.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node684_ok,node697_ok⟩

def node698 : Tree 2893 209 := (.branch 2 1 (.branch 5 1 (.branch 6 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1167)) (.branch 1 6 .skip (.bad 1191)))) (.bad 131)) (.bad 1158)) (.bad 1157)) (.bad 1168))
theorem node698_ok : node698.valid bad endpoint (put (put lower 12 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0)=true := by decide +kernel

def node682 : Tree 2893 209 := .branch 4 2 node683 node698
theorem node682_ok : node682.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node683_ok,node698_ok⟩

def node699 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 13 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 1193))) (.branch 0 1 (.branch 1 9 .skip (.bad 1154)) (.bad 1192))))) (.bad 131)) (.bad 1164)) (.bad 1162)) (.bad 1159)) (.bad 1155))
theorem node699_ok : node699.valid bad endpoint (put (put lower 12 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1)=true := by decide +kernel

def node681 : Tree 2893 209 := .branch 7 1 node682 node699
theorem node681_ok : node681.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node682_ok,node699_ok⟩

def node700 : Tree 2893 209 := (.bad 107)
theorem node700_ok : node700.valid bad endpoint (put (put lower 12 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0)=true := by decide +kernel

def node680 : Tree 2893 209 := .branch 7 2 node681 node700
theorem node680_ok : node680.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node681_ok,node700_ok⟩

def node701 : Tree 2893 209 := (.bad 127)
theorem node701_ok : node701.valid bad endpoint (put (put lower 12 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0)=true := by decide +kernel

def node679 : Tree 2893 209 := .branch 11 1 node680 node701
theorem node679_ok : node679.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node680_ok,node701_ok⟩

def node702 : Tree 2893 209 := (.bad 123)
theorem node702_ok : node702.valid bad endpoint (put (put lower 12 1) 10 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0)=true := by decide +kernel

def node678 : Tree 2893 209 := .branch 10 1 node679 node702
theorem node678_ok : node678.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node679_ok,node702_ok⟩

def node703 : Tree 2893 209 := (.bad 117)
theorem node703_ok : node703.valid bad endpoint (put (put lower 12 1) 9 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0)=true := by decide +kernel

def node677 : Tree 2893 209 := .branch 9 1 node678 node703
theorem node677_ok : node677.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node678_ok,node703_ok⟩

def node704 : Tree 2893 209 := (.bad 109)
theorem node704_ok : node704.valid bad endpoint (put (put lower 12 1) 8 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1)=true := by decide +kernel

def node676 : Tree 2893 209 := .branch 8 1 node677 node704
theorem node676_ok : node676.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node677_ok,node704_ok⟩

def node705 : Tree 2893 209 := (.bad 94)
theorem node705_ok : node705.valid bad endpoint (put (put lower 12 1) 6 2) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2)=true := by decide +kernel

def node675 : Tree 2893 209 := .branch 6 2 node676 node705
theorem node675_ok : node675.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node676_ok,node705_ok⟩

def node706 : Tree 2893 209 := (.bad 61)
theorem node706_ok : node706.valid bad endpoint (put (put lower 12 1) 4 3) (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6)=true := by decide +kernel

def node674 : Tree 2893 209 := .branch 4 3 node675 node706
theorem node674_ok : node674.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node675_ok,node706_ok⟩

def node707 : Tree 2893 209 := (.bad 28)
theorem node707_ok : node707.valid bad endpoint (put (put lower 12 1) 2 7) (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1)=true := by decide +kernel

def node673 : Tree 2893 209 := .branch 2 7 node674 node707
theorem node673_ok : node673.valid bad endpoint (put lower 12 1) (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node674_ok,node707_ok⟩

def node708 : Tree 2893 209 := (.bad 78)
theorem node708_ok : node708.valid bad endpoint (put (put lower 12 1) 5 2) (put (put (put (put upper 15 0) 14 0) 3 0) 9 1)=true := by decide +kernel

def node672 : Tree 2893 209 := .branch 5 2 node673 node708
theorem node672_ok : node672.valid bad endpoint (put lower 12 1) (put (put (put (put upper 15 0) 14 0) 3 0) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node673_ok,node708_ok⟩

def node4 : Tree 2893 209 := .branch 12 1 node5 node672
theorem node4_ok : node4.valid bad endpoint lower (put (put (put (put upper 15 0) 14 0) 3 0) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node5_ok,node672_ok⟩

def node709 : Tree 2893 209 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 1 (.branch 8 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 1 8 .skip (.branch 0 3 (.branch 1 9 .skip (.bad 7)) (.bad 1195)))) (.bad 118)) (.bad 117)) (.bad 116)) (.bad 121)) (.bad 108)) (.branch 2 2 (.branch 8 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1194)) (.branch 1 6 .skip (.bad 1196)))) (.bad 118)) (.bad 117)) (.bad 116)) (.bad 121)) (.bad 108)) (.bad 25))) (.bad 99)) (.bad 87)) (.bad 73)) (.bad 55))
theorem node709_ok : node709.valid bad endpoint (put lower 9 2) (put (put (put upper 15 0) 14 0) 3 0)=true := by decide +kernel

def node3 : Tree 2893 209 := .branch 9 2 node4 node709
theorem node3_ok : node3.valid bad endpoint lower (put (put (put upper 15 0) 14 0) 3 0)=true := Bool.and_eq_true_iff.mpr ⟨node4_ok,node709_ok⟩

def node738 : Tree 2893 209 := (.branch 3 2 (.branch 4 2 (.branch 9 1 .skip (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 1262))) (.branch 6 1 (.branch 7 1 .skip (.bad 1261)) (.bad 1260)))) (.branch 5 1 (.branch 8 1 .skip (.branch 9 1 .skip (.bad 163))) (.branch 7 1 (.branch 8 1 .skip (.bad 1264)) (.bad 1263)))) (.branch 7 1 (.branch 8 1 (.branch 4 1 .skip (.branch 5 1 (.branch 3 4 .skip (.branch 9 1 .skip (.bad 1269))) (.branch 9 1 .skip (.bad 1270)))) (.branch 9 1 (.branch 5 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1275))) (.branch 4 1 .skip (.bad 1279))) (.bad 1268))) (.branch 6 1 (.branch 9 1 (.branch 8 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1282))) (.branch 4 1 .skip (.bad 1287))) (.bad 1267)) (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 154)) (.bad 153)) (.bad 1286)))))
theorem node738_ok : node738.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0) 0 0)=true := by decide +kernel

def node740 : Tree 2893 209 := (.branch 3 2 (.branch 5 1 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad 1261)) (.bad 1260)))) (.branch 6 1 (.branch 8 1 .skip (.branch 9 1 .skip (.bad 146))) (.branch 8 1 (.branch 9 1 .skip (.bad 1262)) (.bad 1281)))) (.branch 7 1 (.branch 9 1 (.branch 5 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 8 1 .skip (.bad 1277)))) (.branch 8 1 (.branch 3 4 .skip (.branch 4 2 .skip (.bad 1273))) (.branch 4 1 .skip (.bad 1279)))) (.branch 4 2 (.branch 5 1 (.branch 8 1 .skip (.bad 1268)) (.branch 3 3 (.branch 6 1 .skip (.bad 1262)) (.bad 1291))) (.bad 1266))) (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1282))) (.bad 1267)) (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.bad 1289)) (.bad 1287)) (.bad 1283))) (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 154)) (.bad 153)) (.bad 1286)))))
theorem node740_ok : node740.valid bad endpoint (put (put lower 3 1) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0) 0 1)=true := by decide +kernel

def node742 : Tree 2893 209 := (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 7 1 (.branch 8 1 .skip (.bad 163)) (.bad 1261)))) (.branch 9 1 (.branch 7 1 .skip (.branch 8 1 .skip (.bad 153))) (.branch 4 1 (.branch 7 1 .skip (.bad 154)) (.bad 1260)))) (.branch 7 1 (.branch 8 1 (.branch 4 2 (.branch 6 1 .skip (.branch 3 3 .skip (.branch 9 1 .skip (.bad 1292)))) (.branch 9 1 (.branch 3 4 .skip (.branch 5 1 .skip (.bad 1273))) (.bad 1266))) (.branch 5 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1275))) (.bad 1268)) (.branch 4 1 (.branch 3 4 (.branch 6 1 .skip (.bad 1281)) (.bad 1278)) (.bad 1279)))) (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1282))) (.bad 1267)) (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.bad 1289)) (.bad 1287)) (.bad 1283))) (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 154)) (.bad 153)) (.bad 1286)))))
theorem node742_ok : node742.valid bad endpoint (put (put (put lower 3 1) 0 1) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0) 0 2)=true := by decide +kernel

def node744 : Tree 2893 209 := (.branch 4 1 (.branch 8 1 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.branch 9 1 .skip (.bad 1262))))) (.branch 9 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad 156)) (.bad 146)))) (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.branch 9 1 .skip (.bad 163))) (.branch 8 1 (.branch 9 1 .skip (.bad 1261)) (.bad 1287))) (.branch 9 1 (.branch 8 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad 1265))) (.branch 4 2 (.branch 5 1 .skip (.bad 171)) (.bad 170))) (.bad 1260))))
theorem node744_ok : node744.valid bad endpoint (put (put (put (put lower 3 1) 0 1) 0 2) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0) 3 1)=true := by decide +kernel

def node745 : Tree 2893 209 := (.branch 7 1 (.branch 8 1 (.branch 4 2 (.branch 5 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 9 1 .skip (.bad 1269)))) (.branch 9 1 .skip (.branch 3 3 (.branch 4 1 .skip (.bad 1270)) (.bad 1291)))) (.branch 9 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 1274))) (.bad 1266))) (.branch 5 1 (.branch 9 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1275))) (.branch 3 3 .skip (.bad 1276))) (.bad 1268)) (.branch 4 1 (.branch 3 4 (.branch 9 1 .skip (.bad 146)) (.bad 1278)) (.bad 1279)))) (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 3 4 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1282))) (.branch 5 1 .skip (.bad 1284))) (.bad 1267)) (.branch 3 3 (.branch 4 1 (.branch 9 1 .skip (.bad 178)) (.bad 1287)) (.bad 1283))) (.branch 4 1 (.branch 5 1 (.branch 8 1 (.branch 9 1 .skip (.bad 154)) (.bad 153)) (.bad 1288)) (.bad 1286))))
theorem node745_ok : node745.valid bad endpoint (put (put (put (put (put lower 3 1) 0 1) 0 2) 0 3) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0)=true := by decide +kernel

def node743 : Tree 2893 209 := .branch 3 2 node744 node745
theorem node743_ok : node743.valid bad endpoint (put (put (put (put lower 3 1) 0 1) 0 2) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0)=true := Bool.and_eq_true_iff.mpr ⟨node744_ok,node745_ok⟩

def node741 : Tree 2893 209 := .branch 0 3 node742 node743
theorem node741_ok : node741.valid bad endpoint (put (put (put lower 3 1) 0 1) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0)=true := Bool.and_eq_true_iff.mpr ⟨node742_ok,node743_ok⟩

def node739 : Tree 2893 209 := .branch 0 2 node740 node741
theorem node739_ok : node739.valid bad endpoint (put (put lower 3 1) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0)=true := Bool.and_eq_true_iff.mpr ⟨node740_ok,node741_ok⟩

def node737 : Tree 2893 209 := .branch 0 1 node738 node739
theorem node737_ok : node737.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 2 0)=true := Bool.and_eq_true_iff.mpr ⟨node738_ok,node739_ok⟩

def node749 : Tree 2893 209 := (.branch 3 2 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad 1260)) (.bad 1294)))) (.branch 6 1 (.branch 9 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 7 1 .skip (.bad 1296)))) (.branch 5 1 (.branch 7 1 .skip (.bad 1267)) (.branch 3 3 (.branch 4 1 .skip (.bad 1270)) (.bad 1291)))) (.branch 7 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 1298))) (.bad 1295)) (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.bad 1288)) (.bad 1286)) (.bad 1299)))))
theorem node749_ok : node749.valid bad endpoint (put (put lower 3 1) 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 8 0) 0 0) 2 1)=true := by decide +kernel

def node752 : Tree 2893 209 := (.branch 3 4 (.branch 2 3 (.branch 6 1 .skip (.branch 3 2 .skip (.branch 9 1 .skip (.bad 1295)))) (.branch 9 1 (.branch 4 1 (.branch 2 5 .skip (.branch 3 2 .skip (.branch 6 1 .skip (.branch 5 1 (.branch 2 7 .skip (.branch 3 3 .skip (.row 83))) (.bad 1306))))) (.branch 5 1 (.branch 2 5 .skip (.branch 2 6 .skip (.branch 3 2 .skip (.branch 6 1 .skip (.bad 1310))))) (.branch 6 1 (.branch 3 3 (.branch 2 7 .skip (.branch 3 2 .skip (.row 84))) (.branch 2 5 .skip (.bad 1312))) (.branch 2 4 .skip (.bad 1311))))) (.branch 5 1 (.branch 6 1 (.branch 4 1 (.branch 2 4 .skip (.branch 3 3 .skip (.bad 1313))) (.branch 2 5 .skip (.bad 1315))) (.bad 1305)) (.branch 2 4 (.branch 3 2 (.branch 4 1 .skip (.bad 1294)) (.bad 1318)) (.bad 1314))))) (.branch 9 1 (.branch 2 5 (.branch 6 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad 1300)) (.bad 1322))) (.branch 6 1 (.branch 4 1 (.branch 2 6 .skip (.branch 5 1 .skip (.branch 2 7 (.row 85) (.bad 1321)))) (.branch 2 6 (.branch 5 1 .skip (.bad 1323)) (.bad 1320))) (.bad 1319))) (.bad 1301)))
theorem node752_ok : node752.valid bad endpoint (put (put (put lower 3 1) 2 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 8 0) 0 0) 7 0) 4 1)=true := by decide +kernel

def node753 : Tree 2893 209 := (.branch 2 7 (.branch 9 1 (.branch 5 1 (.branch 2 3 .skip (.branch 6 1 (.branch 2 5 .skip (.branch 3 3 .skip (.branch 3 4 (.branch 2 6 .skip (.row 86)) (.bad 1324)))) (.branch 3 2 .skip (.bad 1330)))) (.branch 3 3 (.branch 2 6 (.branch 6 1 .skip (.bad 1329)) (.bad 1327)) (.bad 1328))) (.bad 1302)) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 1302)) (.bad 1325)) (.bad 1327)) (.bad 1326)))
theorem node753_ok : node753.valid bad endpoint (put (put (put (put lower 3 1) 2 1) 2 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 8 0) 0 0) 7 0)=true := by decide +kernel

def node751 : Tree 2893 209 := .branch 4 2 node752 node753
theorem node751_ok : node751.valid bad endpoint (put (put (put lower 3 1) 2 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 1 0) 8 0) 0 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node752_ok,node753_ok⟩
end Exhaustive51

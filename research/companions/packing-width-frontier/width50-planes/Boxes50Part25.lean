import Bounds50
import Boxes50Part24
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1023 : Tree 2205 125 := .branch 9 1 node1024 node1027
theorem node1023_ok : node1023.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1024_ok,node1027_ok⟩

def node1028 : Tree 2205 125 := (.branch 0 3 (.branch 2 2 (.branch 4 1 (.branch 9 1 (.branch 0 1 .skip (.branch 3 1 .skip (.bad 1776))) (.bad 111)) (.bad 1767)) (.bad 1765)) .skip)
theorem node1028_ok : node1028.valid bad endpoint (put (put (put lower 2 1) 12 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9)=true := by decide +kernel

def node1022 : Tree 2205 125 := .branch 1 9 node1023 node1028
theorem node1022_ok : node1022.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1023_ok,node1028_ok⟩

def node1029 : Tree 2205 125 := (.branch 0 3 (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 9 1 .skip (.bad 111)) (.bad 1767)) (.bad 291)) (.bad 1765)) .skip)
theorem node1029_ok : node1029.valid bad endpoint (put (put (put lower 2 1) 12 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1)=true := by decide +kernel

def node1021 : Tree 2205 125 := .branch 1 10 node1022 node1029
theorem node1021_ok : node1021.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1022_ok,node1029_ok⟩

def node1030 : Tree 2205 125 := (.branch 2 2 (.branch 4 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 1766)) (.branch 0 3 (.branch 1 6 .skip (.bad 1789)) (.bad 1788)))) (.bad 111)) (.bad 602)) (.bad 1769))
theorem node1030_ok : node1030.valid bad endpoint (put (put (put lower 2 1) 12 1) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0)=true := by decide +kernel

def node1020 : Tree 2205 125 := .branch 3 2 node1021 node1030
theorem node1020_ok : node1020.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1021_ok,node1030_ok⟩

def node1031 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1768)) (.branch 1 6 .skip (.bad 1790)))) (.bad 111)) (.bad 215)) (.bad 296)) (.bad 1770))
theorem node1031_ok : node1031.valid bad endpoint (put (put (put lower 2 1) 12 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1)=true := by decide +kernel

def node1019 : Tree 2205 125 := .branch 5 1 node1020 node1031
theorem node1019_ok : node1019.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node1020_ok,node1031_ok⟩

def node1032 : Tree 2205 125 := (.bad 111)
theorem node1032_ok : node1032.valid bad endpoint (put (put (put lower 2 1) 12 1) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5)=true := by decide +kernel

def node1018 : Tree 2205 125 := .branch 9 2 node1019 node1032
theorem node1018_ok : node1018.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1019_ok,node1032_ok⟩

def node1033 : Tree 2205 125 := (.bad 28)
theorem node1033_ok : node1033.valid bad endpoint (put (put (put lower 2 1) 12 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2)=true := by decide +kernel

def node1017 : Tree 2205 125 := .branch 2 6 node1018 node1033
theorem node1017_ok : node1017.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1018_ok,node1033_ok⟩

def node1034 : Tree 2205 125 := (.bad 48)
theorem node1034_ok : node1034.valid bad endpoint (put (put (put lower 2 1) 12 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0)=true := by decide +kernel

def node1016 : Tree 2205 125 := .branch 3 3 node1017 node1034
theorem node1016_ok : node1016.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1017_ok,node1034_ok⟩

def node1035 : Tree 2205 125 := (.bad 104)
theorem node1035_ok : node1035.valid bad endpoint (put (put (put lower 2 1) 12 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0)=true := by decide +kernel

def node1015 : Tree 2205 125 := .branch 8 1 node1016 node1035
theorem node1015_ok : node1015.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1016_ok,node1035_ok⟩

def node1036 : Tree 2205 125 := (.bad 95)
theorem node1036_ok : node1036.valid bad endpoint (put (put (put lower 2 1) 12 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6)=true := by decide +kernel

def node1014 : Tree 2205 125 := .branch 7 1 node1015 node1036
theorem node1014_ok : node1014.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1015_ok,node1036_ok⟩

def node1037 : Tree 2205 125 := (.bad 28)
theorem node1037_ok : node1037.valid bad endpoint (put (put (put lower 2 1) 12 1) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1)=true := by decide +kernel

def node1013 : Tree 2205 125 := .branch 2 7 node1014 node1037
theorem node1013_ok : node1013.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1014_ok,node1037_ok⟩

def node1038 : Tree 2205 125 := (.bad 61)
theorem node1038_ok : node1038.valid bad endpoint (put (put (put lower 2 1) 12 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0)=true := by decide +kernel

def node1012 : Tree 2205 125 := .branch 4 2 node1013 node1038
theorem node1012_ok : node1012.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1013_ok,node1038_ok⟩

def node1039 : Tree 2205 125 := (.bad 632)
theorem node1039_ok : node1039.valid bad endpoint (put (put (put lower 2 1) 12 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0)=true := by decide +kernel

def node1011 : Tree 2205 125 := .branch 6 1 node1012 node1039
theorem node1011_ok : node1011.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1012_ok,node1039_ok⟩

def node385 : Tree 2205 125 := .branch 12 1 node386 node1011
theorem node385_ok : node385.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node386_ok,node1011_ok⟩

def node1057 : Tree 2205 125 := (.branch 1 1 .skip (.branch 0 1 (.branch 2 2 .skip (.branch 3 1 .skip (.branch 4 1 .skip (.bad 1805)))) (.branch 1 7 (.branch 3 1 (.branch 1 6 .skip (.branch 2 2 .skip (.branch 0 2 .skip (.branch 4 1 .skip (.bad 1806))))) (.branch 4 1 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 2 2 .skip (.bad 1807)))) (.branch 1 4 .skip (.branch 0 3 (.branch 2 2 .skip (.bad 1805)) (.branch 1 5 (.branch 2 2 .skip (.bad 1805)) (.bad 1808)))))) (.branch 2 2 (.branch 3 1 (.branch 0 5 .skip .skip) (.branch 4 1 .skip (.bad 1810))) (.branch 3 1 (.branch 4 1 .skip (.bad 1804)) (.bad 1809))))))
theorem node1057_ok : node1057.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0) 3 1) 1 7) 2 2)=true := by decide +kernel

def node1058 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 1813)))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1812)) (.bad 1814)))) (.branch 4 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1811)) (.branch 1 5 .skip (.bad 1815)))) (.bad 1805))) (.branch 1 1 .skip (.branch 4 1 (.branch 1 2 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 3 1 .skip (.bad 1819)))) (.branch 0 1 (.branch 3 1 .skip (.bad 1817)) (.branch 1 6 (.branch 0 5 (.branch 3 1 .skip (.bad 1817)) (.bad 1818)) (.bad 1816))))) (.bad 1799))))
theorem node1058_ok : node1058.valid bad endpoint (put (put (put lower 2 1) 11 1) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0) 3 1) 1 7)=true := by decide +kernel

def node1056 : Tree 2205 125 := .branch 2 3 node1057 node1058
theorem node1056_ok : node1056.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0) 3 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1057_ok,node1058_ok⟩

def node1059 : Tree 2205 125 := (.branch 0 5 (.branch 0 4 (.branch 2 2 (.branch 4 1 .skip (.branch 0 1 (.branch 3 1 .skip (.bad 1810)) (.bad 1820))) (.branch 2 3 (.branch 3 1 (.branch 4 1 .skip (.bad 1804)) (.branch 0 1 (.branch 4 1 .skip (.bad 1805)) (.bad 1809))) (.bad 1801))) .skip) .skip)
theorem node1059_ok : node1059.valid bad endpoint (put (put (put lower 2 1) 11 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0) 3 1)=true := by decide +kernel

def node1055 : Tree 2205 125 := .branch 1 8 node1056 node1059
theorem node1055_ok : node1055.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1056_ok,node1059_ok⟩

def node1060 : Tree 2205 125 := (.branch 2 3 (.branch 4 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 1822))) (.branch 0 5 (.branch 1 7 (.branch 2 2 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 1821))) (.branch 0 1 .skip (.bad 1824))) (.bad 1792)) (.bad 1823)))) (.bad 506)) (.bad 1798))
theorem node1060_ok : node1060.valid bad endpoint (put (put (put lower 2 1) 11 1) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0)=true := by decide +kernel

def node1054 : Tree 2205 125 := .branch 3 2 node1055 node1060
theorem node1054_ok : node1054.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1055_ok,node1060_ok⟩

def node1061 : Tree 2205 125 := (.bad 118)
theorem node1061_ok : node1061.valid bad endpoint (put (put (put lower 2 1) 11 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4)=true := by decide +kernel

def node1053 : Tree 2205 125 := .branch 12 1 node1054 node1061
theorem node1053_ok : node1053.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1054_ok,node1061_ok⟩

def node1062 : Tree 2205 125 := (.branch 3 1 (.branch 4 1 (.branch 1 4 (.branch 12 1 .skip (.bad 118)) (.branch 0 3 (.branch 1 5 (.branch 12 1 .skip (.bad 118)) (.bad 1803)) (.bad 1825))) (.bad 1799)) (.bad 1796))
theorem node1062_ok : node1062.valid bad endpoint (put (put (put lower 2 1) 11 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5)=true := by decide +kernel

def node1052 : Tree 2205 125 := .branch 2 5 node1053 node1062
theorem node1052_ok : node1052.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1053_ok,node1062_ok⟩

def node1063 : Tree 2205 125 := (.branch 1 4 (.branch 3 1 (.branch 4 1 (.branch 12 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 1826))) (.bad 118)) (.bad 1799)) (.bad 1796)) (.bad 1802))
theorem node1063_ok : node1063.valid bad endpoint (put (put (put lower 2 1) 11 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8)=true := by decide +kernel

def node1051 : Tree 2205 125 := .branch 2 6 node1052 node1063
theorem node1051_ok : node1051.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1052_ok,node1063_ok⟩

def node1064 : Tree 2205 125 := (.branch 0 3 (.branch 2 4 (.branch 3 1 (.branch 2 3 (.branch 12 1 (.branch 4 1 .skip (.branch 0 1 (.branch 2 2 .skip (.bad 1804)) (.bad 1820))) (.bad 118)) (.bad 1801)) (.bad 1791)) (.bad 1801)) .skip)
theorem node1064_ok : node1064.valid bad endpoint (put (put (put lower 2 1) 11 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0)=true := by decide +kernel
end Exhaustive50

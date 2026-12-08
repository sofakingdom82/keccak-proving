import Bounds50
import Boxes50Part25
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1050 : Tree 2205 125 := .branch 1 9 node1051 node1064
theorem node1050_ok : node1050.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1051_ok,node1064_ok⟩

def node1065 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 2 3 (.branch 12 1 (.branch 1 5 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 1828))) (.branch 0 5 (.branch 1 8 (.branch 2 2 (.branch 0 2 .skip (.branch 1 7 .skip (.bad 1827))) (.branch 0 1 .skip (.bad 1830))) (.bad 1793)) (.bad 1829)))) (.bad 118)) (.bad 1800)) (.bad 225)) (.bad 1797)) (.bad 1800))
theorem node1065_ok : node1065.valid bad endpoint (put (put (put lower 2 1) 11 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9)=true := by decide +kernel

def node1049 : Tree 2205 125 := .branch 5 1 node1050 node1065
theorem node1049_ok : node1049.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1050_ok,node1065_ok⟩

def node1066 : Tree 2205 125 := (.branch 0 3 (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 2 3 (.branch 12 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 1831))) (.bad 118)) (.bad 1801)) .skip) (.bad 1793)) (.bad 221)) (.bad 1791)) (.bad 1801)) .skip)
theorem node1066_ok : node1066.valid bad endpoint (put (put (put lower 2 1) 11 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0)=true := by decide +kernel

def node1048 : Tree 2205 125 := .branch 1 10 node1049 node1066
theorem node1048_ok : node1048.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1049_ok,node1066_ok⟩

def node1067 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1794)) (.branch 1 6 .skip (.bad 1832)))) (.bad 118)) (.bad 228)) (.bad 226)) (.bad 299)) (.bad 1795))
theorem node1067_ok : node1067.valid bad endpoint (put (put (put lower 2 1) 11 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2)=true := by decide +kernel

def node1047 : Tree 2205 125 := .branch 6 1 node1048 node1067
theorem node1047_ok : node1047.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1048_ok,node1067_ok⟩

def node1068 : Tree 2205 125 := (.bad 651)
theorem node1068_ok : node1068.valid bad endpoint (put (put (put lower 2 1) 11 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1)=true := by decide +kernel

def node1046 : Tree 2205 125 := .branch 3 3 node1047 node1068
theorem node1046_ok : node1046.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1047_ok,node1068_ok⟩

def node1069 : Tree 2205 125 := (.bad 90)
theorem node1069_ok : node1069.valid bad endpoint (put (put (put lower 2 1) 11 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0)=true := by decide +kernel

def node1045 : Tree 2205 125 := .branch 6 2 node1046 node1069
theorem node1045_ok : node1045.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1046_ok,node1069_ok⟩

def node1070 : Tree 2205 125 := (.bad 110)
theorem node1070_ok : node1070.valid bad endpoint (put (put (put lower 2 1) 11 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0)=true := by decide +kernel

def node1044 : Tree 2205 125 := .branch 9 1 node1045 node1070
theorem node1044_ok : node1044.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1045_ok,node1070_ok⟩

def node1071 : Tree 2205 125 := (.bad 103)
theorem node1071_ok : node1071.valid bad endpoint (put (put (put lower 2 1) 11 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0)=true := by decide +kernel

def node1043 : Tree 2205 125 := .branch 8 1 node1044 node1071
theorem node1043_ok : node1043.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1044_ok,node1071_ok⟩

def node1072 : Tree 2205 125 := (.bad 634)
theorem node1072_ok : node1072.valid bad endpoint (put (put (put lower 2 1) 11 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6)=true := by decide +kernel

def node1042 : Tree 2205 125 := .branch 7 1 node1043 node1072
theorem node1042_ok : node1042.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1043_ok,node1072_ok⟩

def node1073 : Tree 2205 125 := (.bad 27)
theorem node1073_ok : node1073.valid bad endpoint (put (put (put lower 2 1) 11 1) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1)=true := by decide +kernel

def node1041 : Tree 2205 125 := .branch 2 7 node1042 node1073
theorem node1041_ok : node1041.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1042_ok,node1073_ok⟩

def node1074 : Tree 2205 125 := (.bad 643)
theorem node1074_ok : node1074.valid bad endpoint (put (put (put lower 2 1) 11 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0)=true := by decide +kernel

def node1040 : Tree 2205 125 := .branch 4 2 node1041 node1074
theorem node1040_ok : node1040.valid bad endpoint (put (put lower 2 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1041_ok,node1074_ok⟩

def node384 : Tree 2205 125 := .branch 11 1 node385 node1040
theorem node384_ok : node384.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node385_ok,node1040_ok⟩

def node1092 : Tree 2205 125 := (.branch 2 2 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 8 (.branch 2 3 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 3 1 .skip (.bad 1854))))) (.branch 1 1 .skip (.branch 1 7 (.branch 3 1 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 4 .skip (.bad 1855))))) (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 4 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 1858))) (.branch 1 4 .skip (.bad 1859))))) (.branch 0 1 (.branch 2 4 .skip (.bad 1857)) (.bad 1856))))) (.branch 0 5 (.branch 3 1 (.branch 2 4 .skip (.bad 1850)) (.branch 0 1 (.branch 2 4 .skip (.bad 1857)) (.bad 1856))) .skip)))) (.branch 2 4 (.branch 3 1 (.branch 0 3 .skip (.branch 2 3 .skip (.bad 1860))) (.bad 1853)) (.bad 1850))))
theorem node1092_ok : node1092.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1) 2 4) 1 8) 5 0)=true := by decide +kernel

def node1093 : Tree 2205 125 := (.branch 3 1 (.branch 2 4 (.branch 1 8 (.branch 2 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 4 .skip (.branch 1 7 (.branch 0 3 (.branch 1 6 .skip (.branch 2 3 .skip (.bad 1863))) (.branch 1 6 (.branch 2 3 .skip (.bad 1867)) (.bad 1866))) (.bad 1862)))) (.branch 0 1 (.branch 2 2 .skip (.bad 1862)) (.bad 1861))) (.bad 1845)) (.branch 2 2 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 1864)) (.bad 1868)))) (.bad 1865)))
theorem node1093_ok : node1093.valid bad endpoint (put (put (put lower 2 1) 10 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1) 2 4) 1 8)=true := by decide +kernel

def node1091 : Tree 2205 125 := .branch 5 1 node1092 node1093
theorem node1091_ok : node1091.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1) 2 4) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1092_ok,node1093_ok⟩

def node1094 : Tree 2205 125 := (.branch 0 3 (.branch 2 2 (.branch 5 1 .skip (.branch 0 1 (.branch 3 1 .skip (.bad 1864)) (.bad 1861))) (.branch 3 1 (.branch 2 4 (.branch 5 1 (.branch 0 1 .skip (.branch 2 3 .skip (.bad 1869))) (.bad 1862)) (.bad 1850)) (.bad 1853))) .skip)
theorem node1094_ok : node1094.valid bad endpoint (put (put (put lower 2 1) 10 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1) 2 4)=true := by decide +kernel

def node1090 : Tree 2205 125 := .branch 1 9 node1091 node1094
theorem node1090_ok : node1090.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1091_ok,node1094_ok⟩

def node1095 : Tree 2205 125 := (.branch 1 5 (.branch 5 1 (.branch 3 1 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 1872))) (.branch 0 3 (.branch 1 4 .skip (.bad 1871)) (.branch 1 2 .skip (.bad 1873)))) (.bad 1845)) (.branch 0 1 (.branch 1 7 (.branch 3 1 (.branch 5 1 .skip (.bad 1845)) (.bad 1871)) (.bad 1850)) (.bad 1870)))
theorem node1095_ok : node1095.valid bad endpoint (put (put (put lower 2 1) 10 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1)=true := by decide +kernel

def node1089 : Tree 2205 125 := .branch 2 5 node1090 node1095
theorem node1089_ok : node1089.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1090_ok,node1095_ok⟩

def node1096 : Tree 2205 125 := (.branch 2 5 (.branch 2 4 (.branch 1 9 (.branch 5 1 (.branch 1 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 3 .skip (.bad 1877)))) (.branch 1 7 (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1879))) (.branch 0 3 (.branch 0 2 (.branch 2 3 .skip (.bad 1874)) (.bad 1878)) (.bad 1878))) (.branch 0 1 (.branch 2 2 .skip (.bad 1875)) (.bad 1876))))) (.bad 519)) (.bad 514)) (.bad 1843)) (.bad 1843))
theorem node1096_ok : node1096.valid bad endpoint (put (put (put lower 2 1) 10 1) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0)=true := by decide +kernel

def node1088 : Tree 2205 125 := .branch 3 2 node1089 node1096
theorem node1088_ok : node1088.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1089_ok,node1096_ok⟩

def node1097 : Tree 2205 125 := (.branch 3 2 (.branch 2 5 (.branch 1 9 (.branch 5 1 (.branch 2 3 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 1 .skip (.bad 1882))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 2 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 1 .skip (.bad 1886)))) (.branch 3 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1887))) (.branch 0 3 (.branch 1 6 .skip (.bad 1884)) (.branch 1 4 .skip (.bad 1888))))) (.branch 2 2 (.branch 3 1 .skip (.bad 1882)) (.bad 1885))))) (.branch 0 5 (.branch 0 4 (.branch 2 2 (.branch 3 1 .skip (.bad 1882)) (.branch 0 1 (.branch 3 1 .skip (.bad 1884)) (.bad 1885))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 1 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 1889))) (.branch 0 3 (.branch 1 5 .skip (.bad 1883)) (.branch 1 3 .skip (.bad 1890))))) (.bad 1881)) (.bad 1880)) (.bad 1880)) (.bad 1880)))) (.bad 1849)) (.bad 1835)) (.bad 1844)) (.bad 1848))
theorem node1097_ok : node1097.valid bad endpoint (put (put (put lower 2 1) 10 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0)=true := by decide +kernel

def node1087 : Tree 2205 125 := .branch 4 1 node1088 node1097
theorem node1087_ok : node1087.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1088_ok,node1097_ok⟩

def node1098 : Tree 2205 125 := (.bad 115)
theorem node1098_ok : node1098.valid bad endpoint (put (put (put lower 2 1) 10 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9)=true := by decide +kernel

def node1086 : Tree 2205 125 := .branch 12 1 node1087 node1098
theorem node1086_ok : node1086.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1087_ok,node1098_ok⟩

def node1099 : Tree 2205 125 := (.branch 0 3 (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 3 2 (.branch 12 1 (.branch 3 1 .skip (.branch 0 1 (.branch 2 2 .skip (.bad 1853)) (.bad 1891))) (.bad 115)) (.bad 514)) .skip) (.bad 237)) (.bad 1835)) (.bad 1852)) .skip)
theorem node1099_ok : node1099.valid bad endpoint (put (put (put lower 2 1) 10 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5)=true := by decide +kernel

def node1085 : Tree 2205 125 := .branch 1 10 node1086 node1099
theorem node1085_ok : node1085.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1086_ok,node1099_ok⟩

def node1100 : Tree 2205 125 := (.branch 1 5 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 1892))) (.bad 1851)) (.bad 115)) (.bad 1845)) (.bad 1844)) (.bad 1842)) (.bad 1851))
theorem node1100_ok : node1100.valid bad endpoint (put (put (put lower 2 1) 10 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0)=true := by decide +kernel

def node1084 : Tree 2205 125 := .branch 2 6 node1085 node1100
theorem node1084_ok : node1084.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1085_ok,node1100_ok⟩

def node1101 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 3 (.branch 12 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 1893))) (.branch 1 7 (.branch 2 2 .skip (.bad 1894)) (.bad 1895))) (.bad 1837))) (.bad 115)) (.bad 1846)) (.bad 244)) (.bad 240)) (.bad 1847)) (.bad 1846))
theorem node1101_ok : node1101.valid bad endpoint (put (put (put lower 2 1) 10 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2)=true := by decide +kernel
end Exhaustive50

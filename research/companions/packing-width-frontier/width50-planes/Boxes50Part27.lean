import Bounds50
import Boxes50Part26
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1083 : Tree 2205 125 := .branch 6 1 node1084 node1101
theorem node1083_ok : node1083.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1084_ok,node1101_ok⟩

def node1102 : Tree 2205 125 := (.branch 2 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 5 (.branch 12 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 1897))) (.bad 115)) (.branch 0 1 (.branch 1 6 (.branch 12 1 .skip (.bad 115)) (.bad 1834)) (.bad 1896))) (.bad 520)) (.bad 519)) (.bad 521)) (.bad 1839))
theorem node1102_ok : node1102.valid bad endpoint (put (put (put lower 2 1) 10 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6)=true := by decide +kernel

def node1082 : Tree 2205 125 := .branch 3 3 node1083 node1102
theorem node1082_ok : node1082.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1083_ok,node1102_ok⟩

def node1103 : Tree 2205 125 := (.branch 2 8 (.branch 1 5 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 2 (.branch 12 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 1898))) (.bad 115)) (.branch 0 1 (.branch 1 3 (.branch 12 1 .skip (.bad 115)) (.bad 1833)) (.bad 1899))) (.bad 1846)) (.bad 1845)) (.bad 1844)) (.bad 1842)) (.bad 1833)) (.bad 26))
theorem node1103_ok : node1103.valid bad endpoint (put (put (put lower 2 1) 10 1) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0)=true := by decide +kernel

def node1081 : Tree 2205 125 := .branch 2 7 node1082 node1103
theorem node1081_ok : node1081.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1082_ok,node1103_ok⟩

def node1104 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 1838)) (.branch 1 6 .skip (.bad 1900)))) (.bad 115)) (.bad 247)) (.bad 245)) (.bad 241)) (.bad 302)) (.bad 1841))
theorem node1104_ok : node1104.valid bad endpoint (put (put (put lower 2 1) 10 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1)=true := by decide +kernel

def node1080 : Tree 2205 125 := .branch 7 1 node1081 node1104
theorem node1080_ok : node1080.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1081_ok,node1104_ok⟩

def node1105 : Tree 2205 125 := (.bad 89)
theorem node1105_ok : node1105.valid bad endpoint (put (put (put lower 2 1) 10 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1)=true := by decide +kernel

def node1079 : Tree 2205 125 := .branch 6 2 node1080 node1105
theorem node1079_ok : node1079.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1080_ok,node1105_ok⟩

def node1106 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 1836)) (.branch 0 3 (.branch 1 6 .skip (.bad 1902)) (.bad 1901)))) (.bad 115)) (.bad 241)) (.bad 240)) (.bad 243)) (.bad 59)) (.bad 313)) (.bad 1840))
theorem node1106_ok : node1106.valid bad endpoint (put (put (put lower 2 1) 10 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0)=true := by decide +kernel

def node1078 : Tree 2205 125 := .branch 4 2 node1079 node1106
theorem node1078_ok : node1078.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1079_ok,node1106_ok⟩

def node1107 : Tree 2205 125 := (.bad 114)
theorem node1107_ok : node1107.valid bad endpoint (put (put (put lower 2 1) 10 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0)=true := by decide +kernel

def node1077 : Tree 2205 125 := .branch 11 1 node1078 node1107
theorem node1077_ok : node1077.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1078_ok,node1107_ok⟩

def node1108 : Tree 2205 125 := (.bad 109)
theorem node1108_ok : node1108.valid bad endpoint (put (put (put lower 2 1) 10 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0)=true := by decide +kernel

def node1076 : Tree 2205 125 := .branch 9 1 node1077 node1108
theorem node1076_ok : node1076.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1077_ok,node1108_ok⟩

def node1109 : Tree 2205 125 := (.bad 635)
theorem node1109_ok : node1109.valid bad endpoint (put (put (put lower 2 1) 10 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1)=true := by decide +kernel

def node1075 : Tree 2205 125 := .branch 8 1 node1076 node1109
theorem node1075_ok : node1075.valid bad endpoint (put (put lower 2 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node1076_ok,node1109_ok⟩

def node383 : Tree 2205 125 := .branch 10 1 node384 node1075
theorem node383_ok : node383.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node384_ok,node1075_ok⟩

def node1132 : Tree 2205 125 := (.branch 1 1 .skip (.branch 1 9 (.branch 2 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 2 .skip (.branch 1 5 .skip (.branch 1 7 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 3 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 3 1 .skip (.bad 1927)))) (.branch 3 1 .skip (.branch 0 4 (.branch 1 6 .skip (.bad 1929)) (.bad 1928)))))) (.branch 2 3 (.branch 3 1 (.branch 0 5 .skip .skip) (.branch 1 8 (.branch 0 3 .skip (.bad 1930)) (.branch 0 1 .skip (.bad 1931)))) (.branch 0 5 (.branch 3 1 (.branch 1 8 (.branch 0 4 .skip (.bad 1932)) (.branch 0 2 .skip (.bad 1933))) (.bad 1929)) .skip)))))) (.branch 0 3 (.branch 3 1 (.branch 2 3 .skip (.bad 1926)) (.branch 0 2 (.branch 2 2 .skip (.bad 1934)) (.bad 1935))) .skip)))
theorem node1132_ok : node1132.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 4 0) 5 2) 6 0)=true := by decide +kernel

def node1133 : Tree 2205 125 := (.branch 1 1 .skip (.branch 3 1 (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 3 .skip (.bad 1940)))) (.branch 1 7 (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1943))) (.branch 0 3 (.branch 0 2 (.branch 2 3 .skip (.bad 1936)) (.bad 1942)) (.bad 1942))) (.branch 0 1 (.branch 1 9 (.branch 2 2 .skip (.bad 1937)) (.bad 188)) (.bad 1941)))) (.branch 1 9 (.branch 1 8 (.branch 2 2 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1939)) (.bad 1944))) (.bad 1938)) (.bad 1939)) (.bad 1939))))
theorem node1133_ok : node1133.valid bad endpoint (put (put (put lower 2 1) 5 2) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 4 0) 5 2)=true := by decide +kernel

def node1131 : Tree 2205 125 := .branch 6 1 node1132 node1133
theorem node1131_ok : node1131.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 4 0) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node1132_ok,node1133_ok⟩

def node1134 : Tree 2205 125 := (.branch 1 9 (.branch 1 8 (.branch 6 1 (.branch 1 1 .skip (.branch 3 1 (.branch 2 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 1948)))) (.branch 1 7 (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 1950))) (.branch 1 4 .skip (.bad 1951))))) (.branch 0 1 (.branch 2 3 .skip (.bad 1945)) (.bad 1949)))) (.branch 0 1 (.branch 2 3 .skip (.bad 1945)) (.bad 1949)))) (.branch 1 2 .skip (.branch 1 7 (.branch 1 6 (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 1953))) (.branch 1 4 .skip (.bad 1954)))) (.branch 1 3 .skip (.branch 1 4 (.branch 2 2 .skip (.bad 1955)) (.bad 1952)))) (.bad 1946)) (.bad 1947)) (.bad 1947))))) (.bad 78)) (.bad 636)) (.bad 636))
theorem node1134_ok : node1134.valid bad endpoint (put (put (put lower 2 1) 5 2) 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 4 0)=true := by decide +kernel

def node1130 : Tree 2205 125 := .branch 5 3 node1131 node1134
theorem node1130_ok : node1130.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1131_ok,node1134_ok⟩

def node1136 : Tree 2205 125 := (.branch 5 3 (.branch 6 1 (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 2 3 (.branch 3 1 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.bad 1961))))) (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 1964))) (.branch 1 4 .skip (.bad 1965))))) (.branch 0 1 (.branch 2 2 .skip (.bad 1963)) (.bad 1962))))) (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 3 1 .skip (.bad 1969)))) (.branch 0 1 (.branch 3 1 .skip (.bad 1968)) (.branch 1 5 (.branch 0 5 (.branch 3 1 .skip (.bad 1968)) (.bad 1967)) (.bad 1966))))) (.branch 0 5 (.branch 2 2 (.branch 0 1 .skip (.branch 3 1 .skip (.bad 1962))) (.bad 1957)) .skip)) (.branch 0 3 (.branch 2 2 (.branch 3 1 .skip (.bad 480)) (.bad 1957)) (.bad 1960)))) (.bad 1921)) (.branch 2 2 (.branch 3 1 (.branch 1 4 (.branch 6 1 .skip (.bad 78)) (.branch 0 3 (.branch 1 6 (.branch 6 1 .skip (.bad 78)) (.bad 1958)) (.bad 1970))) (.bad 308)) (.bad 1959)))
theorem node1136_ok : node1136.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1) 1 8)=true := by decide +kernel

def node1137 : Tree 2205 125 := (.branch 0 1 (.branch 2 2 (.branch 3 1 (.branch 5 3 (.branch 6 1 .skip (.bad 1921)) (.bad 1958)) (.bad 480)) (.bad 1957)) (.bad 1956))
theorem node1137_ok : node1137.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 4 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1)=true := by decide +kernel

def node1135 : Tree 2205 125 := .branch 1 9 node1136 node1137
theorem node1135_ok : node1135.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1136_ok,node1137_ok⟩

def node1129 : Tree 2205 125 := .branch 4 1 node1130 node1135
theorem node1129_ok : node1129.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1130_ok,node1135_ok⟩

def node1138 : Tree 2205 125 := (.branch 5 3 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 4 1 (.branch 6 1 (.branch 3 3 (.branch 2 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 6 .skip (.bad 1974)))) (.branch 1 6 (.branch 1 1 .skip (.branch 1 5 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 1 4 .skip (.bad 1976))) (.branch 1 3 .skip (.bad 1977))))) (.branch 0 1 (.branch 2 3 .skip (.bad 1971)) (.bad 1975)))) (.branch 0 1 (.branch 2 3 .skip (.bad 1971)) (.bad 1975)))) (.branch 1 1 .skip (.branch 1 6 (.branch 1 5 (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 4 .skip (.bad 1979))) (.branch 1 3 .skip (.bad 1980)))) (.branch 1 2 .skip (.branch 1 3 (.branch 2 2 .skip (.bad 1981)) (.bad 1978)))) (.bad 1914)) (.bad 1906)) (.bad 1906)))) (.bad 485)) (.branch 2 2 (.branch 3 3 (.branch 6 1 (.branch 1 3 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 1972)) (.bad 1982))) (.bad 488)) (.bad 487)) (.bad 1973))) (.bad 1905)) (.bad 1905)) (.bad 1905)) (.bad 649))
theorem node1138_ok : node1138.valid bad endpoint (put (put (put lower 2 1) 5 2) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3)=true := by decide +kernel

def node1128 : Tree 2205 125 := .branch 3 2 node1129 node1138
theorem node1128_ok : node1128.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1129_ok,node1138_ok⟩

def node1145 : Tree 2205 125 := (.branch 1 6 (.branch 1 5 (.branch 3 2 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 2 6 .skip (.branch 3 1 .skip (.bad 1990)))) (.branch 3 1 (.branch 0 1 .skip (.branch 2 6 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 5 .skip (.branch 0 5 (.row 111) (.bad 1994)))))) (.branch 0 5 (.branch 1 3 .skip (.bad 1993)) (.bad 1991)))) (.branch 2 5 (.branch 1 4 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 1997))) (.branch 0 1 .skip (.bad 1995))) (.branch 0 3 (.branch 1 3 (.branch 2 6 .skip (.bad 1992)) (.bad 1998)) (.bad 1996))))) (.bad 1917)) (.branch 2 5 (.branch 1 2 (.branch 6 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2000))) (.bad 485)) (.branch 0 1 (.branch 1 3 (.branch 6 1 .skip (.bad 485)) (.bad 1984)) (.bad 1999))) (.bad 1913))) (.branch 2 5 (.branch 3 2 (.branch 0 5 (.branch 3 1 (.branch 6 1 .skip (.bad 1917)) (.branch 0 1 (.branch 6 1 .skip (.bad 1938)) (.bad 1995))) (.bad 1983)) (.bad 1984)) (.bad 1922))) (.branch 2 5 (.branch 0 3 (.branch 3 1 (.branch 6 1 .skip (.bad 1917)) (.bad 1929)) (.bad 1989)) (.bad 1922)))
theorem node1145_ok : node1145.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7) 1 6) 4 0) 5 2)=true := by decide +kernel

def node1146 : Tree 2205 125 := (.branch 2 5 (.branch 3 1 (.branch 1 3 (.branch 6 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 2002))) (.bad 78)) (.branch 0 1 (.branch 1 4 (.branch 6 1 .skip (.bad 78)) (.bad 1986)) (.bad 2001))) (.bad 1946)) (.bad 637))
theorem node1146_ok : node1146.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7) 1 6) 4 0)=true := by decide +kernel

def node1144 : Tree 2205 125 := .branch 5 3 node1145 node1146
theorem node1144_ok : node1144.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7) 1 6) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1145_ok,node1146_ok⟩

def node1147 : Tree 2205 125 := (.branch 3 1 (.branch 5 3 (.branch 2 6 (.branch 1 6 (.branch 1 5 (.branch 1 4 (.branch 6 1 (.branch 0 5 (.branch 0 1 .skip (.branch 2 5 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2003))) (.branch 1 2 .skip (.bad 2005)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 5 .skip (.bad 2006)) (.bad 2004)))) (.bad 1921)) (.bad 1985)) (.bad 1985)) (.bad 1985)) (.bad 1915)) (.bad 1959)) (.bad 1987))
theorem node1147_ok : node1147.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7) 1 6)=true := by decide +kernel

def node1143 : Tree 2205 125 := .branch 4 1 node1144 node1147
theorem node1143_ok : node1143.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node1144_ok,node1147_ok⟩

def node1148 : Tree 2205 125 := (.branch 0 1 (.branch 2 5 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 .skip (.bad 1917)) (.bad 1986)) (.bad 1985)) (.bad 1929)) (.bad 1922)) (.bad 1988))
theorem node1148_ok : node1148.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7)=true := by decide +kernel

def node1142 : Tree 2205 125 := .branch 1 7 node1143 node1148
theorem node1142_ok : node1142.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1143_ok,node1148_ok⟩

def node1149 : Tree 2205 125 := (.bad 1925)
theorem node1149_ok : node1149.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8)=true := by decide +kernel

def node1141 : Tree 2205 125 := .branch 1 8 node1142 node1149
theorem node1141_ok : node1141.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1142_ok,node1149_ok⟩

def node1150 : Tree 2205 125 := (.bad 1925)
theorem node1150_ok : node1150.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2)=true := by decide +kernel

def node1140 : Tree 2205 125 := .branch 1 9 node1141 node1150
theorem node1140_ok : node1140.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1141_ok,node1150_ok⟩
end Exhaustive50

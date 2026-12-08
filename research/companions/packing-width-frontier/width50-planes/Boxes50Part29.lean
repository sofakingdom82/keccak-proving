import Bounds50
import Boxes50Part28
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1191 : Tree 2205 125 := .branch 2 3 node1192 node1193
theorem node1191_ok : node1191.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5) 2 4) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1192_ok,node1193_ok⟩

def node1194 : Tree 2205 125 := (.branch 1 4 (.branch 2 2 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 3 5 .skip (.bad 2063)))) (.branch 2 4 (.branch 3 5 (.branch 0 5 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2064))) (.branch 1 2 .skip (.bad 2066)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 3 .skip (.bad 2067)) (.bad 2065)))) (.bad 2062)) (.bad 2035))) (.branch 2 2 (.branch 1 5 (.branch 0 5 (.branch 3 5 .skip (.bad 2061)) (.bad 2059)) (.branch 0 1 (.branch 1 7 (.branch 3 5 .skip (.bad 2061)) (.bad 390)) (.bad 2068))) (.bad 2060)))
theorem node1194_ok : node1194.valid bad endpoint (put (put (put lower 2 1) 3 4) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5) 2 4)=true := by decide +kernel

def node1190 : Tree 2205 125 := .branch 6 1 node1191 node1194
theorem node1190_ok : node1190.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1191_ok,node1194_ok⟩

def node1195 : Tree 2205 125 := (.branch 1 4 (.branch 1 3 (.branch 3 5 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 2 .skip (.branch 0 5 (.row 116) (.bad 2070))))) (.bad 2035)) (.branch 0 3 (.branch 1 1 (.branch 6 1 .skip (.bad 2062)) (.bad 2071)) (.bad 2069))) (.bad 2038)) (.bad 2038))
theorem node1195_ok : node1195.valid bad endpoint (put (put (put lower 2 1) 3 4) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5)=true := by decide +kernel

def node1189 : Tree 2205 125 := .branch 2 5 node1190 node1195
theorem node1189_ok : node1189.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5)=true := Bool.and_eq_true_iff.mpr ⟨node1190_ok,node1195_ok⟩

def node1196 : Tree 2205 125 := (.branch 1 7 (.branch 1 6 (.branch 1 5 (.branch 2 5 (.branch 2 4 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 2 3 .skip (.bad 2076)))) (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 4 .skip (.row 117))) (.branch 1 3 .skip (.bad 2078)))) (.branch 1 3 (.branch 2 2 .skip (.bad 2077)) (.bad 2073))) (.bad 2075))) (.bad 37)) (.branch 0 1 (.branch 1 1 (.branch 6 1 .skip (.bad 37)) (.bad 2074)) (.bad 2072))) (.branch 0 1 (.branch 1 1 (.branch 6 1 (.row 118) (.bad 37)) (.bad 2074)) (.bad 2072))) (.bad 2019)) (.bad 2019)) (.bad 2019))
theorem node1196_ok : node1196.valid bad endpoint (put (put (put lower 2 1) 3 4) 3 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0)=true := by decide +kernel

def node1188 : Tree 2205 125 := .branch 3 6 node1189 node1196
theorem node1188_ok : node1188.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1189_ok,node1196_ok⟩

def node1197 : Tree 2205 125 := (.branch 3 6 (.branch 2 5 (.branch 1 7 (.branch 1 6 (.branch 6 1 (.branch 1 3 (.branch 2 3 (.branch 0 3 .skip (.branch 2 2 .skip (.branch 1 1 .skip (.branch 3 5 .skip (.bad 2086))))) (.branch 3 5 (.branch 0 3 (.branch 1 2 .skip (.branch 2 4 .skip (.bad 2084))) (.branch 1 2 (.branch 2 4 .skip (.bad 2083)) (.bad 2087))) (.bad 2082))) (.branch 3 5 (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 2085))) (.branch 1 4 .skip (.bad 2091)))) (.branch 1 4 (.branch 2 2 .skip (.bad 2089)) (.bad 2079))) (.bad 2080)) (.branch 1 4 (.branch 0 3 (.branch 2 2 .skip (.bad 2090)) (.bad 2088)) (.bad 2081)))) (.bad 320)) (.bad 2033)) (.bad 2033)) (.bad 2034)) (.bad 2029))
theorem node1197_ok : node1197.valid bad endpoint (put (put (put lower 2 1) 3 4) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0)=true := by decide +kernel

def node1187 : Tree 2205 125 := .branch 5 1 node1188 node1197
theorem node1187_ok : node1187.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1188_ok,node1197_ok⟩

def node1201 : Tree 2205 125 := (.branch 3 6 (.branch 1 6 (.branch 1 5 (.branch 2 4 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 2 3 .skip (.branch 3 5 .skip (.bad 2104)))) (.branch 3 5 (.branch 0 1 .skip (.branch 2 3 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.branch 0 5 (.row 119) (.bad 2108)))))) (.branch 0 5 (.branch 1 3 .skip (.bad 2107)) (.bad 2105)))) (.branch 2 2 (.branch 1 4 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 2111))) (.branch 0 1 .skip (.bad 2109))) (.branch 0 3 (.branch 1 3 (.branch 2 3 .skip (.bad 2106)) (.bad 2112)) (.bad 2110))))) (.bad 2031)) (.branch 1 2 (.branch 3 5 (.branch 6 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2113))) (.bad 2031)) (.bad 2100)) (.bad 2101))) (.branch 2 2 (.branch 0 5 (.branch 3 5 (.branch 6 1 .skip (.bad 2031)) (.branch 0 1 (.branch 6 1 .skip (.bad 571)) (.bad 2109))) (.bad 2103)) (.bad 2097))) (.branch 0 3 (.branch 2 2 (.branch 3 5 (.branch 6 1 .skip (.bad 2031)) (.bad 569)) (.bad 2097)) (.bad 2102))) (.branch 1 3 (.branch 2 2 (.branch 0 3 (.branch 6 1 .skip (.bad 571)) (.branch 1 1 (.branch 6 1 .skip (.bad 571)) (.bad 2114))) (.bad 2098)) (.bad 2095)))
theorem node1201_ok : node1201.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 5 0) 2 4) 1 6)=true := by decide +kernel

def node1202 : Tree 2205 125 := (.branch 0 1 (.branch 2 2 (.branch 3 5 (.branch 6 1 .skip (.bad 2031)) (.bad 569)) (.bad 2097)) (.bad 2092))
theorem node1202_ok : node1202.valid bad endpoint (put (put (put (put lower 2 1) 3 4) 4 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 5 0) 2 4)=true := by decide +kernel

def node1200 : Tree 2205 125 := .branch 1 7 node1201 node1202
theorem node1200_ok : node1200.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 5 0) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1201_ok,node1202_ok⟩

def node1203 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 5 (.branch 6 1 .skip (.bad 2031)) (.bad 2100)) (.bad 2094)) (.bad 2093))
theorem node1203_ok : node1203.valid bad endpoint (put (put (put (put lower 2 1) 3 4) 4 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 5 0)=true := by decide +kernel

def node1199 : Tree 2205 125 := .branch 2 5 node1200 node1203
theorem node1199_ok : node1199.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1200_ok,node1203_ok⟩

def node1204 : Tree 2205 125 := (.branch 2 2 (.branch 1 4 (.branch 3 5 (.branch 6 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 2115))) (.bad 332)) (.bad 570)) (.bad 2096)) (.bad 2099))
theorem node1204_ok : node1204.valid bad endpoint (put (put (put (put lower 2 1) 3 4) 4 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0)=true := by decide +kernel

def node1198 : Tree 2205 125 := .branch 5 1 node1199 node1204
theorem node1198_ok : node1198.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1199_ok,node1204_ok⟩

def node1186 : Tree 2205 125 := .branch 4 1 node1187 node1198
theorem node1186_ok : node1186.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1187_ok,node1198_ok⟩

def node1205 : Tree 2205 125 := (.bad 48)
theorem node1205_ok : node1205.valid bad endpoint (put (put (put lower 2 1) 3 4) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6)=true := by decide +kernel

def node1185 : Tree 2205 125 := .branch 12 1 node1186 node1205
theorem node1185_ok : node1185.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6)=true := Bool.and_eq_true_iff.mpr ⟨node1186_ok,node1205_ok⟩

def node1206 : Tree 2205 125 := (.branch 1 4 (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 3 (.branch 12 1 (.branch 0 3 (.branch 1 2 .skip (.branch 2 2 .skip (.bad 2117))) (.branch 1 2 (.branch 2 2 .skip (.bad 2116)) (.bad 2118))) (.bad 48)) (.bad 638)) (.bad 37)) (.bad 34)) (.bad 31)) (.bad 639)) (.bad 638))
theorem node1206_ok : node1206.valid bad endpoint (put (put (put lower 2 1) 3 4) 3 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5)=true := by decide +kernel

def node1184 : Tree 2205 125 := .branch 3 7 node1185 node1206
theorem node1184_ok : node1184.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1185_ok,node1206_ok⟩

def node1207 : Tree 2205 125 := (.branch 1 4 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 1 1 (.branch 0 5 (.branch 4 1 (.branch 12 1 .skip (.bad 48)) (.branch 0 1 (.branch 12 1 (.row 120) (.bad 602)) (.bad 2093))) (.bad 2037)) (.branch 0 1 (.branch 4 1 (.branch 1 3 (.branch 12 1 .skip (.bad 48)) (.bad 2038)) (.bad 2094)) (.bad 2119))) (.bad 2035)) (.bad 2034)) (.bad 2026)) (.bad 2038))
theorem node1207_ok : node1207.valid bad endpoint (put (put (put lower 2 1) 3 4) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7)=true := by decide +kernel

def node1183 : Tree 2205 125 := .branch 2 6 node1184 node1207
theorem node1183_ok : node1183.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1184_ok,node1207_ok⟩

def node1208 : Tree 2205 125 := (.branch 2 4 (.branch 3 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 2 (.branch 12 1 (.branch 0 3 .skip (.branch 0 4 .skip .skip)) (.bad 48)) (.branch 0 1 (.branch 12 1 (.branch 2 3 .skip (.row 121)) (.bad 48)) (.bad 2120))) (.bad 390)) (.bad 2033)) (.bad 2030)) (.bad 2025)) (.bad 2039))
theorem node1208_ok : node1208.valid bad endpoint (put (put (put lower 2 1) 3 4) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1)=true := by decide +kernel

def node1182 : Tree 2205 125 := .branch 1 8 node1183 node1208
theorem node1182_ok : node1182.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1183_ok,node1208_ok⟩

def node1209 : Tree 2205 125 := (.branch 1 4 (.branch 2 4 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 2 3 (.branch 12 1 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2121))) (.branch 1 2 .skip (.bad 2123)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 2 .skip (.bad 2124)) (.bad 2122)))) (.bad 61)) (.bad 2032)) (.bad 331)) (.bad 334)) (.bad 2027)) (.bad 2032)) (.bad 2020))
theorem node1209_ok : node1209.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8)=true := by decide +kernel

def node1181 : Tree 2205 125 := .branch 4 2 node1182 node1209
theorem node1181_ok : node1181.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1182_ok,node1209_ok⟩

def node1210 : Tree 2205 125 := (.branch 2 2 (.branch 3 5 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 2 (.branch 12 1 .skip (.bad 48)) (.bad 2125)) (.bad 390)) (.bad 2033)) (.bad 2030)) .skip) (.bad 2025)) (.bad 2023))
theorem node1210_ok : node1210.valid bad endpoint (put (put (put lower 2 1) 3 4) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0)=true := by decide +kernel

def node1180 : Tree 2205 125 := .branch 1 9 node1181 node1210
theorem node1180_ok : node1180.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1181_ok,node1210_ok⟩

def node1211 : Tree 2205 125 := (.branch 3 5 (.branch 1 5 (.branch 2 4 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 3 (.branch 12 1 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 4 .skip (.bad 2127))) (.branch 0 3 (.branch 1 4 .skip (.bad 2126)) (.branch 1 2 .skip (.bad 2128))))) (.bad 95)) (.bad 2036)) (.bad 319)) (.bad 318)) (.bad 323)) (.bad 2036)) (.bad 2021)) (.bad 2028))
theorem node1211_ok : node1211.valid bad endpoint (put (put (put lower 2 1) 3 4) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9)=true := by decide +kernel

def node1179 : Tree 2205 125 := .branch 7 1 node1180 node1211
theorem node1179_ok : node1179.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1180_ok,node1211_ok⟩

def node1212 : Tree 2205 125 := (.bad 619)
theorem node1212_ok : node1212.valid bad endpoint (put (put (put lower 2 1) 3 4) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0)=true := by decide +kernel

def node1178 : Tree 2205 125 := .branch 1 10 node1179 node1212
theorem node1178_ok : node1178.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1179_ok,node1212_ok⟩

def node1213 : Tree 2205 125 := (.branch 2 2 (.branch 3 5 (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2130))) (.branch 0 1 .skip (.bad 2129))) (.bad 104)) (.bad 538)) (.bad 540)) (.bad 539)) (.bad 541)) (.bad 2022)) (.bad 42)) (.bad 2024))
theorem node1213_ok : node1213.valid bad endpoint (put (put (put lower 2 1) 3 4) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := by decide +kernel

def node1177 : Tree 2205 125 := .branch 8 1 node1178 node1213
theorem node1177_ok : node1177.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1178_ok,node1213_ok⟩

def node1214 : Tree 2205 125 := (.bad 32)
theorem node1214_ok : node1214.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3)=true := by decide +kernel

def node1176 : Tree 2205 125 := .branch 4 3 node1177 node1214
theorem node1176_ok : node1176.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node1177_ok,node1214_ok⟩

def node1215 : Tree 2205 125 := (.bad 311)
theorem node1215_ok : node1215.valid bad endpoint (put (put (put lower 2 1) 3 4) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1)=true := by decide +kernel

def node1175 : Tree 2205 125 := .branch 4 4 node1176 node1215
theorem node1175_ok : node1175.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1176_ok,node1215_ok⟩

def node1216 : Tree 2205 125 := (.bad 38)
theorem node1216_ok : node1216.valid bad endpoint (put (put (put lower 2 1) 3 4) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0)=true := by decide +kernel
end Exhaustive50

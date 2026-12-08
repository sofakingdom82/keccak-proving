import Bounds50
import Boxes50Part27
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1151 : Tree 2205 125 := (.bad 1914)
theorem node1151_ok : node1151.valid bad endpoint (put (put (put (put lower 2 1) 5 2) 2 4) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0)=true := by decide +kernel

def node1139 : Tree 2205 125 := .branch 3 3 node1140 node1151
theorem node1139_ok : node1139.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1140_ok,node1151_ok⟩

def node1127 : Tree 2205 125 := .branch 2 4 node1128 node1139
theorem node1127_ok : node1127.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1128_ok,node1139_ok⟩

def node1152 : Tree 2205 125 := (.bad 76)
theorem node1152_ok : node1152.valid bad endpoint (put (put (put lower 2 1) 5 2) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6)=true := by decide +kernel

def node1126 : Tree 2205 125 := .branch 12 1 node1127 node1152
theorem node1126_ok : node1126.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1127_ok,node1152_ok⟩

def node1153 : Tree 2205 125 := (.branch 1 5 (.branch 1 2 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 12 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2007))) (.bad 76)) (.bad 1917)) (.bad 637)) (.bad 1915)) (.bad 1912)) (.bad 1903)) (.bad 1903))
theorem node1153_ok : node1153.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9)=true := by decide +kernel

def node1125 : Tree 2205 125 := .branch 2 7 node1126 node1153
theorem node1125_ok : node1125.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1126_ok,node1153_ok⟩

def node1154 : Tree 2205 125 := (.branch 2 4 (.branch 0 3 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 0 2 (.branch 2 3 (.branch 12 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 2008))) (.bad 76)) (.bad 1926)) .skip) (.bad 188)) (.bad 636)) (.bad 1907)) (.bad 1904)) .skip) (.bad 1925))
theorem node1154_ok : node1154.valid bad endpoint (put (put (put lower 2 1) 5 2) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1)=true := by decide +kernel

def node1124 : Tree 2205 125 := .branch 1 10 node1125 node1154
theorem node1124_ok : node1124.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1125_ok,node1154_ok⟩

def node1155 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 5 3 (.branch 6 1 (.branch 2 3 (.branch 1 5 (.branch 12 1 (.branch 0 3 .skip (.branch 1 4 (.branch 1 3 .skip (.branch 2 2 .skip (.bad 2012))) (.branch 2 2 .skip (.bad 2011)))) (.bad 76)) (.branch 0 3 (.branch 1 6 (.branch 2 2 (.branch 12 1 .skip (.bad 76)) (.bad 2010)) (.bad 1908)) (.bad 2009))) (.bad 1916)) (.bad 128)) (.bad 124)) (.bad 1919)) (.bad 1916))
theorem node1155_ok : node1155.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0)=true := by decide +kernel

def node1123 : Tree 2205 125 := .branch 4 2 node1124 node1155
theorem node1123_ok : node1123.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1124_ok,node1155_ok⟩

def node1156 : Tree 2205 125 := (.branch 3 1 (.branch 2 4 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 2 3 (.branch 1 10 (.branch 1 9 (.branch 12 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 2015))) (.branch 0 5 (.branch 1 7 (.branch 2 2 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 2014))) (.branch 0 1 .skip (.bad 2016))) (.bad 1909)) (.bad 2013)))) (.bad 95)) (.bad 1909)) (.bad 1909)) (.bad 1918)) (.bad 142)) (.bad 79)) (.bad 136)) (.bad 1918)) (.bad 1920))
theorem node1156_ok : node1156.valid bad endpoint (put (put (put lower 2 1) 5 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7)=true := by decide +kernel

def node1122 : Tree 2205 125 := .branch 7 1 node1123 node1156
theorem node1122_ok : node1122.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node1123_ok,node1156_ok⟩

def node1157 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 .skip (.bad 76)) (.bad 1918)) (.bad 1917)) (.bad 637)) (.bad 1915)) (.bad 1912)) (.bad 1924)) (.bad 1923))
theorem node1157_ok : node1157.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8)=true := by decide +kernel

def node1121 : Tree 2205 125 := .branch 2 8 node1122 node1157
theorem node1121_ok : node1121.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node1122_ok,node1157_ok⟩

def node1158 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.row 112) (.bad 76)) (.bad 1918)) (.bad 1917)) (.bad 637)) (.bad 1915)) (.bad 1912)) (.bad 1924)) (.bad 1923))
theorem node1158_ok : node1158.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9)=true := by decide +kernel

def node1120 : Tree 2205 125 := .branch 2 9 node1121 node1158
theorem node1120_ok : node1120.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node1121_ok,node1158_ok⟩

def node1159 : Tree 2205 125 := (.bad 17)
theorem node1159_ok : node1159.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10)=true := by decide +kernel

def node1119 : Tree 2205 125 := .branch 2 10 node1120 node1159
theorem node1119_ok : node1119.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node1120_ok,node1159_ok⟩

def node1160 : Tree 2205 125 := (.bad 17)
theorem node1160_ok : node1160.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 11) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11)=true := by decide +kernel

def node1118 : Tree 2205 125 := .branch 2 11 node1119 node1160
theorem node1118_ok : node1118.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 11)=true := Bool.and_eq_true_iff.mpr ⟨node1119_ok,node1160_ok⟩

def node1161 : Tree 2205 125 := (.bad 17)
theorem node1161_ok : node1161.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 12) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2)=true := by decide +kernel

def node1117 : Tree 2205 125 := .branch 2 12 node1118 node1161
theorem node1117_ok : node1117.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1118_ok,node1161_ok⟩

def node1162 : Tree 2205 125 := (.bad 55)
theorem node1162_ok : node1162.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3)=true := by decide +kernel

def node1116 : Tree 2205 125 := .branch 4 3 node1117 node1162
theorem node1116_ok : node1116.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node1117_ok,node1162_ok⟩

def node1163 : Tree 2205 125 := (.bad 55)
theorem node1163_ok : node1163.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0)=true := by decide +kernel

def node1115 : Tree 2205 125 := .branch 4 4 node1116 node1163
theorem node1115_ok : node1115.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1116_ok,node1163_ok⟩

def node1164 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 1910)) (.branch 0 3 (.branch 1 6 .skip (.bad 2018)) (.bad 2017)))) (.bad 104)) (.bad 140)) (.bad 134)) (.bad 80)) (.bad 125)) (.bad 297)) (.bad 1911))
theorem node1164_ok : node1164.valid bad endpoint (put (put (put lower 2 1) 5 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1)=true := by decide +kernel

def node1114 : Tree 2205 125 := .branch 8 1 node1115 node1164
theorem node1114_ok : node1114.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1115_ok,node1164_ok⟩

def node1165 : Tree 2205 125 := (.bad 72)
theorem node1165_ok : node1165.valid bad endpoint (put (put (put lower 2 1) 5 2) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1113 : Tree 2205 125 := .branch 6 2 node1114 node1165
theorem node1113_ok : node1113.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1114_ok,node1165_ok⟩

def node1166 : Tree 2205 125 := (.bad 75)
theorem node1166_ok : node1166.valid bad endpoint (put (put (put lower 2 1) 5 2) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0)=true := by decide +kernel

def node1112 : Tree 2205 125 := .branch 11 1 node1113 node1166
theorem node1112_ok : node1112.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1113_ok,node1166_ok⟩

def node1167 : Tree 2205 125 := (.bad 74)
theorem node1167_ok : node1167.valid bad endpoint (put (put (put lower 2 1) 5 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0)=true := by decide +kernel

def node1111 : Tree 2205 125 := .branch 10 1 node1112 node1167
theorem node1111_ok : node1111.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1112_ok,node1167_ok⟩

def node1168 : Tree 2205 125 := (.bad 631)
theorem node1168_ok : node1168.valid bad endpoint (put (put (put lower 2 1) 5 2) 9 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3)=true := by decide +kernel

def node1110 : Tree 2205 125 := .branch 9 1 node1111 node1168
theorem node1110_ok : node1110.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1111_ok,node1168_ok⟩

def node382 : Tree 2205 125 := .branch 5 2 node383 node1110
theorem node382_ok : node382.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node383_ok,node1110_ok⟩

def node1192 : Tree 2205 125 := (.branch 0 1 (.branch 1 7 .skip (.branch 2 2 .skip (.branch 3 5 .skip (.bad 2040)))) (.branch 1 1 .skip (.branch 1 4 .skip (.branch 0 5 (.branch 3 5 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 2 2 .skip (.bad 2041)))) (.branch 1 6 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 2 .skip (.bad 2046)))) (.branch 0 4 (.branch 2 2 (.branch 0 2 .skip (.branch 1 7 .skip (.bad 2042))) (.bad 2045)) (.bad 2043)))) (.branch 3 5 (.branch 1 6 .skip (.branch 2 2 .skip (.bad 2048))) (.branch 1 5 (.branch 2 2 .skip (.bad 2044)) (.bad 2047)))))))
theorem node1192_ok : node1192.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5) 2 4) 6 0) 2 2)=true := by decide +kernel

def node1193 : Tree 2205 125 := (.branch 1 4 (.branch 3 5 (.branch 0 5 .skip (.branch 1 3 .skip (.branch 2 4 .skip (.bad 2052)))) (.branch 0 5 (.branch 0 1 .skip (.branch 2 4 (.branch 0 4 .skip (.branch 1 3 .skip (.row 113))) (.branch 1 2 .skip (.bad 2054)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 4 .skip (.bad 2055)) (.bad 2053))))) (.branch 0 5 (.branch 1 7 (.branch 3 5 (.branch 0 2 (.branch 1 5 .skip (.branch 2 4 .skip (.branch 0 1 (.branch 1 6 .skip (.bad 2039)) (.bad 2058)))) (.branch 1 5 (.branch 0 3 .skip (.branch 2 4 .skip (.branch 0 4 (.row 114) (.bad 2052)))) (.branch 1 6 (.branch 0 4 (.branch 2 4 .skip (.bad 2058)) (.bad 2057)) (.bad 2056)))) (.bad 2051)) (.branch 0 1 (.branch 2 4 (.branch 3 5 (.row 115) (.bad 2051)) (.bad 2039)) (.bad 2049))) (.bad 2050)))
theorem node1193_ok : node1193.valid bad endpoint (put (put (put lower 2 1) 3 4) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 5) 3 6) 12 0) 4 0) 5 0) 3 5) 2 4) 6 0)=true := by decide +kernel
end Exhaustive50

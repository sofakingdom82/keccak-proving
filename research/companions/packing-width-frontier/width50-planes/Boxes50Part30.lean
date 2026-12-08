import Bounds50
import Boxes50Part28
import Boxes50Part29
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1174 : Tree 2205 125 := .branch 6 2 node1175 node1216
theorem node1174_ok : node1174.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1175_ok,node1216_ok⟩

def node1217 : Tree 2205 125 := (.bad 47)
theorem node1217_ok : node1217.valid bad endpoint (put (put (put lower 2 1) 3 4) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0)=true := by decide +kernel

def node1173 : Tree 2205 125 := .branch 11 1 node1174 node1217
theorem node1173_ok : node1173.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1174_ok,node1217_ok⟩

def node1218 : Tree 2205 125 := (.bad 46)
theorem node1218_ok : node1218.valid bad endpoint (put (put (put lower 2 1) 3 4) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0)=true := by decide +kernel

def node1172 : Tree 2205 125 := .branch 10 1 node1173 node1218
theorem node1172_ok : node1172.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1173_ok,node1218_ok⟩

def node1219 : Tree 2205 125 := (.bad 627)
theorem node1219_ok : node1219.valid bad endpoint (put (put (put lower 2 1) 3 4) 9 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1)=true := by decide +kernel

def node1171 : Tree 2205 125 := .branch 9 1 node1172 node1219
theorem node1171_ok : node1171.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node1172_ok,node1219_ok⟩

def node1220 : Tree 2205 125 := (.bad 626)
theorem node1220_ok : node1220.valid bad endpoint (put (put (put lower 2 1) 3 4) 5 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6)=true := by decide +kernel

def node1170 : Tree 2205 125 := .branch 5 2 node1171 node1220
theorem node1170_ok : node1170.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1171_ok,node1220_ok⟩

def node1221 : Tree 2205 125 := (.bad 12)
theorem node1221_ok : node1221.valid bad endpoint (put (put (put lower 2 1) 3 4) 2 7) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12)=true := by decide +kernel

def node1169 : Tree 2205 125 := .branch 2 7 node1170 node1221
theorem node1169_ok : node1169.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node1170_ok,node1221_ok⟩

def node381 : Tree 2205 125 := .branch 3 4 node382 node1169
theorem node381_ok : node381.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node382_ok,node1169_ok⟩

def node1222 : Tree 2205 125 := (.branch 1 1 (.branch 0 1 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.row 122) (.bad 28)) (.bad 27)) (.bad 26)) (.bad 25)) (.bad 23)) (.bad 21)) (.bad 18)) (.bad 16)) (.bad 13)) (.bad 11)) (.bad 0)) (.bad 1))
theorem node1222_ok : node1222.valid bad endpoint (put (put lower 2 1) 2 13) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1)=true := by decide +kernel

def node380 : Tree 2205 125 := .branch 2 13 node381 node1222
theorem node380_ok : node380.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node381_ok,node1222_ok⟩

def node1234 : Tree 2205 125 := (.branch 2 5 (.branch 1 10 (.branch 1 9 (.branch 4 1 (.branch 12 1 (.branch 2 3 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 1 .skip (.bad 2132))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 2 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 1 .skip (.bad 2140)))) (.branch 3 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2141))) (.branch 0 3 (.branch 1 6 .skip (.bad 2138)) (.branch 1 4 .skip (.bad 2142))))) (.branch 2 2 (.branch 3 1 .skip (.bad 2132)) (.bad 2139))))) (.branch 0 5 (.branch 0 4 (.branch 2 2 (.branch 3 1 .skip (.bad 2132)) (.branch 0 1 (.branch 3 1 .skip (.bad 2138)) (.bad 2139))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 1 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 2143))) (.branch 0 3 (.branch 1 5 .skip (.bad 2136)) (.branch 1 3 .skip (.bad 2144))))) (.bad 2133)) (.bad 2137)) (.bad 2137)) (.bad 2137)))) (.bad 95)) (.branch 2 2 (.branch 3 1 (.branch 12 1 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2135)) (.bad 2145)))) (.bad 95)) (.bad 292)) (.bad 2131))) (.bad 622)) (.bad 622)) (.bad 22))
theorem node1234_ok : node1234.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0) 10 0) 11 0) 2 5)=true := by decide +kernel

def node1235 : Tree 2205 125 := (.bad 22)
theorem node1235_ok : node1235.valid bad endpoint (put (put (put lower 2 1) 7 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1233 : Tree 2205 125 := .branch 2 6 node1234 node1235
theorem node1233_ok : node1233.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1234_ok,node1235_ok⟩

def node1236 : Tree 2205 125 := (.bad 101)
theorem node1236_ok : node1236.valid bad endpoint (put (put (put lower 2 1) 7 2) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0) 10 0)=true := by decide +kernel

def node1232 : Tree 2205 125 := .branch 11 1 node1233 node1236
theorem node1232_ok : node1232.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1233_ok,node1236_ok⟩

def node1237 : Tree 2205 125 := (.bad 100)
theorem node1237_ok : node1237.valid bad endpoint (put (put (put lower 2 1) 7 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0)=true := by decide +kernel

def node1231 : Tree 2205 125 := .branch 10 1 node1232 node1237
theorem node1231_ok : node1231.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1232_ok,node1237_ok⟩

def node1238 : Tree 2205 125 := (.bad 99)
theorem node1238_ok : node1238.valid bad endpoint (put (put (put lower 2 1) 7 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0)=true := by decide +kernel

def node1230 : Tree 2205 125 := .branch 9 1 node1231 node1238
theorem node1230_ok : node1230.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1231_ok,node1238_ok⟩

def node1239 : Tree 2205 125 := (.bad 98)
theorem node1239_ok : node1239.valid bad endpoint (put (put (put lower 2 1) 7 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1)=true := by decide +kernel

def node1229 : Tree 2205 125 := .branch 8 1 node1230 node1239
theorem node1229_ok : node1229.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1230_ok,node1239_ok⟩

def node1240 : Tree 2205 125 := (.bad 2134)
theorem node1240_ok : node1240.valid bad endpoint (put (put (put lower 2 1) 7 2) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3)=true := by decide +kernel

def node1228 : Tree 2205 125 := .branch 3 2 node1229 node1240
theorem node1228_ok : node1228.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1229_ok,node1240_ok⟩

def node1241 : Tree 2205 125 := (.bad 41)
theorem node1241_ok : node1241.valid bad endpoint (put (put (put lower 2 1) 7 2) 3 4) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6)=true := by decide +kernel

def node1227 : Tree 2205 125 := .branch 3 4 node1228 node1241
theorem node1227_ok : node1227.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1228_ok,node1241_ok⟩

def node1242 : Tree 2205 125 := (.bad 22)
theorem node1242_ok : node1242.valid bad endpoint (put (put (put lower 2 1) 7 2) 2 7) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1)=true := by decide +kernel

def node1226 : Tree 2205 125 := .branch 2 7 node1227 node1242
theorem node1226_ok : node1226.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1227_ok,node1242_ok⟩

def node1243 : Tree 2205 125 := (.bad 57)
theorem node1243_ok : node1243.valid bad endpoint (put (put (put lower 2 1) 7 2) 4 2) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0)=true := by decide +kernel

def node1225 : Tree 2205 125 := .branch 4 2 node1226 node1243
theorem node1225_ok : node1225.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1226_ok,node1243_ok⟩

def node1244 : Tree 2205 125 := (.bad 82)
theorem node1244_ok : node1244.valid bad endpoint (put (put (put lower 2 1) 7 2) 6 1) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0)=true := by decide +kernel

def node1224 : Tree 2205 125 := .branch 6 1 node1225 node1244
theorem node1224_ok : node1224.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1225_ok,node1244_ok⟩

def node1245 : Tree 2205 125 := (.bad 629)
theorem node1245_ok : node1245.valid bad endpoint (put (put (put lower 2 1) 7 2) 5 1) (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4)=true := by decide +kernel

def node1223 : Tree 2205 125 := .branch 5 1 node1224 node1245
theorem node1223_ok : node1223.valid bad endpoint (put (put lower 2 1) 7 2) (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node1224_ok,node1245_ok⟩

def node379 : Tree 2205 125 := .branch 7 2 node380 node1223
theorem node379_ok : node379.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node380_ok,node1223_ok⟩

def node1246 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 5 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2147))) (.branch 0 1 .skip (.bad 2146))) (.bad 61)) (.bad 60)) (.bad 59)) (.bad 58)) (.bad 67)) (.bad 620)) (.bad 66)) (.bad 65)) (.bad 64)) (.bad 33)) (.bad 15))
theorem node1246_ok : node1246.valid bad endpoint (put (put lower 2 1) 4 5) (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0)=true := by decide +kernel

def node378 : Tree 2205 125 := .branch 4 5 node379 node1246
theorem node378_ok : node378.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node379_ok,node1246_ok⟩
end Exhaustive50

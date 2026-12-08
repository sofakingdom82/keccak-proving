import Bounds50
import Boxes50Part30
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1265 : Tree 2205 125 := (.branch 1 1 .skip (.branch 1 9 (.branch 1 2 .skip (.branch 1 8 (.branch 3 1 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.bad 2155))))) (.branch 1 3 .skip (.branch 1 4 .skip (.branch 0 1 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 2157))) (.branch 1 7 (.branch 0 2 .skip (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2158))) (.branch 1 5 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2159)) (.bad 2160))))) (.branch 0 2 (.branch 2 2 .skip (.bad 2157)) (.bad 2156))))))) (.branch 0 5 (.branch 2 2 (.branch 3 1 .skip (.bad 2149)) (.branch 0 1 (.branch 3 1 .skip (.bad 2157)) (.bad 2161))) .skip))) (.branch 0 3 (.branch 3 1 (.branch 2 2 .skip (.branch 0 1 (.row 123) (.bad 2161))) (.bad 2149)) .skip)))
theorem node1265_ok : node1265.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9) 4 0) 12 0) 2 2)=true := by decide +kernel

def node1266 : Tree 2205 125 := (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 3 1 (.branch 1 3 .skip (.branch 0 1 (.branch 1 6 .skip (.branch 2 4 .skip (.bad 2153))) (.branch 1 6 (.branch 0 2 .skip (.branch 2 4 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 2162))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 2164)) (.bad 2165))))) (.branch 0 2 (.branch 2 4 .skip (.bad 2153)) (.bad 2163))))) (.bad 2150)) (.bad 2154)) (.bad 2154)) (.bad 2154))))
theorem node1266_ok : node1266.valid bad endpoint (put (put (put lower 2 1) 13 1) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9) 4 0) 12 0)=true := by decide +kernel

def node1264 : Tree 2205 125 := .branch 2 3 node1265 node1266
theorem node1264_ok : node1264.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9) 4 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1265_ok,node1266_ok⟩

def node1267 : Tree 2205 125 := (.bad 121)
theorem node1267_ok : node1267.valid bad endpoint (put (put (put lower 2 1) 13 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9) 4 0)=true := by decide +kernel

def node1263 : Tree 2205 125 := .branch 12 1 node1264 node1267
theorem node1263_ok : node1263.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1264_ok,node1267_ok⟩

def node1268 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2152)) (.bad 2166))) (.branch 1 6 .skip (.bad 2167)))) (.bad 121)) (.bad 609)) (.bad 2148))
theorem node1268_ok : node1268.valid bad endpoint (put (put (put lower 2 1) 13 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9)=true := by decide +kernel

def node1262 : Tree 2205 125 := .branch 4 1 node1263 node1268
theorem node1262_ok : node1262.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1263_ok,node1268_ok⟩

def node1269 : Tree 2205 125 := (.bad 624)
theorem node1269_ok : node1269.valid bad endpoint (put (put (put lower 2 1) 13 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4)=true := by decide +kernel

def node1261 : Tree 2205 125 := .branch 1 10 node1262 node1269
theorem node1261_ok : node1261.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1262_ok,node1269_ok⟩

def node1270 : Tree 2205 125 := (.bad 29)
theorem node1270_ok : node1270.valid bad endpoint (put (put (put lower 2 1) 13 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5)=true := by decide +kernel

def node1260 : Tree 2205 125 := .branch 2 5 node1261 node1270
theorem node1260_ok : node1260.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1261_ok,node1270_ok⟩

def node1271 : Tree 2205 125 := (.bad 29)
theorem node1271_ok : node1271.valid bad endpoint (put (put (put lower 2 1) 13 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1)=true := by decide +kernel

def node1259 : Tree 2205 125 := .branch 2 6 node1260 node1271
theorem node1259_ok : node1259.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1260_ok,node1271_ok⟩

def node1272 : Tree 2205 125 := (.bad 62)
theorem node1272_ok : node1272.valid bad endpoint (put (put (put lower 2 1) 13 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1258 : Tree 2205 125 := .branch 4 2 node1259 node1272
theorem node1258_ok : node1258.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1259_ok,node1272_ok⟩

def node1273 : Tree 2205 125 := (.bad 119)
theorem node1273_ok : node1273.valid bad endpoint (put (put (put lower 2 1) 13 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0)=true := by decide +kernel

def node1257 : Tree 2205 125 := .branch 11 1 node1258 node1273
theorem node1257_ok : node1257.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1258_ok,node1273_ok⟩

def node1274 : Tree 2205 125 := (.bad 116)
theorem node1274_ok : node1274.valid bad endpoint (put (put (put lower 2 1) 13 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0)=true := by decide +kernel

def node1256 : Tree 2205 125 := .branch 10 1 node1257 node1274
theorem node1256_ok : node1256.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1257_ok,node1274_ok⟩

def node1275 : Tree 2205 125 := (.bad 112)
theorem node1275_ok : node1275.valid bad endpoint (put (put (put lower 2 1) 13 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0)=true := by decide +kernel

def node1255 : Tree 2205 125 := .branch 9 1 node1256 node1275
theorem node1255_ok : node1255.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1256_ok,node1275_ok⟩

def node1276 : Tree 2205 125 := (.bad 105)
theorem node1276_ok : node1276.valid bad endpoint (put (put (put lower 2 1) 13 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2)=true := by decide +kernel

def node1254 : Tree 2205 125 := .branch 8 1 node1255 node1276
theorem node1254_ok : node1254.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1255_ok,node1276_ok⟩

def node1277 : Tree 2205 125 := (.bad 62)
theorem node1277_ok : node1277.valid bad endpoint (put (put (put lower 2 1) 13 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1)=true := by decide +kernel

def node1253 : Tree 2205 125 := .branch 4 3 node1254 node1277
theorem node1253_ok : node1253.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1254_ok,node1277_ok⟩

def node1278 : Tree 2205 125 := (.bad 2151)
theorem node1278_ok : node1278.valid bad endpoint (put (put (put lower 2 1) 13 1) 3 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3)=true := by decide +kernel

def node1252 : Tree 2205 125 := .branch 3 2 node1253 node1278
theorem node1252_ok : node1252.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1253_ok,node1278_ok⟩

def node1279 : Tree 2205 125 := (.bad 49)
theorem node1279_ok : node1279.valid bad endpoint (put (put (put lower 2 1) 13 1) 3 4) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6)=true := by decide +kernel

def node1251 : Tree 2205 125 := .branch 3 4 node1252 node1279
theorem node1251_ok : node1251.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1252_ok,node1279_ok⟩

def node1280 : Tree 2205 125 := (.bad 29)
theorem node1280_ok : node1280.valid bad endpoint (put (put (put lower 2 1) 13 1) 2 7) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0)=true := by decide +kernel

def node1250 : Tree 2205 125 := .branch 2 7 node1251 node1280
theorem node1250_ok : node1250.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1251_ok,node1280_ok⟩

def node1281 : Tree 2205 125 := (.bad 96)
theorem node1281_ok : node1281.valid bad endpoint (put (put (put lower 2 1) 13 1) 7 1) (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0)=true := by decide +kernel

def node1249 : Tree 2205 125 := .branch 7 1 node1250 node1281
theorem node1249_ok : node1249.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1250_ok,node1281_ok⟩

def node1282 : Tree 2205 125 := (.bad 85)
theorem node1282_ok : node1282.valid bad endpoint (put (put (put lower 2 1) 13 1) 6 1) (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0)=true := by decide +kernel

def node1248 : Tree 2205 125 := .branch 6 1 node1249 node1282
theorem node1248_ok : node1248.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1249_ok,node1282_ok⟩

def node1283 : Tree 2205 125 := (.bad 630)
theorem node1283_ok : node1283.valid bad endpoint (put (put (put lower 2 1) 13 1) 5 1) (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7)=true := by decide +kernel

def node1247 : Tree 2205 125 := .branch 5 1 node1248 node1283
theorem node1247_ok : node1247.valid bad endpoint (put (put lower 2 1) 13 1) (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7)=true := Bool.and_eq_true_iff.mpr ⟨node1248_ok,node1283_ok⟩

def node377 : Tree 2205 125 := .branch 13 1 node378 node1247
theorem node377_ok : node377.valid bad endpoint (put lower 2 1) (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7)=true := Bool.and_eq_true_iff.mpr ⟨node378_ok,node1247_ok⟩

def node1284 : Tree 2205 125 := (.bad 8)
theorem node1284_ok : node1284.valid bad endpoint (put (put lower 2 1) 3 8) (put (put (put (put upper 14 0) 5 3) 8 1) 6 2)=true := by decide +kernel

def node376 : Tree 2205 125 := .branch 3 8 node377 node1284
theorem node376_ok : node376.valid bad endpoint (put lower 2 1) (put (put (put (put upper 14 0) 5 3) 8 1) 6 2)=true := Bool.and_eq_true_iff.mpr ⟨node377_ok,node1284_ok⟩
end Exhaustive50

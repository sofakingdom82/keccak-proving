import Bounds50
import Boxes50Part9
import Boxes50Part31
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1285 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 621)) (.branch 0 3 (.branch 1 6 .skip (.bad 2169)) (.bad 2168)))) (.bad 85)) (.bad 91)) (.bad 90)) (.bad 89)) (.bad 88)) (.bad 87)) (.bad 92)) (.bad 68)) (.bad 52)) (.bad 39)) (.bad 20))
theorem node1285_ok : node1285.valid bad endpoint (put (put lower 2 1) 6 3) (put (put (put upper 14 0) 5 3) 8 1)=true := by decide +kernel

def node375 : Tree 2205 125 := .branch 6 3 node376 node1285
theorem node375_ok : node375.valid bad endpoint (put lower 2 1) (put (put (put upper 14 0) 5 3) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node376_ok,node1285_ok⟩

def node1286 : Tree 2205 125 := (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 2 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 2171))) (.bad 623))) (.bad 105)) (.bad 104)) (.bad 103)) (.bad 108)) (.bad 107)) (.branch 2 3 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2170)) (.branch 0 3 (.branch 1 6 .skip (.bad 2173)) (.bad 2172)))) (.bad 105)) (.bad 104)) (.bad 103)) (.bad 108)) (.bad 107)) (.bad 24))) (.bad 93)) (.bad 83)) (.bad 69)) (.bad 53)) (.bad 625))
theorem node1286_ok : node1286.valid bad endpoint (put (put lower 2 1) 8 2) (put (put upper 14 0) 5 3)=true := by decide +kernel

def node374 : Tree 2205 125 := .branch 8 2 node375 node1286
theorem node374_ok : node374.valid bad endpoint (put lower 2 1) (put (put upper 14 0) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node375_ok,node1286_ok⟩

def node1287 : Tree 2205 125 := (.bad 9)
theorem node1287_ok : node1287.valid bad endpoint (put (put lower 2 1) 5 4) (put upper 14 0)=true := by decide +kernel

def node373 : Tree 2205 125 := .branch 5 4 node374 node1287
theorem node373_ok : node373.valid bad endpoint (put lower 2 1) (put upper 14 0)=true := Bool.and_eq_true_iff.mpr ⟨node374_ok,node1287_ok⟩

def node1 : Tree 2205 125 := .branch 2 1 node2 node373
theorem node1_ok : node1.valid bad endpoint lower (put upper 14 0)=true := Bool.and_eq_true_iff.mpr ⟨node2_ok,node373_ok⟩

def node1302 : Tree 2205 125 := (.branch 2 4 (.branch 13 1 (.branch 2 2 (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 10 (.branch 1 3 .skip (.branch 1 9 (.branch 3 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 4 .skip (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.branch 2 1 .skip (.bad 2182))) (.branch 1 8 (.branch 0 2 .skip (.branch 2 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2183)) (.bad 2184))))) (.branch 0 2 (.branch 2 1 .skip (.bad 2182)) (.bad 2181))))))) (.branch 0 3 (.branch 3 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2185))) (.bad 2174)) .skip))) (.branch 0 3 (.branch 3 1 (.branch 2 1 .skip (.branch 0 1 (.row 124) (.bad 2185))) (.bad 2174)) .skip)))) (.branch 3 1 (.branch 1 5 .skip (.branch 0 5 (.branch 1 6 (.branch 0 4 .skip (.branch 2 3 .skip (.bad 2186))) (.branch 0 2 (.branch 2 3 (.branch 1 8 .skip (.bad 2180)) (.branch 1 7 .skip (.bad 2179))) (.branch 1 7 (.branch 2 3 .skip (.bad 2188)) (.bad 2189)))) (.branch 1 6 (.branch 2 3 .skip (.bad 2186)) (.bad 2187)))) (.bad 2177))) (.bad 123)) (.bad 30))
theorem node1302_ok : node1302.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 2 5) 2 4)=true := by decide +kernel

def node1303 : Tree 2205 125 := (.bad 30)
theorem node1303_ok : node1303.valid bad endpoint (put (put lower 14 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 2 5)=true := by decide +kernel

def node1301 : Tree 2205 125 := .branch 2 5 node1302 node1303
theorem node1301_ok : node1301.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1302_ok,node1303_ok⟩

def node1304 : Tree 2205 125 := (.bad 30)
theorem node1304_ok : node1304.valid bad endpoint (put (put lower 14 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0)=true := by decide +kernel

def node1300 : Tree 2205 125 := .branch 2 6 node1301 node1304
theorem node1300_ok : node1300.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1301_ok,node1304_ok⟩

def node1305 : Tree 2205 125 := (.bad 122)
theorem node1305_ok : node1305.valid bad endpoint (put (put lower 14 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1299 : Tree 2205 125 := .branch 12 1 node1300 node1305
theorem node1299_ok : node1299.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1300_ok,node1305_ok⟩

def node1306 : Tree 2205 125 := (.bad 120)
theorem node1306_ok : node1306.valid bad endpoint (put (put lower 14 1) 11 1) (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0)=true := by decide +kernel

def node1298 : Tree 2205 125 := .branch 11 1 node1299 node1306
theorem node1298_ok : node1298.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1299_ok,node1306_ok⟩

def node1307 : Tree 2205 125 := (.bad 117)
theorem node1307_ok : node1307.valid bad endpoint (put (put lower 14 1) 10 1) (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0)=true := by decide +kernel

def node1297 : Tree 2205 125 := .branch 10 1 node1298 node1307
theorem node1297_ok : node1297.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1298_ok,node1307_ok⟩

def node1308 : Tree 2205 125 := (.bad 113)
theorem node1308_ok : node1308.valid bad endpoint (put (put lower 14 1) 9 1) (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1)=true := by decide +kernel

def node1296 : Tree 2205 125 := .branch 9 1 node1297 node1308
theorem node1296_ok : node1296.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1297_ok,node1308_ok⟩

def node1309 : Tree 2205 125 := (.bad 50)
theorem node1309_ok : node1309.valid bad endpoint (put (put lower 14 1) 3 2) (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6)=true := by decide +kernel

def node1295 : Tree 2205 125 := .branch 3 2 node1296 node1309
theorem node1295_ok : node1295.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1296_ok,node1309_ok⟩

def node1310 : Tree 2205 125 := (.bad 30)
theorem node1310_ok : node1310.valid bad endpoint (put (put lower 14 1) 2 7) (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0)=true := by decide +kernel

def node1294 : Tree 2205 125 := .branch 2 7 node1295 node1310
theorem node1294_ok : node1294.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1295_ok,node1310_ok⟩

def node1311 : Tree 2205 125 := (.branch 2 1 (.branch 3 1 (.branch 4 2 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.branch 0 1 (.branch 1 9 .skip (.bad 2175)) (.bad 2190))) (.branch 1 7 .skip (.bad 2191))))) (.bad 123)) (.bad 122)) (.bad 120)) (.bad 117)) (.bad 113)) (.bad 63)) (.bad 2178)) (.bad 2176))
theorem node1311_ok : node1311.valid bad endpoint (put (put lower 14 1) 4 1) (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3)=true := by decide +kernel

def node1293 : Tree 2205 125 := .branch 4 1 node1294 node1311
theorem node1293_ok : node1293.valid bad endpoint (put lower 14 1) (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1294_ok,node1311_ok⟩

def node1312 : Tree 2205 125 := (.bad 50)
theorem node1312_ok : node1312.valid bad endpoint (put (put lower 14 1) 3 4) (put (put (put (put upper 5 0) 6 0) 7 0) 8 0)=true := by decide +kernel

def node1292 : Tree 2205 125 := .branch 3 4 node1293 node1312
theorem node1292_ok : node1292.valid bad endpoint (put lower 14 1) (put (put (put (put upper 5 0) 6 0) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1293_ok,node1312_ok⟩

def node1313 : Tree 2205 125 := (.bad 106)
theorem node1313_ok : node1313.valid bad endpoint (put (put lower 14 1) 8 1) (put (put (put upper 5 0) 6 0) 7 0)=true := by decide +kernel

def node1291 : Tree 2205 125 := .branch 8 1 node1292 node1313
theorem node1291_ok : node1291.valid bad endpoint (put lower 14 1) (put (put (put upper 5 0) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1292_ok,node1313_ok⟩

def node1314 : Tree 2205 125 := (.bad 97)
theorem node1314_ok : node1314.valid bad endpoint (put (put lower 14 1) 7 1) (put (put upper 5 0) 6 0)=true := by decide +kernel

def node1290 : Tree 2205 125 := .branch 7 1 node1291 node1314
theorem node1290_ok : node1290.valid bad endpoint (put lower 14 1) (put (put upper 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1291_ok,node1314_ok⟩

def node1315 : Tree 2205 125 := (.bad 86)
theorem node1315_ok : node1315.valid bad endpoint (put (put lower 14 1) 6 1) (put upper 5 0)=true := by decide +kernel

def node1289 : Tree 2205 125 := .branch 6 1 node1290 node1315
theorem node1289_ok : node1289.valid bad endpoint (put lower 14 1) (put upper 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1290_ok,node1315_ok⟩

def node1316 : Tree 2205 125 := (.bad 71)
theorem node1316_ok : node1316.valid bad endpoint (put (put lower 14 1) 5 1) upper=true := by decide +kernel

def node1288 : Tree 2205 125 := .branch 5 1 node1289 node1316
theorem node1288_ok : node1288.valid bad endpoint (put lower 14 1) upper=true := Bool.and_eq_true_iff.mpr ⟨node1289_ok,node1316_ok⟩

def node0 : Tree 2205 125 := .branch 14 1 node1 node1288
theorem node0_ok : node0.valid bad endpoint lower upper=true := Bool.and_eq_true_iff.mpr ⟨node1_ok,node1288_ok⟩
end Exhaustive50

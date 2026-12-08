import Bounds51
import Boxes51Part30
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1251 : Tree 2893 209 := .branch 1 10 node1252 node1269
theorem node1251_ok : node1251.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1) 3 3) 2 6) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1252_ok,node1269_ok⟩

def node1270 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 1218)) (.bad 2262)) (.bad 2261)) (.bad 2263)) (.bad 2249)) (.bad 2248))
theorem node1270_ok : node1270.valid bad endpoint (put (put (put lower 3 1) 4 3) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1) 3 3) 2 6)=true := by decide +kernel

def node1250 : Tree 2893 209 := .branch 2 6 node1251 node1270
theorem node1250_ok : node1250.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1) 3 3) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1251_ok,node1270_ok⟩

def node1271 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.row 164) (.bad 1218)) (.bad 2262)) (.bad 2261)) (.bad 2263)) (.bad 2249)) (.bad 2248))
theorem node1271_ok : node1271.valid bad endpoint (put (put (put lower 3 1) 4 3) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1) 3 3)=true := by decide +kernel

def node1249 : Tree 2893 209 := .branch 2 7 node1250 node1271
theorem node1249_ok : node1249.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1250_ok,node1271_ok⟩

def node1272 : Tree 2893 209 := (.branch 1 5 (.branch 2 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.branch 0 3 (.branch 1 4 .skip (.bad 2254)) (.branch 1 2 .skip (.bad 2308))) (.bad 1218)) (.bad 2264)) (.bad 2266)) (.bad 2258)) (.bad 2254))
theorem node1272_ok : node1272.valid bad endpoint (put (put (put lower 3 1) 4 3) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1)=true := by decide +kernel

def node1248 : Tree 2893 209 := .branch 3 4 node1249 node1272
theorem node1248_ok : node1248.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node1249_ok,node1272_ok⟩

def node1273 : Tree 2893 209 := (.bad 55)
theorem node1273_ok : node1273.valid bad endpoint (put (put (put lower 3 1) 4 3) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0)=true := by decide +kernel

def node1247 : Tree 2893 209 := .branch 9 2 node1248 node1273
theorem node1247_ok : node1247.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1248_ok,node1273_ok⟩

def node1274 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 1 10 (.branch 1 9 (.branch 9 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2257)) (.bad 2309))) (.bad 174)) (.bad 2257)) (.bad 2257)) (.bad 918)) (.bad 916)) (.bad 2265)) (.bad 2259))
theorem node1274_ok : node1274.valid bad endpoint (put (put (put lower 3 1) 4 3) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0)=true := by decide +kernel

def node1246 : Tree 2893 209 := .branch 7 1 node1247 node1274
theorem node1246_ok : node1246.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1247_ok,node1274_ok⟩

def node1275 : Tree 2893 209 := (.bad 1217)
theorem node1275_ok : node1275.valid bad endpoint (put (put (put lower 3 1) 4 3) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3)=true := by decide +kernel

def node1245 : Tree 2893 209 := .branch 8 1 node1246 node1275
theorem node1245_ok : node1245.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node1246_ok,node1275_ok⟩

def node729 : Tree 2893 209 := .branch 4 3 node730 node1245
theorem node729_ok : node729.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node730_ok,node1245_ok⟩

def node1276 : Tree 2893 209 := (.branch 2 4 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 9 2 (.branch 9 1 (.branch 2 2 (.branch 1 1 .skip (.branch 0 3 (.branch 3 2 (.branch 1 6 .skip (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2314)))) (.branch 1 4 .skip (.branch 1 5 (.branch 2 1 .skip (.bad 2316)) (.bad 2310)))) (.branch 1 4 (.branch 2 1 .skip (.branch 1 2 .skip (.branch 3 2 .skip (.bad 2317)))) (.branch 2 1 (.branch 3 2 (.branch 0 4 .skip (.branch 1 6 .skip (.bad 2313))) (.bad 2315)) (.branch 0 4 (.branch 1 5 (.branch 3 2 .skip (.bad 2316)) (.bad 2314)) (.bad 2318)))))) (.branch 1 6 (.branch 1 5 (.branch 1 4 (.branch 3 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2319))) (.branch 1 2 .skip (.bad 2321)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 3 .skip (.bad 2322)) (.bad 2320)))) (.bad 2311)) (.bad 2312)) (.bad 2312)) (.bad 2312))) (.bad 70)) (.bad 55)) (.bad 1241)) (.bad 1241)) (.bad 1241)) (.bad 1241)) (.bad 69)) (.bad 68)) (.bad 1250)) (.bad 1249)) (.bad 1244)) (.bad 1242))
theorem node1276_ok : node1276.valid bad endpoint (put (put lower 3 1) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7)=true := by decide +kernel

def node728 : Tree 2893 209 := .branch 4 4 node729 node1276
theorem node728_ok : node728.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node729_ok,node1276_ok⟩

def node1289 : Tree 2893 209 := (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 0 1 .skip (.branch 1 1 (.branch 0 5 .skip (.branch 6 1 .skip (.bad 2327))) (.branch 6 1 .skip (.bad 2338)))) (.branch 1 2 (.branch 6 1 (.branch 0 5 (.branch 0 4 .skip (.branch 1 1 .skip (.row 165))) (.bad 2326)) (.bad 1370)) (.bad 2333))) (.branch 6 1 (.branch 5 1 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 0 4 (.branch 1 2 .skip (.row 166)) (.bad 2339)))) (.bad 2336)) (.branch 0 1 (.branch 1 1 (.branch 5 1 (.row 167) (.bad 1311)) (.bad 1556)) (.bad 1369)))) (.branch 5 1 (.branch 4 1 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 2 .skip (.branch 0 5 (.row 168) (.bad 2341))))) (.bad 2335)) (.branch 0 1 (.branch 1 2 (.branch 6 1 .skip (.bad 1310)) (.bad 1603)) (.bad 2340))) (.bad 2334)))
theorem node1289_ok : node1289.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0) 1 2)=true := by decide +kernel

def node1290 : Tree 2893 209 := (.branch 5 1 (.branch 4 1 (.branch 6 1 (.branch 3 2 (.branch 0 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 4 .skip (.branch 0 5 (.row 170) (.row 169))))) (.branch 0 2 .skip (.bad 2324)))) (.branch 0 3 (.branch 1 4 (.branch 0 2 .skip (.row 171)) (.branch 0 1 (.branch 1 5 (.row 172) (.bad 2331)) (.bad 2344))) (.bad 2342))) (.bad 1599)) (.branch 0 3 (.branch 1 4 (.branch 3 2 (.branch 0 2 (.branch 6 1 (.branch 0 1 .skip (.row 173)) (.bad 1556)) (.bad 2343)) (.bad 1603)) (.bad 2332)) (.bad 2343))) (.bad 2333))
theorem node1290_ok : node1290.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0)=true := by decide +kernel

def node1288 : Tree 2893 209 := .branch 1 3 node1289 node1290
theorem node1288_ok : node1288.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1289_ok,node1290_ok⟩

def node1291 : Tree 2893 209 := (.bad 1235)
theorem node1291_ok : node1291.valid bad endpoint (put (put (put lower 3 1) 2 8) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5)=true := by decide +kernel

def node1287 : Tree 2893 209 := .branch 9 1 node1288 node1291
theorem node1287_ok : node1287.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5)=true := Bool.and_eq_true_iff.mpr ⟨node1288_ok,node1291_ok⟩

def node1292 : Tree 2893 209 := (.branch 0 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.row 174) (.bad 1235)) (.bad 1599)) (.bad 2333)) (.bad 2332)) (.bad 2331)) (.bad 2337))
theorem node1292_ok : node1292.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1)=true := by decide +kernel

def node1286 : Tree 2893 209 := .branch 1 6 node1287 node1292
theorem node1286_ok : node1286.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node1287_ok,node1292_ok⟩

def node1293 : Tree 2893 209 := (.bad 46)
theorem node1293_ok : node1293.valid bad endpoint (put (put (put lower 3 1) 2 8) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6)=true := by decide +kernel

def node1285 : Tree 2893 209 := .branch 9 2 node1286 node1293
theorem node1285_ok : node1285.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node1286_ok,node1293_ok⟩

def node1294 : Tree 2893 209 := (.bad 1259)
theorem node1294_ok : node1294.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7)=true := by decide +kernel

def node1284 : Tree 2893 209 := .branch 1 7 node1285 node1294
theorem node1284_ok : node1284.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1285_ok,node1294_ok⟩

def node1295 : Tree 2893 209 := (.bad 1259)
theorem node1295_ok : node1295.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8)=true := by decide +kernel

def node1283 : Tree 2893 209 := .branch 1 8 node1284 node1295
theorem node1283_ok : node1283.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1284_ok,node1295_ok⟩

def node1296 : Tree 2893 209 := (.bad 1259)
theorem node1296_ok : node1296.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9)=true := by decide +kernel

def node1282 : Tree 2893 209 := .branch 1 9 node1283 node1296
theorem node1282_ok : node1282.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1283_ok,node1296_ok⟩

def node1297 : Tree 2893 209 := (.bad 1259)
theorem node1297_ok : node1297.valid bad endpoint (put (put (put lower 3 1) 2 8) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0)=true := by decide +kernel

def node1281 : Tree 2893 209 := .branch 1 10 node1282 node1297
theorem node1281_ok : node1281.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1282_ok,node1297_ok⟩

def node1298 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 1293)) (.bad 1377)) (.bad 1382)) (.bad 1381)) (.bad 1379)) (.bad 2330)) (.bad 2323))
theorem node1298_ok : node1298.valid bad endpoint (put (put (put lower 3 1) 2 8) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0)=true := by decide +kernel

def node1280 : Tree 2893 209 := .branch 8 1 node1281 node1298
theorem node1280_ok : node1280.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1281_ok,node1298_ok⟩

def node1299 : Tree 2893 209 := (.branch 1 1 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 3 2 .skip (.branch 0 1 (.row 175) (.bad 1368))) (.bad 1303)) (.bad 1378)) (.bad 1334)) (.bad 1337)) (.bad 1336)) (.bad 2325)) (.bad 2329))
theorem node1299_ok : node1299.valid bad endpoint (put (put (put lower 3 1) 2 8) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2)=true := by decide +kernel

def node1279 : Tree 2893 209 := .branch 7 1 node1280 node1299
theorem node1279_ok : node1279.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1280_ok,node1299_ok⟩

def node1300 : Tree 2893 209 := (.branch 1 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 3 4 (.branch 0 5 (.branch 0 4 .skip (.row 178)) (.row 177)) (.branch 0 1 (.row 176) (.bad 1348))) (.bad 1313)) (.bad 1380)) (.bad 1335)) (.bad 2335)) (.bad 1321)) (.bad 1308)) (.bad 2328))
theorem node1300_ok : node1300.valid bad endpoint (put (put (put lower 3 1) 2 8) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1)=true := by decide +kernel

def node1278 : Tree 2893 209 := .branch 3 3 node1279 node1300
theorem node1278_ok : node1278.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1279_ok,node1300_ok⟩

def node1301 : Tree 2893 209 := (.bad 1245)
theorem node1301_ok : node1301.valid bad endpoint (put (put (put lower 3 1) 2 8) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8)=true := by decide +kernel
end Exhaustive51

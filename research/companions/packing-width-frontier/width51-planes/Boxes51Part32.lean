import Bounds51
import Boxes51Part31
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1277 : Tree 2893 209 := .branch 4 2 node1278 node1301
theorem node1277_ok : node1277.valid bad endpoint (put (put lower 3 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node1278_ok,node1301_ok⟩

def node727 : Tree 2893 209 := .branch 2 8 node728 node1277
theorem node727_ok : node727.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node728_ok,node1277_ok⟩

def node1306 : Tree 2893 209 := (.branch 3 4 (.branch 5 1 (.branch 8 1 (.branch 9 2 (.branch 4 1 (.branch 3 3 (.branch 9 1 (.branch 0 5 (.branch 1 4 (.branch 1 3 (.branch 1 1 .skip (.branch 0 1 .skip (.branch 3 2 .skip (.branch 1 2 (.branch 0 3 .skip (.branch 0 4 (.row 180) (.bad 2347))) (.branch 0 2 (.row 179) (.bad 2353)))))) (.branch 3 2 (.branch 0 4 (.branch 0 3 .skip (.row 181)) (.bad 2352)) (.bad 2350))) (.branch 0 2 (.branch 3 2 (.branch 0 1 .skip (.row 182)) (.bad 2350)) (.bad 2351))) (.branch 1 2 (.branch 3 2 .skip (.bad 2347)) (.bad 2352))) (.bad 1235)) (.branch 0 3 (.branch 1 1 (.branch 0 2 (.branch 9 1 (.branch 0 1 .skip (.row 183)) (.bad 1313)) (.bad 2346)) (.bad 2328)) (.bad 2346))) (.branch 1 1 (.branch 3 3 (.branch 0 5 (.branch 3 2 (.branch 9 1 (.branch 0 4 .skip (.row 184)) (.bad 1315)) (.branch 0 1 (.branch 9 1 (.row 185) (.bad 1317)) (.bad 2340))) (.bad 2348)) (.bad 1308)) (.bad 2349))) (.bad 46)) (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 4 1 (.branch 9 1 (.row 186) (.bad 1293)) (.bad 1381)) (.bad 1379)) (.bad 2330)) (.bad 2323))) (.branch 0 1 (.branch 3 2 (.branch 1 2 (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 1314)) (.bad 1382)) (.bad 2336)) (.bad 2333)) (.bad 2334)) (.bad 2345))) (.bad 10))
theorem node1306_ok : node1306.valid bad endpoint (put (put lower 3 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1) 1 4) 6 0) 7 0)=true := by decide +kernel

def node1307 : Tree 2893 209 := (.bad 1230)
theorem node1307_ok : node1307.valid bad endpoint (put (put (put lower 3 1) 2 9) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1) 1 4) 6 0)=true := by decide +kernel

def node1305 : Tree 2893 209 := .branch 7 1 node1306 node1307
theorem node1305_ok : node1305.valid bad endpoint (put (put lower 3 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1) 1 4) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1306_ok,node1307_ok⟩

def node1308 : Tree 2893 209 := (.bad 1224)
theorem node1308_ok : node1308.valid bad endpoint (put (put (put lower 3 1) 2 9) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1) 1 4)=true := by decide +kernel

def node1304 : Tree 2893 209 := .branch 6 1 node1305 node1308
theorem node1304_ok : node1304.valid bad endpoint (put (put lower 3 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1) 1 4)=true := Bool.and_eq_true_iff.mpr ⟨node1305_ok,node1308_ok⟩

def node1309 : Tree 2893 209 := (.bad 1258)
theorem node1309_ok : node1309.valid bad endpoint (put (put (put lower 3 1) 2 9) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1)=true := by decide +kernel

def node1303 : Tree 2893 209 := .branch 1 5 node1304 node1309
theorem node1303_ok : node1303.valid bad endpoint (put (put lower 3 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1304_ok,node1309_ok⟩

def node1310 : Tree 2893 209 := (.bad 1245)
theorem node1310_ok : node1310.valid bad endpoint (put (put (put lower 3 1) 2 9) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1)=true := by decide +kernel

def node1302 : Tree 2893 209 := .branch 4 2 node1303 node1310
theorem node1302_ok : node1302.valid bad endpoint (put (put lower 3 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1303_ok,node1310_ok⟩

def node726 : Tree 2893 209 := .branch 2 9 node727 node1302
theorem node726_ok : node726.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node727_ok,node1302_ok⟩

def node1328 : Tree 2893 209 := (.branch 3 2 (.branch 1 4 .skip (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 7 (.branch 2 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2370))) (.branch 0 3 (.branch 1 6 .skip (.bad 2371)) (.branch 1 5 .skip (.bad 2372)))) (.branch 0 1 (.branch 2 1 .skip (.bad 2371)) (.bad 2369))))) (.branch 2 1 (.branch 3 3 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 2375)))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2373)) (.bad 2376)))) (.branch 4 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2357)) (.branch 1 5 .skip (.bad 2377)))) (.bad 2365))) (.branch 1 1 .skip (.branch 4 1 (.branch 1 2 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 3 3 .skip (.bad 2381)))) (.branch 0 1 (.branch 3 3 .skip (.bad 2379)) (.branch 1 6 (.branch 0 5 (.branch 3 3 .skip (.bad 2379)) (.bad 2380)) (.bad 2378))))) (.bad 2374)))))
theorem node1328_ok : node1328.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4) 2 3) 9 0) 2 1)=true := by decide +kernel

def node1329 : Tree 2893 209 := (.branch 1 7 (.branch 4 1 (.branch 3 3 (.branch 1 1 .skip (.branch 0 3 (.branch 3 2 (.branch 1 6 .skip (.branch 0 1 .skip (.branch 2 3 .skip (.bad 2385)))) (.branch 1 4 .skip (.branch 1 5 (.branch 2 3 .skip (.bad 2387)) (.bad 2382)))) (.branch 1 4 (.branch 2 3 .skip (.branch 1 2 .skip (.branch 3 2 .skip (.bad 2388)))) (.branch 2 3 (.branch 3 2 (.branch 0 4 .skip (.branch 1 6 .skip (.bad 2384))) (.bad 2386)) (.branch 0 4 (.branch 1 5 (.branch 3 2 .skip (.bad 2387)) (.bad 2385)) (.bad 2389)))))) (.bad 2361)) (.branch 2 3 (.branch 3 2 (.branch 1 3 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 2383)) (.bad 2390))) (.bad 2374)) (.bad 2362))) (.bad 2368))
theorem node1329_ok : node1329.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4) 2 3) 9 0)=true := by decide +kernel

def node1327 : Tree 2893 209 := .branch 2 2 node1328 node1329
theorem node1327_ok : node1327.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4) 2 3) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1328_ok,node1329_ok⟩

def node1330 : Tree 2893 209 := (.bad 91)
theorem node1330_ok : node1330.valid bad endpoint (put (put (put lower 3 1) 6 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4) 2 3)=true := by decide +kernel

def node1326 : Tree 2893 209 := .branch 9 1 node1327 node1330
theorem node1326_ok : node1326.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1327_ok,node1330_ok⟩

def node1331 : Tree 2893 209 := (.branch 1 4 (.branch 3 2 (.branch 4 1 (.branch 9 1 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2391))) (.bad 91)) (.bad 2362)) (.bad 2360)) (.bad 2367))
theorem node1331_ok : node1331.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4)=true := by decide +kernel

def node1325 : Tree 2893 209 := .branch 2 4 node1326 node1331
theorem node1325_ok : node1325.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1326_ok,node1331_ok⟩

def node1332 : Tree 2893 209 := (.branch 1 4 (.branch 3 2 (.branch 4 1 (.branch 1 3 (.branch 0 3 (.branch 9 1 .skip (.bad 91)) (.branch 1 1 (.branch 9 1 .skip (.bad 91)) (.bad 2392))) (.bad 2355)) (.bad 2362)) (.bad 2360)) (.bad 2355))
theorem node1332_ok : node1332.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7)=true := by decide +kernel

def node1324 : Tree 2893 209 := .branch 2 5 node1325 node1332
theorem node1324_ok : node1324.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1325_ok,node1332_ok⟩

def node1333 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 2 2 (.branch 0 5 (.branch 0 4 (.branch 4 1 (.branch 9 1 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 2393))) (.bad 91)) (.branch 0 1 (.branch 2 1 (.branch 9 1 .skip (.bad 91)) (.bad 2371)) (.bad 2369))) .skip) .skip) (.bad 2368)) (.bad 2356)) (.bad 2368))
theorem node1333_ok : node1333.valid bad endpoint (put (put (put lower 3 1) 6 2) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8)=true := by decide +kernel

def node1323 : Tree 2893 209 := .branch 1 8 node1324 node1333
theorem node1323_ok : node1323.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1324_ok,node1333_ok⟩

def node1334 : Tree 2893 209 := (.branch 0 3 (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 2 2 (.branch 9 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2394))) (.bad 91)) (.bad 2368)) (.bad 2358)) (.bad 2356)) (.bad 2368)) .skip)
theorem node1334_ok : node1334.valid bad endpoint (put (put (put lower 3 1) 6 2) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0)=true := by decide +kernel

def node1322 : Tree 2893 209 := .branch 1 9 node1323 node1334
theorem node1322_ok : node1322.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1323_ok,node1334_ok⟩

def node1335 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 2 2 (.branch 1 9 (.branch 9 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 2397))) (.branch 0 5 (.branch 1 7 (.branch 2 1 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 2396))) (.branch 0 1 .skip (.bad 2398))) (.bad 2359)) (.bad 2395)))) (.bad 91)) (.bad 2359)) (.bad 2363)) (.bad 2366)) (.bad 2364)) (.bad 2363))
theorem node1335_ok : node1335.valid bad endpoint (put (put (put lower 3 1) 6 2) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9)=true := by decide +kernel

def node1321 : Tree 2893 209 := .branch 5 1 node1322 node1335
theorem node1321_ok : node1321.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1322_ok,node1335_ok⟩

def node1336 : Tree 2893 209 := (.branch 2 1 (.branch 0 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 9 1 .skip (.bad 91)) .skip) (.bad 2359)) (.bad 2358)) (.bad 2356)) .skip) (.bad 2354))
theorem node1336_ok : node1336.valid bad endpoint (put (put (put lower 3 1) 6 2) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1)=true := by decide +kernel

def node1320 : Tree 2893 209 := .branch 1 10 node1321 node1336
theorem node1320_ok : node1320.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node1321_ok,node1336_ok⟩

def node1337 : Tree 2893 209 := (.bad 87)
theorem node1337_ok : node1337.valid bad endpoint (put (put (put lower 3 1) 6 2) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5)=true := by decide +kernel

def node1319 : Tree 2893 209 := .branch 9 2 node1320 node1337
theorem node1319_ok : node1319.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1320_ok,node1337_ok⟩

def node1338 : Tree 2893 209 := (.bad 1207)
theorem node1338_ok : node1338.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6)=true := by decide +kernel

def node1318 : Tree 2893 209 := .branch 2 6 node1319 node1338
theorem node1318_ok : node1318.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1319_ok,node1338_ok⟩

def node1339 : Tree 2893 209 := (.bad 1207)
theorem node1339_ok : node1339.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7)=true := by decide +kernel

def node1317 : Tree 2893 209 := .branch 2 7 node1318 node1339
theorem node1317_ok : node1317.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node1318_ok,node1339_ok⟩

def node1340 : Tree 2893 209 := (.bad 1207)
theorem node1340_ok : node1340.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8)=true := by decide +kernel

def node1316 : Tree 2893 209 := .branch 2 8 node1317 node1340
theorem node1316_ok : node1316.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node1317_ok,node1340_ok⟩

def node1341 : Tree 2893 209 := (.bad 1207)
theorem node1341_ok : node1341.valid bad endpoint (put (put (put lower 3 1) 6 2) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3)=true := by decide +kernel

def node1315 : Tree 2893 209 := .branch 2 9 node1316 node1341
theorem node1315_ok : node1315.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1316_ok,node1341_ok⟩

def node1342 : Tree 2893 209 := (.bad 39)
theorem node1342_ok : node1342.valid bad endpoint (put (put (put lower 3 1) 6 2) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0)=true := by decide +kernel
end Exhaustive51

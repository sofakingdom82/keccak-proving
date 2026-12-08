import Profile60Boxes25
import Profile60Rows1
import Profile60Rows13
import Profile60Rows16
import Profile60Rows18
import Profile60Rows2
import Profile60Rows20
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2340 : Tree := .branch 3 2 node2328 node2339
theorem valid2340 : node2340.valid ![1,0,6,1,0,0,0] ![5,0,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2328,valid2339⟩
def node2341 : Tree := .branch 0 1 node2327 node2340
theorem valid2341 : node2341.valid ![0,0,6,1,0,0,0] ![5,0,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2327,valid2340⟩
def node2342 : Tree := (.bad r271)
theorem valid2342 : node2342.valid ![0,0,6,1,5,0,0] ![5,0,6,6,5,3,3]=true := by decide +kernel
def node2343 : Tree := .branch 4 5 node2341 node2342
theorem valid2343 : node2343.valid ![0,0,6,1,0,0,0] ![5,0,6,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2341,valid2342⟩
def node2344 : Tree := (.bad r266)
theorem valid2344 : node2344.valid ![0,0,6,1,0,4,0] ![5,0,6,6,5,4,3]=true := by decide +kernel
def node2345 : Tree := .branch 5 4 node2343 node2344
theorem valid2345 : node2345.valid ![0,0,6,1,0,0,0] ![5,0,6,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2343,valid2344⟩
def node2346 : Tree := .branch 3 1 node2326 node2345
theorem valid2346 : node2346.valid ![0,0,6,0,0,0,0] ![5,0,6,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2326,valid2345⟩
def node2347 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r260))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r263))) (.bad r262)) (.bad r289))) (.bad r288))) (.bad r261)))
theorem valid2347 : node2347.valid ![0,0,7,0,0,0,0] ![0,0,7,0,4,3,3]=true := by decide +kernel
def node2348 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r260))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r264))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r263))) (.bad r265))) (.bad r262)) (.bad r288))) (.bad r261))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r260))) (.bad r284)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r289)))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r2028))) (.bad r288))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r289)))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r2028))) (.bad r288)))) (.bad r261)) (.bad r2027))))
theorem valid2348 : node2348.valid ![1,0,7,0,0,0,0] ![5,0,7,0,4,3,3]=true := by decide +kernel
def node2349 : Tree := .branch 0 1 node2347 node2348
theorem valid2349 : node2349.valid ![0,0,7,0,0,0,0] ![5,0,7,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2347,valid2348⟩
def node2350 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r294)) (.bad r295))) (.bad r269)) (.bad r293))) (.bad r268))) (.branch 5 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r272))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r275))) (.bad r299))) (.bad r274)) (.bad r298))) (.branch 6 2 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r248))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r278))) (.branch 4 2 (.branch 6 1 .skip (.bad r251)) (.bad r279))) (.bad r277))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.bad r302))) (.branch 4 1 (.branch 3 6 .skip (.bad r259)) (.bad r282))) (.branch 6 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r254)) (.bad r258))) (.bad r303)) (.bad r280))) (.bad r255)) (.bad r281))) (.bad r300))) (.bad r276)) (.bad r296)))
theorem valid2350 : node2350.valid ![0,0,7,1,0,0,0] ![0,0,7,6,4,3,2]=true := by decide +kernel
def node2351 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r269)) (.bad r270)) (.bad r294))) (.bad r293))) (.bad r268))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2029))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r293))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r267)) (.bad r270))) (.bad r294))) (.bad r268)) (.bad r2030))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r292)))) (.bad r2029))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r293)) (.bad r295)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r267)) (.bad r270)) (.bad r2921))) (.bad r294))) (.bad r268)) (.bad r2030)))))
theorem valid2351 : node2351.valid ![1,0,7,1,0,0,0] ![5,0,7,1,3,3,2]=true := by decide +kernel
def node2352 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r299)) (.bad r1462))) (.bad r274)) (.bad r298))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r279))) (.bad r1464))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.bad r302))) (.branch 3 5 (.branch 4 1 .skip (.bad r282)) (.bad r1460))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r303)) (.bad r280)) (.bad r1459)))) (.bad r1458)) (.bad r300)) (.bad r1463)))
theorem valid2352 : node2352.valid ![1,0,7,2,0,0,0] ![1,0,7,6,3,2,2]=true := by decide +kernel
def node2353 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r247))) (.branch 4 2 (.branch 6 1 .skip (.bad r297)) (.bad r1462))) (.bad r274)) (.bad r298))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3652))) (.bad r299))) (.branch 4 2 (.branch 6 1 .skip (.bad r297)) (.bad r1462))) (.bad r274)) (.bad r298))))
theorem valid2353 : node2353.valid ![2,0,7,2,0,0,0] ![5,0,7,2,3,2,2]=true := by decide +kernel
def node2354 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r279))) (.bad r1464))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r1460))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r2032))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r282)) (.bad r1459)) (.bad r302))) (.bad r2031))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1464))) (.branch 6 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r3653)) (.bad r279))) (.bad r301))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r1460))) (.branch 0 4 (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r2032)) (.bad r2924))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r282)) (.bad r1459)) (.bad r302))) (.bad r2031)))) (.bad r1458)) (.bad r300)) (.bad r1463))
theorem valid2354 : node2354.valid ![2,0,7,3,0,0,0] ![5,0,7,6,3,2,2]=true := by decide +kernel
def node2355 : Tree := .branch 3 3 node2353 node2354
theorem valid2355 : node2355.valid ![2,0,7,2,0,0,0] ![5,0,7,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2353,valid2354⟩
def node2356 : Tree := .branch 0 2 node2352 node2355
theorem valid2356 : node2356.valid ![1,0,7,2,0,0,0] ![5,0,7,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2352,valid2355⟩
def node2357 : Tree := (.bad r296)
theorem valid2357 : node2357.valid ![1,0,7,2,0,3,0] ![5,0,7,6,3,3,2]=true := by decide +kernel
def node2358 : Tree := .branch 5 3 node2356 node2357
theorem valid2358 : node2358.valid ![1,0,7,2,0,0,0] ![5,0,7,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2356,valid2357⟩
def node2359 : Tree := .branch 3 2 node2351 node2358
theorem valid2359 : node2359.valid ![1,0,7,1,0,0,0] ![5,0,7,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2351,valid2358⟩
def node2360 : Tree := (.bad r1461)
theorem valid2360 : node2360.valid ![1,0,7,1,4,0,0] ![5,0,7,6,4,3,2]=true := by decide +kernel
def node2361 : Tree := .branch 4 4 node2359 node2360
theorem valid2361 : node2361.valid ![1,0,7,1,0,0,0] ![5,0,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2359,valid2360⟩
def node2362 : Tree := .branch 0 1 node2350 node2361
theorem valid2362 : node2362.valid ![0,0,7,1,0,0,0] ![5,0,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2350,valid2361⟩
def node2363 : Tree := (.bad r291)
theorem valid2363 : node2363.valid ![0,0,7,1,0,0,3] ![5,0,7,6,4,3,3]=true := by decide +kernel
def node2364 : Tree := .branch 6 3 node2362 node2363
theorem valid2364 : node2364.valid ![0,0,7,1,0,0,0] ![5,0,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2362,valid2363⟩
def node2365 : Tree := .branch 3 1 node2349 node2364
theorem valid2365 : node2365.valid ![0,0,7,0,0,0,0] ![5,0,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2349,valid2364⟩
def node2366 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r260))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r289))) (.bad r308))) (.bad r288)) (.bad r307))) (.bad r305)))
theorem valid2366 : node2366.valid ![0,0,8,0,0,0,0] ![0,0,8,0,4,3,2]=true := by decide +kernel
def node2367 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r286))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r308)) (.bad r1465))) (.bad r288)) (.bad r307))) (.bad r305))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)) (.bad r2926)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r308)) (.bad r1465))) (.bad r288)) (.bad r307))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r308))) (.branch 4 3 (.branch 6 1 .skip (.bad r306)) (.bad r1465))) (.bad r288)) (.bad r307)))) (.bad r305))))
theorem valid2367 : node2367.valid ![1,0,8,0,0,0,0] ![5,0,8,0,4,3,2]=true := by decide +kernel
def node2368 : Tree := .branch 0 1 node2366 node2367
theorem valid2368 : node2368.valid ![0,0,8,0,0,0,0] ![5,0,8,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2366,valid2367⟩
def node2369 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r309))) (.branch 6 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r267))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r294))) (.branch 4 3 (.branch 6 1 .skip (.bad r270)) (.bad r295))) (.bad r293))) (.bad r311))) (.branch 6 2 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r299))) (.branch 6 1 (.branch 4 3 .skip (.bad r275)) (.bad r297))) (.bad r298))) (.branch 4 2 (.branch 3 4 (.branch 5 1 .skip (.branch 6 1 (.branch 4 1 .skip (.branch 5 2 .skip (.bad r277))) (.bad r301))) (.branch 5 1 (.branch 4 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r316))) (.branch 3 5 (.branch 6 1 .skip (.bad r282)) (.bad r302))) (.bad r315))) (.bad r314))) (.bad r276)) (.bad r313)))
theorem valid2369 : node2369.valid ![0,0,8,1,0,0,0] ![0,0,8,6,4,2,2]=true := by decide +kernel
def node2370 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r309))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r295))) (.bad r1467))) (.bad r311)) (.bad r1466))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r292))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r295))) (.bad r1467))) (.bad r311)) (.bad r1466))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1467))) (.branch 6 1 (.branch 4 3 .skip (.bad r295)) (.bad r312))) (.bad r311)) (.bad r1466)))))
theorem valid2370 : node2370.valid ![1,0,8,1,0,0,0] ![5,0,8,1,3,2,2]=true := by decide +kernel
def node2371 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r299))) (.branch 4 2 (.branch 6 1 .skip (.bad r297)) (.bad r1462))) (.bad r298))) (.branch 4 2 (.branch 5 2 (.branch 3 4 (.branch 6 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad r301)) (.bad r1464))) (.branch 5 1 (.branch 4 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r316))) (.branch 3 5 (.branch 6 1 .skip (.bad r282)) (.bad r302))) (.bad r315))) (.bad r1463)) (.bad r314)))
theorem valid2371 : node2371.valid ![1,0,8,2,0,0,0] ![1,0,8,6,3,2,1]=true := by decide +kernel
def node2372 : Tree := (.branch 4 3 (.branch 3 6 (.branch 0 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r1462)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r1468))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 5 .skip (.branch 6 1 .skip (.bad r316))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r302)) (.bad r1464)) (.bad r2035))) (.bad r1463)) (.bad r314))) (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r1462)) (.bad r2929)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r1468))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r2036))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r302)) (.bad r2931))) (.bad r1464)) (.bad r2035))) (.bad r1463)) (.bad r314)))) (.bad r2037)) (.bad r2034))
theorem valid2372 : node2372.valid ![2,0,8,2,0,0,0] ![5,0,8,6,3,2,1]=true := by decide +kernel
def node2373 : Tree := .branch 0 2 node2371 node2372
theorem valid2373 : node2373.valid ![1,0,8,2,0,0,0] ![5,0,8,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2371,valid2372⟩
def node2374 : Tree := (.bad r313)
theorem valid2374 : node2374.valid ![1,0,8,2,0,0,2] ![5,0,8,6,3,2,2]=true := by decide +kernel
def node2375 : Tree := .branch 6 2 node2373 node2374
theorem valid2375 : node2375.valid ![1,0,8,2,0,0,0] ![5,0,8,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2373,valid2374⟩
def node2376 : Tree := .branch 3 2 node2370 node2375
theorem valid2376 : node2376.valid ![1,0,8,1,0,0,0] ![5,0,8,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2370,valid2375⟩
def node2377 : Tree := (.bad r1461)
theorem valid2377 : node2377.valid ![1,0,8,1,4,0,0] ![5,0,8,6,4,2,2]=true := by decide +kernel
def node2378 : Tree := .branch 4 4 node2376 node2377
theorem valid2378 : node2378.valid ![1,0,8,1,0,0,0] ![5,0,8,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2376,valid2377⟩
def node2379 : Tree := .branch 0 1 node2369 node2378
theorem valid2379 : node2379.valid ![0,0,8,1,0,0,0] ![5,0,8,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2369,valid2378⟩
def node2380 : Tree := (.bad r310)
theorem valid2380 : node2380.valid ![0,0,8,1,0,3,0] ![5,0,8,6,4,3,2]=true := by decide +kernel
def node2381 : Tree := .branch 5 3 node2379 node2380
theorem valid2381 : node2381.valid ![0,0,8,1,0,0,0] ![5,0,8,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2379,valid2380⟩
def node2382 : Tree := .branch 3 1 node2368 node2381
theorem valid2382 : node2382.valid ![0,0,8,0,0,0,0] ![5,0,8,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2368,valid2381⟩
def node2383 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 5 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r265))) (.branch 6 1 (.branch 4 4 .skip (.bad r289)) (.bad r306))) (.bad r307))) (.bad r305)) (.bad r319))) (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 2 .skip (.bad r293))) (.bad r312))) (.bad r311))) (.branch 6 2 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r321))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r297))) (.bad r299))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 3 5 .skip (.branch 5 1 .skip (.bad r315))) (.branch 5 1 (.branch 3 5 .skip (.bad r302)) (.bad r321))) (.bad r323)) (.bad r314)) (.bad r322))) (.bad r313))) (.bad r320)) (.bad r320)) (.bad r310)))
theorem valid2383 : node2383.valid ![0,0,9,0,0,0,0] ![0,0,9,5,4,3,2]=true := by decide +kernel
def node2384 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 6 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r308))) (.branch 4 3 (.branch 6 1 .skip (.bad r306)) (.bad r1465))) (.bad r307))) (.bad r319))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r1465)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r1470))) (.bad r319))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r1465)) (.bad r2932)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r1470))) (.bad r319)))) (.bad r2038)))
theorem valid2384 : node2384.valid ![1,0,9,0,0,0,0] ![5,0,9,0,4,2,2]=true := by decide +kernel
def node2385 : Tree := (.branch 3 2 (.branch 5 1 .skip (.branch 5 2 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r312))) (.branch 4 1 (.branch 6 1 .skip (.bad r309)) (.bad r1466)))) (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r321))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r1468))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 4 .skip (.bad r315))) (.branch 3 4 (.branch 5 1 .skip (.bad r321)) (.bad r1472))) (.bad r323)) (.bad r314)) (.bad r322))))
theorem valid2385 : node2385.valid ![1,0,9,1,0,0,0] ![1,0,9,5,2,2,1]=true := by decide +kernel
def node2386 : Tree := (.branch 3 5 (.branch 0 3 (.branch 3 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r1466))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r309)) (.bad r312))) (.bad r1467))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r1472)))) (.branch 3 3 (.branch 4 1 .skip (.bad r2041)) (.bad r322))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r315)) (.bad r1468)) (.bad r321))) (.bad r2040))) (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1466)) (.bad r2039)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r309)) (.bad r312))) (.bad r1467))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r314)) (.bad r2935))) (.bad r1472))) (.branch 3 3 (.branch 4 1 .skip (.bad r2041)) (.bad r322))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r315)) (.bad r2936))) (.bad r1468)) (.bad r321))) (.bad r2040)))) (.bad r2042))
theorem valid2386 : node2386.valid ![2,0,9,1,0,0,0] ![5,0,9,5,2,2,1]=true := by decide +kernel
def node2387 : Tree := .branch 0 2 node2385 node2386
theorem valid2387 : node2387.valid ![1,0,9,1,0,0,0] ![5,0,9,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2385,valid2386⟩
def node2388 : Tree := (.bad r320)
theorem valid2388 : node2388.valid ![1,0,9,1,3,0,0] ![5,0,9,5,3,2,1]=true := by decide +kernel
def node2389 : Tree := .branch 4 3 node2387 node2388
theorem valid2389 : node2389.valid ![1,0,9,1,0,0,0] ![5,0,9,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2387,valid2388⟩
def node2390 : Tree := (.bad r320)
theorem valid2390 : node2390.valid ![1,0,9,1,4,0,0] ![5,0,9,5,4,2,1]=true := by decide +kernel
def node2391 : Tree := .branch 4 4 node2389 node2390
theorem valid2391 : node2391.valid ![1,0,9,1,0,0,0] ![5,0,9,5,4,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2389,valid2390⟩
def node2392 : Tree := (.bad r1471)
theorem valid2392 : node2392.valid ![1,0,9,1,0,0,2] ![5,0,9,5,4,2,2]=true := by decide +kernel
def node2393 : Tree := .branch 6 2 node2391 node2392
theorem valid2393 : node2393.valid ![1,0,9,1,0,0,0] ![5,0,9,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2391,valid2392⟩
def node2394 : Tree := .branch 3 1 node2384 node2393
theorem valid2394 : node2394.valid ![1,0,9,0,0,0,0] ![5,0,9,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2384,valid2393⟩
def node2395 : Tree := (.bad r1469)
theorem valid2395 : node2395.valid ![1,0,9,0,0,3,0] ![5,0,9,5,4,3,2]=true := by decide +kernel
def node2396 : Tree := .branch 5 3 node2394 node2395
theorem valid2396 : node2396.valid ![1,0,9,0,0,0,0] ![5,0,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2394,valid2395⟩
def node2397 : Tree := .branch 0 1 node2383 node2396
theorem valid2397 : node2397.valid ![0,0,9,0,0,0,0] ![5,0,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2383,valid2396⟩
def node2398 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r325))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r306))) (.bad r308))) (.bad r305)) (.bad r319))) (.branch 5 2 (.branch 4 3 (.branch 3 2 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 .skip (.bad r328))) (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 6 2 .skip (.bad r292)) (.bad r312))) (.bad r325))) (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r330)))) (.branch 3 3 (.branch 4 1 .skip (.bad r328)) (.bad r322))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r315)) (.bad r329)) (.bad r321))) (.bad r313))) (.bad r320)) (.bad r327)))
theorem valid2398 : node2398.valid ![0,0,10,0,0,0,0] ![0,0,10,4,3,3,2]=true := by decide +kernel
def node2399 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r317))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r325))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r1470))) (.bad r319))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r325))) (.bad r328))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r329)) (.bad r1474))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r330)) (.bad r328)) (.bad r321))) (.bad r1473))) (.bad r320)) (.bad r1471)) (.bad r327)))
theorem valid2399 : node2399.valid ![1,0,10,0,0,0,0] ![1,0,10,4,3,2,2]=true := by decide +kernel
def node2400 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r2044)) (.bad r325))) (.bad r319)) (.bad r2043))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)) (.bad r2938)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2044))) (.branch 4 2 (.branch 6 1 .skip (.bad r1470)) (.bad r325))) (.bad r319)) (.bad r2043))))
theorem valid2400 : node2400.valid ![2,0,10,0,0,0,0] ![5,0,10,0,3,2,2]=true := by decide +kernel
def node2401 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r325))) (.bad r328))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r329)) (.bad r1474))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r321)) (.bad r2046))) (.bad r1473))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 0 4 (.branch 3 3 (.branch 4 2 .skip (.bad r1473)) (.bad r2046)) (.bad r2942)))) (.branch 4 1 (.branch 3 3 .skip (.bad r322)) (.bad r328))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 0 4 (.branch 3 2 (.branch 4 2 .skip (.bad r325)) (.bad r321)) (.bad r2940))) (.bad r1474)) (.bad r2045))) (.bad r2521))) (.bad r320)) (.bad r1471)) (.bad r327))
theorem valid2401 : node2401.valid ![2,0,10,1,0,0,0] ![5,0,10,4,3,2,2]=true := by decide +kernel
def node2402 : Tree := .branch 3 1 node2400 node2401
theorem valid2402 : node2402.valid ![2,0,10,0,0,0,0] ![5,0,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2400,valid2401⟩
def node2403 : Tree := .branch 0 2 node2399 node2402
theorem valid2403 : node2403.valid ![1,0,10,0,0,0,0] ![5,0,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2399,valid2402⟩
def node2404 : Tree := (.bad r1469)
theorem valid2404 : node2404.valid ![1,0,10,0,0,3,0] ![5,0,10,4,3,3,2]=true := by decide +kernel
def node2405 : Tree := .branch 5 3 node2403 node2404
theorem valid2405 : node2405.valid ![1,0,10,0,0,0,0] ![5,0,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2403,valid2404⟩
def node2406 : Tree := .branch 0 1 node2398 node2405
theorem valid2406 : node2406.valid ![0,0,10,0,0,0,0] ![5,0,10,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2398,valid2405⟩
def node2407 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r332))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r308))) (.branch 4 2 (.branch 6 1 .skip (.bad r332)) (.bad r325))) (.bad r319)) (.bad r334))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r337)) (.bad r339)))) (.branch 4 1 (.branch 3 3 .skip (.bad r322)) (.bad r328))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r325)) (.bad r321))) (.bad r338)) (.bad r332))) (.bad r320)) (.bad r336)) (.bad r327)))
theorem valid2407 : node2407.valid ![0,0,11,0,0,0,0] ![0,0,11,3,3,2,2]=true := by decide +kernel
def node2408 : Tree := (.branch 6 2 (.branch 4 3 (.branch 2 13 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r334)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r335)) (.bad r332))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r345))) (.branch 3 2 (.branch 6 1 .skip (.bad r332)) (.bad r346))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r343)) (.bad r347))) (.bad r327)) (.bad r344))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 14 (.branch 4 1 (.branch 5 1 (.branch 3 2 .skip (.branch 6 1 .skip (.bad r345))) (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r353))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r347)) (.bad r349)) (.bad r350))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 2 16 .skip (.branch 5 1 .skip (.bad r358))) (.branch 2 15 (.branch 5 1 .skip (.bad r350)) (.bad r359))) (.branch 4 1 (.branch 5 1 .skip (.bad r353)) (.bad r356))) (.bad r357)) (.bad r355))) (.bad r354)) (.bad r348)) (.bad r351))) (.bad r342)) (.bad r341))
theorem valid2408 : node2408.valid ![0,0,12,0,0,0,0] ![0,0,16,3,3,2,2]=true := by decide +kernel
def node2409 : Tree := .branch 2 12 node2407 node2408
theorem valid2409 : node2409.valid ![0,0,11,0,0,0,0] ![0,0,16,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2407,valid2408⟩
def node2410 : Tree := (.branch 2 12 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r332))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r319)) (.bad r332)) (.bad r335))) (.bad r334))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r337)) (.bad r339)))) (.branch 3 2 (.branch 4 1 .skip (.bad r328)) (.bad r1477))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r338)) (.bad r332)) (.bad r1476))) (.bad r336)) (.bad r327))) (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 1 .skip (.bad r344))) (.branch 4 1 (.branch 3 2 .skip (.bad r345)) (.bad r1479))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r325)) (.bad r343))) (.bad r346)) (.bad r332))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 15 .skip (.branch 3 1 .skip (.bad r1483))) (.branch 2 14 (.branch 3 1 .skip (.bad r352)) (.bad r355))) (.branch 2 14 (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r353)) (.bad r1482))) (.branch 3 1 (.branch 5 1 (.branch 6 1 .skip (.bad r349)) (.bad r350)) (.bad r1481))) (.bad r351))) (.bad r1480)) (.bad r341)) (.bad r1478)))
theorem valid2410 : node2410.valid ![1,0,11,0,0,0,0] ![1,0,15,3,2,2,2]=true := by decide +kernel
def node2411 : Tree := (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r334)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r335)) (.bad r332))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 3 .skip (.branch 6 1 .skip (.bad r322))) (.branch 3 2 (.branch 6 1 .skip (.bad r332)) (.bad r2049))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r339)) (.bad r328)) (.bad r1476))) (.bad r327)) (.bad r2048))) (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r334)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r335)) (.bad r332))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1477))) (.branch 0 4 (.branch 3 2 (.branch 6 1 .skip (.bad r332)) (.bad r2049)) (.bad r2946))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r1476)) (.bad r2522))) (.bad r327)) (.bad r2048))))
theorem valid2411 : node2411.valid ![2,0,11,0,0,0,0] ![5,0,11,3,2,2,1]=true := by decide +kernel
def node2412 : Tree := (.branch 5 2 (.branch 3 3 (.branch 0 3 (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r344)) (.bad r347)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1479)) (.bad r2051))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r346)) (.bad r332)) (.bad r2050))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 15 .skip (.branch 6 1 .skip (.bad r355))) (.branch 2 14 (.branch 6 1 .skip (.bad r332)) (.bad r1482))) (.branch 2 14 (.branch 5 1 (.branch 6 1 .skip (.bad r349)) (.bad r350)) (.bad r2053))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r352)) (.bad r353)) (.bad r1481))) (.bad r351)) (.bad r2052))) (.branch 4 2 (.branch 2 13 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r2051))) (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r2524))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r347)) (.bad r1479)) (.bad r2050))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 14 .skip (.bad r1482))) (.branch 2 14 (.branch 5 1 .skip (.bad r350)) (.bad r2053))) (.branch 2 14 (.branch 4 1 (.branch 5 1 .skip (.bad r353)) (.bad r1481)) (.bad r2526))) (.bad r2052)) (.bad r2525))) (.bad r2523))) (.bad r1480)) (.bad r1478))
theorem valid2412 : node2412.valid ![2,0,12,0,0,0,0] ![5,0,15,3,2,2,1]=true := by decide +kernel
def node2413 : Tree := .branch 2 12 node2411 node2412
theorem valid2413 : node2413.valid ![2,0,11,0,0,0,0] ![5,0,15,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2411,valid2412⟩
def node2414 : Tree := (.bad r2047)
theorem valid2414 : node2414.valid ![2,0,11,0,0,0,2] ![5,0,15,3,2,2,2]=true := by decide +kernel
def node2415 : Tree := .branch 6 2 node2413 node2414
theorem valid2415 : node2415.valid ![2,0,11,0,0,0,0] ![5,0,15,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2413,valid2414⟩
def node2416 : Tree := .branch 0 2 node2410 node2415
theorem valid2416 : node2416.valid ![1,0,11,0,0,0,0] ![5,0,15,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2410,valid2415⟩
def node2417 : Tree := (.bad r1484)
theorem valid2417 : node2417.valid ![1,0,16,0,0,0,0] ![5,0,16,3,2,2,2]=true := by decide +kernel
def node2418 : Tree := .branch 2 16 node2416 node2417
theorem valid2418 : node2418.valid ![1,0,11,0,0,0,0] ![5,0,16,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2416,valid2417⟩
def node2419 : Tree := (.bad r1475)
theorem valid2419 : node2419.valid ![1,0,11,0,3,0,0] ![5,0,16,3,3,2,2]=true := by decide +kernel
def node2420 : Tree := .branch 4 3 node2418 node2419
theorem valid2420 : node2420.valid ![1,0,11,0,0,0,0] ![5,0,16,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2418,valid2419⟩
def node2421 : Tree := .branch 0 1 node2409 node2420
theorem valid2421 : node2421.valid ![0,0,11,0,0,0,0] ![5,0,16,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2409,valid2420⟩
def node2422 : Tree := (.bad r340)
theorem valid2422 : node2422.valid ![0,0,11,4,0,0,0] ![5,0,16,4,3,2,2]=true := by decide +kernel
def node2423 : Tree := .branch 3 4 node2421 node2422
theorem valid2423 : node2423.valid ![0,0,11,0,0,0,0] ![5,0,16,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2421,valid2422⟩
def node2424 : Tree := (.bad r333)
theorem valid2424 : node2424.valid ![0,0,11,0,0,3,0] ![5,0,16,4,3,3,2]=true := by decide +kernel
def node2425 : Tree := .branch 5 3 node2423 node2424
theorem valid2425 : node2425.valid ![0,0,11,0,0,0,0] ![5,0,16,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2423,valid2424⟩
def node2426 : Tree := .branch 2 11 node2406 node2425
theorem valid2426 : node2426.valid ![0,0,10,0,0,0,0] ![5,0,16,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2406,valid2425⟩
def node2427 : Tree := (.bad r331)
theorem valid2427 : node2427.valid ![0,0,10,5,0,0,0] ![5,0,16,5,3,3,2]=true := by decide +kernel
def node2428 : Tree := .branch 3 5 node2426 node2427
theorem valid2428 : node2428.valid ![0,0,10,0,0,0,0] ![5,0,16,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2426,valid2427⟩
def node2429 : Tree := (.bad r326)
theorem valid2429 : node2429.valid ![0,0,10,0,4,0,0] ![5,0,16,5,4,3,2]=true := by decide +kernel

end
end Profile60

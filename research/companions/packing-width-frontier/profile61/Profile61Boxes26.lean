import Profile61Boxes25
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2340 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r1092)) (.bad r5627))) (.bad r3920))) (.branch 3 7 (.branch 4 1 .skip (.bad r2773)) (.bad r1312))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r890)) (.bad r1311)) (.bad r4712))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r1093)) (.bad r5628))) (.bad r1091)) (.bad r2772)) (.bad r4711))) (.bad r1090)) (.bad r1310))
theorem valid2340 : node2340.valid ![3,4,1,6,0,0,0,0] ![5,4,1,8,2,2,2,1]=true := by decide +kernel
def node2341 : Tree := .branch 3 6 node2339 node2340
theorem valid2341 : node2341.valid ![3,4,1,5,0,0,0,0] ![5,4,1,8,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2339,valid2340⟩
def node2342 : Tree := (.bad r4710)
theorem valid2342 : node2342.valid ![3,4,1,5,3,0,0,0] ![5,4,1,8,3,2,2,1]=true := by decide +kernel
def node2343 : Tree := .branch 4 3 node2341 node2342
theorem valid2343 : node2343.valid ![3,4,1,5,0,0,0,0] ![5,4,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2341,valid2342⟩
def node2344 : Tree := .branch 0 3 node2338 node2343
theorem valid2344 : node2344.valid ![2,4,1,5,0,0,0,0] ![5,4,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2338,valid2343⟩
def node2345 : Tree := (.bad r3921)
theorem valid2345 : node2345.valid ![2,4,1,9,0,0,0,0] ![5,4,1,9,3,2,2,1]=true := by decide +kernel
def node2346 : Tree := .branch 3 9 node2344 node2345
theorem valid2346 : node2346.valid ![2,4,1,5,0,0,0,0] ![5,4,1,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2344,valid2345⟩
def node2347 : Tree := .branch 0 2 node2337 node2346
theorem valid2347 : node2347.valid ![1,4,1,5,0,0,0,0] ![5,4,1,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2337,valid2346⟩
def node2348 : Tree := (.bad r1087)
theorem valid2348 : node2348.valid ![1,4,1,5,0,3,0,0] ![5,4,1,9,3,3,2,1]=true := by decide +kernel
def node2349 : Tree := .branch 5 3 node2347 node2348
theorem valid2349 : node2349.valid ![1,4,1,5,0,0,0,0] ![5,4,1,9,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2347,valid2348⟩
def node2350 : Tree := (.bad r1308)
theorem valid2350 : node2350.valid ![1,4,1,5,0,0,0,2] ![5,4,1,9,3,3,2,2]=true := by decide +kernel
def node2351 : Tree := .branch 7 2 node2349 node2350
theorem valid2351 : node2351.valid ![1,4,1,5,0,0,0,0] ![5,4,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2349,valid2350⟩
def node2352 : Tree := .branch 3 5 node2336 node2351
theorem valid2352 : node2352.valid ![1,4,1,4,0,0,0,0] ![5,4,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2336,valid2351⟩
def node2353 : Tree := .branch 0 1 node2331 node2352
theorem valid2353 : node2353.valid ![0,4,1,4,0,0,0,0] ![5,4,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2331,valid2352⟩
def node2354 : Tree := (.bad r1307)
theorem valid2354 : node2354.valid ![0,4,1,4,4,0,0,0] ![5,4,1,9,4,3,2,2]=true := by decide +kernel
def node2355 : Tree := .branch 4 4 node2353 node2354
theorem valid2355 : node2355.valid ![0,4,1,4,0,0,0,0] ![5,4,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2353,valid2354⟩
def node2356 : Tree := (.bad r702)
theorem valid2356 : node2356.valid ![0,4,1,4,5,0,0,0] ![5,4,1,9,5,3,2,2]=true := by decide +kernel
def node2357 : Tree := .branch 4 5 node2355 node2356
theorem valid2357 : node2357.valid ![0,4,1,4,0,0,0,0] ![5,4,1,9,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2355,valid2356⟩
def node2358 : Tree := (.bad r1082)
theorem valid2358 : node2358.valid ![0,4,1,4,0,0,3,0] ![5,4,1,9,5,3,3,2]=true := by decide +kernel
def node2359 : Tree := .branch 6 3 node2357 node2358
theorem valid2359 : node2359.valid ![0,4,1,4,0,0,0,0] ![5,4,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2357,valid2358⟩
def node2360 : Tree := .branch 3 4 node2328 node2359
theorem valid2360 : node2360.valid ![0,4,1,3,0,0,0,0] ![5,4,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2328,valid2359⟩
def node2361 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1518))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r1519))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1079))) (.branch 5 2 (.branch 7 1 .skip (.bad r252)) (.bad r1301))) (.bad r132)) (.bad r1078))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r255)) (.bad r1081))) (.bad r1303))) (.bad r253)) (.bad r1302)) (.bad r1520))) (.bad r251)))
theorem valid2361 : node2361.valid ![0,5,1,3,0,0,0,0] ![0,5,1,3,4,3,3,2]=true := by decide +kernel
def node2362 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1299))) (.bad r1518))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1077))) (.bad r1718))) (.bad r1519)) (.bad r1717))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1719))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r252))) (.branch 6 1 (.branch 7 1 .skip (.bad r1079)) (.bad r1301))) (.bad r132)) (.bad r1078))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1680))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1081)) (.bad r1303)) (.bad r1679))) (.bad r253)) (.bad r1302)) (.bad r1520))) (.bad r251)) (.bad r1678)))
theorem valid2362 : node2362.valid ![0,6,1,3,0,0,0,0] ![0,6,1,3,4,3,3,2]=true := by decide +kernel
def node2363 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r250))) (.branch 7 1 (.branch 5 3 .skip (.bad r1077)) (.bad r1896))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1679))) (.branch 5 1 (.branch 6 1 .skip (.bad r1521)) (.bad r1930))) (.bad r1302)) (.bad r1520))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1079)) (.bad r1303))) (.bad r1680)) (.bad r1719))) (.bad r1678)) (.bad r1898)))
theorem valid2363 : node2363.valid ![0,7,1,3,0,0,0,0] ![0,7,1,3,3,3,2,2]=true := by decide +kernel
def node2364 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1896))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r2116))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r2116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1518)) (.bad r1896))) (.bad r1718))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1718))) (.branch 7 1 (.branch 5 2 .skip (.bad r2116)) (.bad r2519))) (.bad r2520))) (.bad r2342))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1930)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2522))) (.bad r2345))) (.bad r2343))) (.branch 4 2 (.branch 5 1 .skip (.bad r2119)) (.bad r2121))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1521)) (.bad r2344))) (.bad r1719)) (.bad r2120))) (.bad r1898)) (.bad r2118))) (.bad r2117))
theorem valid2364 : node2364.valid ![0,8,1,3,0,0,0,0] ![0,10,1,3,3,3,2,2]=true := by decide +kernel
def node2365 : Tree := .branch 1 8 node2363 node2364
theorem valid2365 : node2365.valid ![0,7,1,3,0,0,0,0] ![0,10,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2363,valid2364⟩
def node2366 : Tree := (.bad r1931)
theorem valid2366 : node2366.valid ![0,7,1,3,4,0,0,0] ![0,10,1,3,4,3,2,2]=true := by decide +kernel
def node2367 : Tree := .branch 4 4 node2365 node2366
theorem valid2367 : node2367.valid ![0,7,1,3,0,0,0,0] ![0,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2365,valid2366⟩
def node2368 : Tree := (.bad r1895)
theorem valid2368 : node2368.valid ![0,7,1,3,0,0,3,0] ![0,10,1,3,4,3,3,2]=true := by decide +kernel
def node2369 : Tree := .branch 6 3 node2367 node2368
theorem valid2369 : node2369.valid ![0,7,1,3,0,0,0,0] ![0,10,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2367,valid2368⟩
def node2370 : Tree := .branch 1 7 node2362 node2369
theorem valid2370 : node2370.valid ![0,6,1,3,0,0,0,0] ![0,10,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2362,valid2369⟩
def node2371 : Tree := .branch 1 6 node2361 node2370
theorem valid2371 : node2371.valid ![0,5,1,3,0,0,0,0] ![0,10,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2361,valid2370⟩
def node2372 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1518))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r2940))) (.bad r1519))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r1079))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1081)) (.bad r1303)) (.bad r2846))) (.bad r1302)) (.bad r1520))) (.bad r2845)) (.bad r2941)))
theorem valid2372 : node2372.valid ![1,5,1,3,0,0,0,0] ![1,5,1,3,4,3,2,2]=true := by decide +kernel
def node2373 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1299))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r2940))) (.bad r1519))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r249)) (.bad r5830))) (.bad r1077))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r250)) (.bad r5831))) (.bad r2940))) (.bad r1519))))
theorem valid2373 : node2373.valid ![2,5,1,3,0,0,0,0] ![5,5,1,3,0,3,2,2]=true := by decide +kernel
def node2374 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r1079))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r2847))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1081)) (.bad r1303)) (.bad r2846))) (.bad r1302)) (.bad r1520))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252)) (.bad r5833))) (.bad r1079))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5836))) (.bad r2847))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1303)) (.bad r2846)) (.bad r4775))) (.bad r1302)) (.bad r1520)))) (.bad r2845)) (.bad r2941))
theorem valid2374 : node2374.valid ![2,5,1,3,1,0,0,0] ![5,5,1,3,4,3,2,2]=true := by decide +kernel
def node2375 : Tree := .branch 4 1 node2373 node2374
theorem valid2375 : node2375.valid ![2,5,1,3,0,0,0,0] ![5,5,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2373,valid2374⟩
def node2376 : Tree := .branch 0 2 node2372 node2375
theorem valid2376 : node2376.valid ![1,5,1,3,0,0,0,0] ![5,5,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2372,valid2375⟩
def node2377 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1077))) (.bad r1718))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1079)) (.bad r1719))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1680))) (.branch 4 3 (.branch 7 1 .skip (.bad r1080)) (.bad r1521))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1303)) (.bad r1679)) (.bad r3089))) (.bad r1302)) (.bad r1520))) (.bad r1678)) (.bad r2941)))
theorem valid2377 : node2377.valid ![1,6,1,3,0,0,0,0] ![1,6,1,3,4,3,2,2]=true := by decide +kernel
def node2378 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1718))) (.branch 5 2 (.branch 7 1 .skip (.bad r1896)) (.bad r3210))) (.bad r1519)) (.bad r1717))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1930)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1680)) (.bad r3212))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1301)) (.bad r1679))) (.bad r1521)) (.bad r1719))) (.bad r1678)) (.bad r1898)) (.bad r3211)))
theorem valid2378 : node2378.valid ![1,7,1,3,0,0,0,0] ![1,7,1,3,3,3,2,2]=true := by decide +kernel
def node2379 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1896))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r2116))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r2116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1718)) (.bad r3427))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2521))) (.branch 5 1 (.branch 7 1 .skip (.bad r2519)) (.bad r3505))) (.bad r2520))) (.bad r2342))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2522))) (.bad r2121))) (.branch 4 2 (.branch 7 1 .skip (.bad r1719)) (.bad r3335))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1930)) (.bad r2345))) (.bad r2119)) (.bad r2120))) (.bad r1898)) (.bad r2118)) (.bad r3334))) (.bad r2117))
theorem valid2379 : node2379.valid ![1,8,1,3,0,0,0,0] ![1,10,1,3,3,3,2,2]=true := by decide +kernel
def node2380 : Tree := .branch 1 8 node2378 node2379
theorem valid2380 : node2380.valid ![1,7,1,3,0,0,0,0] ![1,10,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2378,valid2379⟩
def node2381 : Tree := (.bad r1931)
theorem valid2381 : node2381.valid ![1,7,1,3,4,0,0,0] ![1,10,1,3,4,3,2,2]=true := by decide +kernel
def node2382 : Tree := .branch 4 4 node2380 node2381
theorem valid2382 : node2382.valid ![1,7,1,3,0,0,0,0] ![1,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2380,valid2381⟩
def node2383 : Tree := .branch 1 7 node2377 node2382
theorem valid2383 : node2383.valid ![1,6,1,3,0,0,0,0] ![1,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2377,valid2382⟩
def node2384 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r250))) (.branch 7 1 (.branch 5 3 .skip (.bad r1077)) (.bad r2940))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1679))) (.branch 5 1 (.branch 6 1 .skip (.bad r1521)) (.bad r3089))) (.bad r1302)) (.bad r1520))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1079)) (.bad r1303))) (.bad r1680)) (.bad r1719))) (.bad r1678)) (.bad r2941)))
theorem valid2384 : node2384.valid ![2,6,1,3,0,0,0,0] ![2,6,1,3,3,3,2,2]=true := by decide +kernel
def node2385 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1299)) (.bad r1518)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1896))) (.branch 6 1 (.branch 7 1 .skip (.bad r1718)) (.bad r3210))) (.bad r1519)) (.bad r1717))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1717)) (.bad r2116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1518)) (.bad r1896))) (.bad r1718))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1718))) (.branch 7 1 (.branch 5 2 .skip (.bad r2116)) (.bad r3427))) (.bad r4316))) (.bad r4235))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1520)) (.bad r1930)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r3428))) (.bad r4236))) (.bad r3334))) (.branch 4 2 (.branch 5 1 .skip (.bad r3212)) (.bad r4161))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r1521)) (.bad r3335))) (.bad r1719)) (.bad r4160))) (.bad r1898)) (.bad r3211))) (.bad r4159))
theorem valid2385 : node2385.valid ![2,7,1,3,0,0,0,0] ![2,9,1,3,3,3,2,2]=true := by decide +kernel
def node2386 : Tree := .branch 1 7 node2384 node2385
theorem valid2386 : node2386.valid ![2,6,1,3,0,0,0,0] ![2,9,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2384,valid2385⟩
def node2387 : Tree := (.branch 5 1 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r4235)) (.bad r1299))) (.bad r1518))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r1299)) (.bad r7091))) (.bad r1518))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4159)) (.bad r6052))) (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1718))) (.branch 5 2 (.branch 7 1 .skip (.bad r2940)) (.bad r4855))) (.bad r1519)) (.bad r1717)))
theorem valid2387 : node2387.valid ![3,6,1,3,0,0,0,0] ![5,8,1,3,0,3,2,2]=true := by decide +kernel
def node2388 : Tree := (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3334))) (.branch 5 2 (.branch 1 8 .skip (.bad r4236)) (.bad r1520))) (.bad r3089))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 2 .skip (.branch 1 7 (.branch 4 3 .skip (.bad r3089)) (.bad r6229))) (.bad r6054))) .skip)) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r1680)) (.bad r4161)) (.bad r6055))) (.bad r4857))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4160)) (.bad r6053))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1679)) (.bad r4960)) (.bad r6056))) (.bad r1301)) (.bad r1521)) (.bad r1719))) (.bad r1678)) (.bad r2941)) (.bad r4856))
theorem valid2388 : node2388.valid ![3,6,1,3,1,0,0,0] ![5,8,1,3,3,3,2,2]=true := by decide +kernel
def node2389 : Tree := .branch 4 1 node2387 node2388
theorem valid2389 : node2389.valid ![3,6,1,3,0,0,0,0] ![5,8,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2387,valid2388⟩
def node2390 : Tree := .skip
theorem valid2390 : node2390.valid ![3,9,1,3,0,0,0,0] ![5,9,1,3,3,3,2,2]=true := by decide +kernel
def node2391 : Tree := .branch 1 9 node2389 node2390
theorem valid2391 : node2391.valid ![3,6,1,3,0,0,0,0] ![5,9,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2389,valid2390⟩
def node2392 : Tree := .branch 0 3 node2386 node2391
theorem valid2392 : node2392.valid ![2,6,1,3,0,0,0,0] ![5,9,1,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2386,valid2391⟩
def node2393 : Tree := (.bad r4095)
theorem valid2393 : node2393.valid ![2,6,1,3,4,0,0,0] ![5,9,1,3,4,3,2,2]=true := by decide +kernel
def node2394 : Tree := .branch 4 4 node2392 node2393
theorem valid2394 : node2394.valid ![2,6,1,3,0,0,0,0] ![5,9,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2392,valid2393⟩
def node2395 : Tree := .skip
theorem valid2395 : node2395.valid ![2,10,1,3,0,0,0,0] ![5,10,1,3,4,3,2,2]=true := by decide +kernel
def node2396 : Tree := .branch 1 10 node2394 node2395
theorem valid2396 : node2396.valid ![2,6,1,3,0,0,0,0] ![5,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2394,valid2395⟩
def node2397 : Tree := .branch 0 2 node2383 node2396
theorem valid2397 : node2397.valid ![1,6,1,3,0,0,0,0] ![5,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2383,valid2396⟩
def node2398 : Tree := .branch 1 6 node2376 node2397
theorem valid2398 : node2398.valid ![1,5,1,3,0,0,0,0] ![5,10,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2376,valid2397⟩
def node2399 : Tree := (.bad r2939)
theorem valid2399 : node2399.valid ![1,5,1,3,0,0,3,0] ![5,10,1,3,4,3,3,2]=true := by decide +kernel
def node2400 : Tree := .branch 6 3 node2398 node2399
theorem valid2400 : node2400.valid ![1,5,1,3,0,0,0,0] ![5,10,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2398,valid2399⟩
def node2401 : Tree := .branch 0 1 node2371 node2400
theorem valid2401 : node2401.valid ![0,5,1,3,0,0,0,0] ![5,10,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2371,valid2400⟩
def node2402 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r1083)) (.bad r1305))) (.bad r1304))) (.branch 7 2 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1523))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r884))) (.branch 5 1 (.branch 6 1 .skip (.bad r1086)) (.bad r1483))) (.bad r262)) (.bad r1085))) (.branch 4 2 (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r1306)) (.bad r1524))) (.bad r1084)))
theorem valid2402 : node2402.valid ![0,5,1,4,0,0,0,0] ![0,5,1,4,3,2,2,2]=true := by decide +kernel
def node2403 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r886))) (.bad r1526))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1089))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r1485))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r888)) (.bad r1088)) (.bad r1309))) (.bad r1484))) (.branch 5 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1488))) (.branch 4 1 (.branch 7 1 .skip (.bad r890)) (.bad r1311))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r891)) (.bad r1091)) (.bad r1487))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r1275))) (.branch 3 8 (.branch 6 1 .skip (.bad r706)) (.bad r1093))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r893)) (.bad r1274)) (.bad r1527))) (.bad r1092)) (.bad r1312))) (.bad r1273)) (.bad r1310))) (.bad r1308)) (.bad r1525))
theorem valid2403 : node2403.valid ![0,5,1,5,0,0,0,0] ![0,5,1,9,3,2,2,2]=true := by decide +kernel
def node2404 : Tree := .branch 3 5 node2402 node2403
theorem valid2404 : node2404.valid ![0,5,1,4,0,0,0,0] ![0,5,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2402,valid2403⟩
def node2405 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r1083))) (.bad r1305))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1085)) (.bad r1483)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1684)) (.bad r1524))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1086)) (.bad r1306)) (.bad r1523))) (.bad r1683)))
theorem valid2405 : node2405.valid ![0,6,1,4,0,0,0,0] ![0,6,1,4,3,2,2,1]=true := by decide +kernel
def node2406 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1309)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1089)) (.bad r1526))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r886)) (.bad r1088))) (.bad r1485)) (.bad r1687))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r1312))) (.branch 3 7 (.branch 7 1 .skip (.bad r890)) (.bad r1724))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r1091)) (.bad r1487)) (.bad r1725))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1527)) (.bad r1488)) (.bad r1311)) (.bad r1722))) (.bad r1310)) (.bad r1723))) (.bad r1721)) (.bad r1525))
theorem valid2406 : node2406.valid ![0,6,1,5,0,0,0,0] ![0,6,1,8,3,2,2,1]=true := by decide +kernel
def node2407 : Tree := .branch 3 5 node2405 node2406
theorem valid2407 : node2407.valid ![0,6,1,4,0,0,0,0] ![0,6,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2405,valid2406⟩
def node2408 : Tree := (.branch 1 8 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r1083))) (.bad r1305))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r1306)) (.bad r1933))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1684)) (.bad r1523)) (.bad r1934))) (.bad r1683)) (.bad r1932))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2347))) (.branch 5 2 (.branch 1 10 .skip (.bad r2523)) (.bad r1932))) (.bad r1934))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1524)) (.bad r2348))) (.bad r2124))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2346))) (.branch 1 9 (.branch 5 1 .skip (.bad r1523)) (.bad r2349))) (.bad r1682)) (.bad r1933)) (.bad r2122))) (.bad r2125)) (.bad r2123)))
theorem valid2408 : node2408.valid ![0,7,1,4,0,0,0,0] ![0,10,1,4,3,2,2,1]=true := by decide +kernel
def node2409 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1937))) (.branch 4 1 (.branch 7 1 .skip (.bad r1687)) (.bad r1938))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1309)) (.bad r1526)) (.bad r1935))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1724))) (.branch 3 7 (.branch 6 1 .skip (.bad r1487)) (.bad r1725))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r1311)) (.bad r1722)) (.bad r1940))) (.bad r1723)) (.bad r1939))) (.branch 4 2 (.branch 3 8 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.branch 3 7 .skip (.bad r2352))) (.branch 1 9 (.branch 3 6 .skip (.bad r1939)) (.bad r2350))) (.branch 3 6 (.branch 7 1 (.branch 1 10 .skip (.bad r2525)) (.bad r1687)) (.bad r2128))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1935)) (.bad r2129))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 1 9 (.branch 3 7 .skip (.bad r1940)) (.bad r2351))) (.bad r1937)) (.bad r1938)) (.bad r2126))) (.bad r2130)) (.bad r2127))) (.bad r1721)) (.bad r1525)) (.bad r1936))
theorem valid2409 : node2409.valid ![0,7,1,5,0,0,0,0] ![0,10,1,8,3,2,2,1]=true := by decide +kernel
def node2410 : Tree := .branch 3 5 node2408 node2409
theorem valid2410 : node2410.valid ![0,7,1,4,0,0,0,0] ![0,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2408,valid2409⟩
def node2411 : Tree := .branch 1 7 node2407 node2410
theorem valid2411 : node2411.valid ![0,6,1,4,0,0,0,0] ![0,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2407,valid2410⟩
def node2412 : Tree := (.bad r1726)
theorem valid2412 : node2412.valid ![0,6,1,9,0,0,0,0] ![0,10,1,9,3,2,2,1]=true := by decide +kernel
def node2413 : Tree := .branch 3 9 node2411 node2412
theorem valid2413 : node2413.valid ![0,6,1,4,0,0,0,0] ![0,10,1,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2411,valid2412⟩
def node2414 : Tree := (.bad r1720)
theorem valid2414 : node2414.valid ![0,6,1,4,0,0,0,2] ![0,10,1,9,3,2,2,2]=true := by decide +kernel
def node2415 : Tree := .branch 7 2 node2413 node2414
theorem valid2415 : node2415.valid ![0,6,1,4,0,0,0,0] ![0,10,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2413,valid2414⟩
def node2416 : Tree := .branch 1 6 node2404 node2415
theorem valid2416 : node2416.valid ![0,5,1,4,0,0,0,0] ![0,10,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2404,valid2415⟩
def node2417 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r1083)) (.bad r1305))) (.bad r1304))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1085)) (.bad r1483)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2850)) (.bad r1524))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1086)) (.bad r1306)) (.bad r1523))) (.bad r1084)) (.bad r2849)))
theorem valid2417 : node2417.valid ![1,5,1,4,0,0,0,0] ![1,5,1,4,3,2,2,2]=true := by decide +kernel
def node2418 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1309)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1089)) (.bad r1526))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r886)) (.bad r1088))) (.bad r1485)) (.bad r2851))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1092)) (.bad r1527)))) (.branch 3 7 (.branch 4 1 .skip (.bad r1488)) (.bad r1312))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r890)) (.bad r1311)) (.bad r2944))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1093)) (.bad r1091)) (.bad r1487)) (.bad r2943))) (.bad r1310))) (.bad r2942)) (.bad r1308)) (.bad r1525))
theorem valid2418 : node2418.valid ![1,5,1,5,0,0,0,0] ![1,5,1,8,3,2,2,2]=true := by decide +kernel
def node2419 : Tree := .branch 3 5 node2417 node2418
theorem valid2419 : node2419.valid ![1,5,1,4,0,0,0,0] ![1,5,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2417,valid2418⟩
def node2420 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1083))) (.branch 6 1 (.branch 7 1 .skip (.bad r1305)) (.bad r2848))) (.bad r259)) (.bad r1304))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1085)) (.bad r1483)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2850)) (.bad r1524))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1086)) (.bad r1306)) (.bad r1523))) (.bad r1084)) (.bad r2849)))
theorem valid2420 : node2420.valid ![2,5,1,4,0,0,0,0] ![2,5,1,4,3,2,2,2]=true := by decide +kernel
def node2421 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1083))) (.branch 6 1 (.branch 7 1 .skip (.bad r1305)) (.bad r2848))) (.bad r259)) (.bad r1304))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r2848)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1305)) (.bad r5838))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2848))) (.bad r7004))) (.bad r7003))) (.bad r5837))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r1306)) (.bad r4777))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1483)) (.bad r5839))) (.bad r2850)) (.bad r1523))) (.bad r1084)) (.bad r2849)) (.bad r4776)))
theorem valid2421 : node2421.valid ![3,5,1,4,0,0,0,0] ![5,5,1,4,3,2,2,2]=true := by decide +kernel
def node2422 : Tree := .branch 0 3 node2420 node2421
theorem valid2422 : node2422.valid ![2,5,1,4,0,0,0,0] ![5,5,1,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2420,valid2421⟩
def node2423 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1309)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1089)) (.bad r1526))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r886)) (.bad r1088))) (.bad r1485)) (.bad r2851))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r1312))) (.branch 3 7 (.branch 7 1 .skip (.bad r890)) (.bad r2944))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r1091)) (.bad r1487)) (.bad r4036))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1527)) (.bad r1488)) (.bad r1311)) (.bad r2943))) (.bad r1310)) (.bad r4035)))
theorem valid2423 : node2423.valid ![2,5,1,5,0,0,0,0] ![2,5,1,8,2,2,1,1]=true := by decide +kernel
def node2424 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r1484)) (.bad r5841))) (.bad r1309))) (.branch 4 1 (.branch 5 1 .skip (.bad r1526)) (.bad r4779))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1485)) (.bad r5842))) (.bad r2851)) (.bad r4778))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 8 .skip (.bad r5846))) (.branch 0 4 (.branch 3 7 .skip (.bad r1312)) (.bad r5844))) (.branch 0 4 (.branch 3 7 (.branch 7 1 .skip (.bad r890)) (.bad r2944)) (.bad r5845))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r1091)) (.bad r1487)) (.bad r4036))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1488)) (.bad r1311)) (.bad r2943)) (.bad r4780))) (.bad r1310)) (.bad r4035)))
theorem valid2424 : node2424.valid ![3,5,1,5,0,0,0,0] ![5,5,1,8,2,2,1,1]=true := by decide +kernel
def node2425 : Tree := .branch 0 3 node2423 node2424
theorem valid2425 : node2425.valid ![2,5,1,5,0,0,0,0] ![5,5,1,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2423,valid2424⟩
def node2426 : Tree := (.bad r2942)
theorem valid2426 : node2426.valid ![2,5,1,5,3,0,0,0] ![5,5,1,8,3,2,1,1]=true := by decide +kernel
def node2427 : Tree := .branch 4 3 node2425 node2426
theorem valid2427 : node2427.valid ![2,5,1,5,0,0,0,0] ![5,5,1,8,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2425,valid2426⟩
def node2428 : Tree := (.bad r1308)
theorem valid2428 : node2428.valid ![2,5,1,5,0,0,0,2] ![5,5,1,8,3,2,1,2]=true := by decide +kernel
def node2429 : Tree := .branch 7 2 node2427 node2428
theorem valid2429 : node2429.valid ![2,5,1,5,0,0,0,0] ![5,5,1,8,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2427,valid2428⟩

end
end Profile61

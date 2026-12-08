import Profile61Boxes16
import Profile61Boxes19
import Profile61Boxes20
import Profile61Boxes21
import Profile61Boxes23
import Profile61Boxes24
import Profile61Boxes25
import Profile61Boxes26
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows31
import Profile61Rows32
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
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
def node2430 : Tree := (.bad r1525)
theorem valid2430 : node2430.valid ![2,5,1,5,0,0,2,0] ![5,5,1,8,3,2,2,2]=true := by decide +kernel
def node2431 : Tree := .branch 6 2 node2429 node2430
theorem valid2431 : node2431.valid ![2,5,1,5,0,0,0,0] ![5,5,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2429,valid2430⟩
def node2432 : Tree := .branch 3 5 node2422 node2431
theorem valid2432 : node2432.valid ![2,5,1,4,0,0,0,0] ![5,5,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2422,valid2431⟩
def node2433 : Tree := .branch 0 2 node2419 node2432
theorem valid2433 : node2433.valid ![1,5,1,4,0,0,0,0] ![5,5,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2419,valid2432⟩
def node2434 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r1083))) (.bad r1305))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r1306)) (.bad r3091))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1483)) (.bad r1684)) (.bad r1523))) (.bad r1683)) (.bad r3090))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1484)) (.bad r1309)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1526)) (.bad r3093))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1485)) (.bad r1687)) (.bad r3092))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r1312))) (.branch 3 7 (.branch 7 1 .skip (.bad r890)) (.bad r1724))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r1091)) (.bad r1487)) (.bad r1725))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1488)) (.bad r1311)) (.bad r1722)) (.bad r3094))) (.bad r1310)) (.bad r1723))) (.bad r1721)) (.bad r1525)))
theorem valid2434 : node2434.valid ![1,6,1,4,0,0,0,0] ![1,6,1,8,3,2,2,1]=true := by decide +kernel
def node2435 : Tree := (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1523))) (.branch 5 1 (.branch 6 1 .skip (.bad r1933)) (.bad r1934))) (.bad r1683)) (.bad r1932))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1305)) (.bad r1684))) (.bad r1524)) (.bad r3213))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1723)) (.bad r1940)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1937)) (.bad r1939))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r1687)) (.bad r1938)) (.bad r3216))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1725)) (.bad r1526)) (.bad r1935)) (.bad r3215))) (.bad r1525)) (.bad r1936)))
theorem valid2435 : node2435.valid ![1,7,1,4,0,0,0,0] ![1,7,1,7,2,2,2,1]=true := by decide +kernel
def node2436 : Tree := (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1932)) (.bad r1934)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2524))) (.bad r3429))) (.bad r2347))) (.branch 4 1 (.branch 5 1 .skip (.bad r2124)) (.bad r3337))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1933)) (.bad r2349))) (.bad r2122)) (.bad r3336))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 1 9 .skip (.bad r2352))) (.branch 1 9 (.branch 3 6 .skip (.bad r1939)) (.bad r2350))) (.branch 1 9 (.branch 3 6 (.branch 7 1 .skip (.bad r1687)) (.bad r2128)) (.bad r3430))) (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.bad r2526)) (.bad r1526)) (.bad r1935)) (.bad r2129))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1937)) (.bad r1938)) (.bad r2126)) (.bad r3338))) (.bad r1936)) (.bad r2127))) (.bad r2123))
theorem valid2436 : node2436.valid ![1,8,1,4,0,0,0,0] ![1,10,1,7,2,2,2,1]=true := by decide +kernel
def node2437 : Tree := .branch 1 8 node2435 node2436
theorem valid2437 : node2437.valid ![1,7,1,4,0,0,0,0] ![1,10,1,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2435,valid2436⟩
def node2438 : Tree := (.bad r3217)
theorem valid2438 : node2438.valid ![1,7,1,8,0,0,0,0] ![1,10,1,8,2,2,2,1]=true := by decide +kernel
def node2439 : Tree := .branch 3 8 node2437 node2438
theorem valid2439 : node2439.valid ![1,7,1,4,0,0,0,0] ![1,10,1,8,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2437,valid2438⟩
def node2440 : Tree := (.bad r3214)
theorem valid2440 : node2440.valid ![1,7,1,4,3,0,0,0] ![1,10,1,8,3,2,2,1]=true := by decide +kernel
def node2441 : Tree := .branch 4 3 node2439 node2440
theorem valid2441 : node2441.valid ![1,7,1,4,0,0,0,0] ![1,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2439,valid2440⟩
def node2442 : Tree := .branch 1 7 node2434 node2441
theorem valid2442 : node2442.valid ![1,6,1,4,0,0,0,0] ![1,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2434,valid2441⟩
def node2443 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r1083))) (.bad r1305))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r1306)) (.bad r3091))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1684)) (.bad r1523)) (.bad r4096))) (.bad r1683)) (.bad r3090))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1723)) (.bad r3094)))) (.branch 3 6 (.branch 4 1 .skip (.bad r3093)) (.bad r4099))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1724)) (.bad r1687)) (.bad r4098))) (.branch 6 1 (.branch 7 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1309)) (.bad r1722))) (.bad r1725)) (.bad r1526)) (.bad r3092))) (.bad r1721)) (.bad r1525)) (.bad r4097)))
theorem valid2443 : node2443.valid ![2,6,1,4,0,0,0,0] ![2,6,1,7,3,2,2,1]=true := by decide +kernel
def node2444 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r2347))) (.branch 5 2 (.branch 1 9 .skip (.bad r3429)) (.bad r1932))) (.bad r1934))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1524)) (.bad r3337))) (.bad r4163))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3336))) (.branch 1 8 (.branch 5 1 .skip (.bad r1523)) (.bad r4238))) (.bad r1682)) (.bad r1933)) (.bad r3213))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 .skip (.branch 3 7 .skip (.bad r2352))) (.branch 1 8 (.branch 3 6 .skip (.bad r1939)) (.bad r4239))) (.branch 3 6 (.branch 7 1 (.branch 1 9 .skip (.bad r3430)) (.bad r1687)) (.bad r3216))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1935)) (.bad r4165))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 1 8 (.branch 3 7 .skip (.bad r1940)) (.bad r3338))) (.bad r1937)) (.bad r1938)) (.bad r3215))) (.bad r1936)) (.bad r4164))) (.bad r3214)) (.bad r4162))
theorem valid2444 : node2444.valid ![2,7,1,4,0,0,0,0] ![2,9,1,7,3,2,2,1]=true := by decide +kernel
def node2445 : Tree := .branch 1 7 node2443 node2444
theorem valid2445 : node2445.valid ![2,6,1,4,0,0,0,0] ![2,9,1,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2443,valid2444⟩
def node2446 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1304)) (.bad r1682)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1523))) (.branch 5 1 (.branch 6 1 .skip (.bad r3091)) (.bad r4096))) (.bad r1683)) (.bad r3090))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1932)) (.bad r1934)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1933)) (.bad r4961))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r4238))) (.branch 4 1 (.branch 6 1 .skip (.bad r3336)) (.bad r5059))) (.bad r4237))) (.bad r4162))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r3090)) (.bad r4096)))) (.branch 5 1 (.branch 4 2 .skip (.bad r3091)) (.bad r6059))) (.branch 5 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r1933))) (.branch 6 1 (.branch 4 2 .skip (.bad r1934)) (.bad r4961))) (.bad r6230))) (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r3090)) (.bad r4096)))) (.branch 5 1 (.branch 4 2 .skip (.bad r3091)) (.bad r6059))) .skip)) (.bad r6057)) .skip))
theorem valid2446 : node2446.valid ![3,6,1,4,0,0,0,0] ![5,8,1,4,2,2,2,0]=true := by decide +kernel
def node2447 : Tree := (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4163)) (.bad r6058))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1684)) (.bad r4962)) (.bad r6060))) (.bad r1305)) (.bad r1524)) (.bad r4858))
theorem valid2447 : node2447.valid ![3,6,1,4,0,0,0,1] ![5,8,1,4,2,2,2,1]=true := by decide +kernel
def node2448 : Tree := .branch 7 1 node2446 node2447
theorem valid2448 : node2448.valid ![3,6,1,4,0,0,0,0] ![5,8,1,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2446,valid2447⟩
def node2449 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1723)) (.bad r3094)))) (.branch 4 2 (.branch 3 6 .skip (.branch 4 1 (.branch 1 8 .skip (.branch 3 7 .skip (.bad r4240))) (.bad r4963))) (.bad r4164))) (.branch 1 8 (.branch 4 2 (.branch 3 6 .skip (.branch 0 5 (.branch 4 1 .skip (.branch 1 7 (.branch 3 7 .skip (.bad r3094)) (.bad r4963))) (.branch 1 7 (.branch 4 1 .skip (.bad r7092)) .skip))) (.bad r6061)) .skip)) (.branch 3 6 (.branch 4 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4239)) (.bad r6232))) (.bad r3093)) (.bad r4099))) (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 1 8 .skip (.bad r5060)) (.bad r1687)) (.bad r4098)) (.bad r4861))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 (.branch 3 6 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4165)) (.bad r6062))) (.bad r1725)) (.bad r1526)) (.bad r3092)) (.bad r4860))) (.bad r1525)) (.bad r4097))
theorem valid2449 : node2449.valid ![3,6,1,5,0,0,0,0] ![5,8,1,7,2,2,2,1]=true := by decide +kernel
def node2450 : Tree := .branch 3 5 node2448 node2449
theorem valid2450 : node2450.valid ![3,6,1,4,0,0,0,0] ![5,8,1,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2448,valid2449⟩
def node2451 : Tree := (.bad r4859)
theorem valid2451 : node2451.valid ![3,6,1,4,3,0,0,0] ![5,8,1,7,3,2,2,1]=true := by decide +kernel
def node2452 : Tree := .branch 4 3 node2450 node2451
theorem valid2452 : node2452.valid ![3,6,1,4,0,0,0,0] ![5,8,1,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2450,valid2451⟩
def node2453 : Tree := .skip
theorem valid2453 : node2453.valid ![3,9,1,4,0,0,0,0] ![5,9,1,7,3,2,2,1]=true := by decide +kernel
def node2454 : Tree := .branch 1 9 node2452 node2453
theorem valid2454 : node2454.valid ![3,6,1,4,0,0,0,0] ![5,9,1,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2452,valid2453⟩
def node2455 : Tree := .branch 0 3 node2445 node2454
theorem valid2455 : node2455.valid ![2,6,1,4,0,0,0,0] ![5,9,1,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2445,valid2454⟩
def node2456 : Tree := (.bad r4100)
theorem valid2456 : node2456.valid ![2,6,1,8,0,0,0,0] ![5,9,1,8,3,2,2,1]=true := by decide +kernel
def node2457 : Tree := .branch 3 8 node2455 node2456
theorem valid2457 : node2457.valid ![2,6,1,4,0,0,0,0] ![5,9,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2455,valid2456⟩
def node2458 : Tree := .skip
theorem valid2458 : node2458.valid ![2,10,1,4,0,0,0,0] ![5,10,1,8,3,2,2,1]=true := by decide +kernel
def node2459 : Tree := .branch 1 10 node2457 node2458
theorem valid2459 : node2459.valid ![2,6,1,4,0,0,0,0] ![5,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2457,valid2458⟩
def node2460 : Tree := .branch 0 2 node2442 node2459
theorem valid2460 : node2460.valid ![1,6,1,4,0,0,0,0] ![5,10,1,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2442,valid2459⟩
def node2461 : Tree := (.bad r1720)
theorem valid2461 : node2461.valid ![1,6,1,4,0,0,0,2] ![5,10,1,8,3,2,2,2]=true := by decide +kernel
def node2462 : Tree := .branch 7 2 node2460 node2461
theorem valid2462 : node2462.valid ![1,6,1,4,0,0,0,0] ![5,10,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2460,valid2461⟩
def node2463 : Tree := .branch 1 6 node2433 node2462
theorem valid2463 : node2463.valid ![1,5,1,4,0,0,0,0] ![5,10,1,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2433,valid2462⟩
def node2464 : Tree := (.bad r2945)
theorem valid2464 : node2464.valid ![1,5,1,9,0,0,0,0] ![5,10,1,9,3,2,2,2]=true := by decide +kernel
def node2465 : Tree := .branch 3 9 node2463 node2464
theorem valid2465 : node2465.valid ![1,5,1,4,0,0,0,0] ![5,10,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2463,valid2464⟩
def node2466 : Tree := .branch 0 1 node2416 node2465
theorem valid2466 : node2466.valid ![0,5,1,4,0,0,0,0] ![5,10,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2416,valid2465⟩
def node2467 : Tree := (.bad r1307)
theorem valid2467 : node2467.valid ![0,5,1,4,4,0,0,0] ![5,10,1,9,4,2,2,2]=true := by decide +kernel
def node2468 : Tree := .branch 4 4 node2466 node2467
theorem valid2468 : node2468.valid ![0,5,1,4,0,0,0,0] ![5,10,1,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2466,valid2467⟩
def node2469 : Tree := (.bad r1082)
theorem valid2469 : node2469.valid ![0,5,1,4,0,0,3,0] ![5,10,1,9,4,2,3,2]=true := by decide +kernel
def node2470 : Tree := .branch 6 3 node2468 node2469
theorem valid2470 : node2470.valid ![0,5,1,4,0,0,0,0] ![5,10,1,9,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2468,valid2469⟩
def node2471 : Tree := (.bad r1522)
theorem valid2471 : node2471.valid ![0,5,1,4,0,3,0,0] ![5,10,1,9,4,3,3,2]=true := by decide +kernel
def node2472 : Tree := .branch 5 3 node2470 node2471
theorem valid2472 : node2472.valid ![0,5,1,4,0,0,0,0] ![5,10,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2470,valid2471⟩
def node2473 : Tree := .branch 3 4 node2401 node2472
theorem valid2473 : node2473.valid ![0,5,1,3,0,0,0,0] ![5,10,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2401,valid2472⟩
def node2474 : Tree := (.bad r1479)
theorem valid2474 : node2474.valid ![0,5,1,3,5,0,0,0] ![5,10,1,9,5,3,3,2]=true := by decide +kernel
def node2475 : Tree := .branch 4 5 node2473 node2474
theorem valid2475 : node2475.valid ![0,5,1,3,0,0,0,0] ![5,10,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2473,valid2474⟩
def node2476 : Tree := .branch 1 5 node2360 node2475
theorem valid2476 : node2476.valid ![0,4,1,3,0,0,0,0] ![5,10,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2360,valid2475⟩
def node2477 : Tree := (.bad r1300)
theorem valid2477 : node2477.valid ![0,4,1,3,0,4,0,0] ![5,10,1,9,5,4,3,2]=true := by decide +kernel
def node2478 : Tree := .branch 5 4 node2476 node2477
theorem valid2478 : node2478.valid ![0,4,1,3,0,0,0,0] ![5,10,1,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2476,valid2477⟩
def node2479 : Tree := (.bad r248)
theorem valid2479 : node2479.valid ![0,4,1,3,0,0,0,3] ![5,10,1,9,5,4,3,3]=true := by decide +kernel
def node2480 : Tree := .branch 7 3 node2478 node2479
theorem valid2480 : node2480.valid ![0,4,1,3,0,0,0,0] ![5,10,1,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2478,valid2479⟩
def node2481 : Tree := .branch 3 3 node2313 node2480
theorem valid2481 : node2481.valid ![0,4,1,2,0,0,0,0] ![5,10,1,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2313,valid2480⟩
def node2482 : Tree := .branch 1 4 node2210 node2481
theorem valid2482 : node2482.valid ![0,3,1,2,0,0,0,0] ![5,10,1,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2210,valid2481⟩
def node2483 : Tree := (.bad r1076)
theorem valid2483 : node2483.valid ![0,3,1,2,6,0,0,0] ![5,10,1,9,6,4,3,3]=true := by decide +kernel
def node2484 : Tree := .branch 4 6 node2482 node2483
theorem valid2484 : node2484.valid ![0,3,1,2,0,0,0,0] ![5,10,1,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2482,valid2483⟩
def node2485 : Tree := (.bad r240)
theorem valid2485 : node2485.valid ![0,3,1,2,0,5,0,0] ![5,10,1,9,6,5,3,3]=true := by decide +kernel
def node2486 : Tree := .branch 5 5 node2484 node2485
theorem valid2486 : node2486.valid ![0,3,1,2,0,0,0,0] ![5,10,1,9,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2484,valid2485⟩
def node2487 : Tree := (.bad r237)
theorem valid2487 : node2487.valid ![0,3,1,2,0,0,4,0] ![5,10,1,9,6,5,4,3]=true := by decide +kernel
def node2488 : Tree := .branch 6 4 node2486 node2487
theorem valid2488 : node2488.valid ![0,3,1,2,0,0,0,0] ![5,10,1,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2486,valid2487⟩
def node2489 : Tree := .branch 3 2 node2127 node2488
theorem valid2489 : node2489.valid ![0,3,1,1,0,0,0,0] ![5,10,1,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2127,valid2488⟩
def node2490 : Tree := .branch 1 3 node1966 node2489
theorem valid2490 : node2490.valid ![0,2,1,1,0,0,0,0] ![5,10,1,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1966,valid2489⟩
def node2491 : Tree := (.bad r895)
theorem valid2491 : node2491.valid ![0,2,1,10,0,0,0,0] ![5,10,1,10,6,5,4,3]=true := by decide +kernel
def node2492 : Tree := .branch 3 10 node2490 node2491
theorem valid2492 : node2492.valid ![0,2,1,1,0,0,0,0] ![5,10,1,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2490,valid2491⟩
def node2493 : Tree := (.bad r879)
theorem valid2493 : node2493.valid ![0,2,1,1,7,0,0,0] ![5,10,1,10,7,5,4,3]=true := by decide +kernel
def node2494 : Tree := .branch 4 7 node2492 node2493
theorem valid2494 : node2494.valid ![0,2,1,1,0,0,0,0] ![5,10,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2492,valid2493⟩
def node2495 : Tree := .branch 1 2 node1851 node2494
theorem valid2495 : node2495.valid ![0,1,1,1,0,0,0,0] ![5,10,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1851,valid2494⟩
def node2496 : Tree := .branch 3 1 node1742 node2495
theorem valid2496 : node2496.valid ![0,1,1,0,0,0,0,0] ![5,10,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1742,valid2495⟩
def node2497 : Tree := .branch 1 1 node1495 node2496
theorem valid2497 : node2497.valid ![0,0,1,0,0,0,0,0] ![5,10,1,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1495,valid2496⟩
def node2498 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r7))) (.branch 6 3 (.branch 7 3 (.branch 5 3 .skip (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r209))) (.bad r10)) (.bad r287))) (.bad r207)))
theorem valid2498 : node2498.valid ![0,0,2,0,0,0,0,0] ![0,0,2,0,0,5,4,3]=true := by decide +kernel
def node2499 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 .skip (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r209))) (.bad r10)) (.bad r287))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.bad r209))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r288))) (.bad r209)))) (.bad r10)) (.bad r287)))) (.bad r207)))
theorem valid2499 : node2499.valid ![1,0,2,0,0,0,0,0] ![5,0,2,0,0,5,4,3]=true := by decide +kernel
def node2500 : Tree := .branch 0 1 node2498 node2499
theorem valid2500 : node2500.valid ![0,0,2,0,0,0,0,0] ![5,0,2,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2498,valid2499⟩
def node2501 : Tree := (.branch 0 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r211))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24))) (.branch 0 2 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r22))) (.branch 7 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.bad r24))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r27)) (.bad r30))) (.bad r213))) (.bad r291))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r26)) (.bad r30))) (.bad r213))) (.bad r291)))) (.bad r24)))))
theorem valid2501 : node2501.valid ![0,0,2,0,1,0,0,0] ![5,0,2,0,1,4,3,3]=true := by decide +kernel
def node2502 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r299))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid2502 : node2502.valid ![0,0,2,0,2,0,0,0] ![0,0,2,0,7,4,3,2]=true := by decide +kernel
def node2503 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r216)) (.bad r294))) (.bad r38)) (.bad r215)))) (.bad r37))))
theorem valid2503 : node2503.valid ![1,0,2,0,2,0,0,0] ![5,0,2,0,2,4,3,2]=true := by decide +kernel
def node2504 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r222))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.bad r220)) (.bad r219)))
theorem valid2504 : node2504.valid ![1,0,2,0,3,0,0,0] ![1,0,2,0,7,3,2,2]=true := by decide +kernel
def node2505 : Tree := (.branch 4 4 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r48))) (.bad r296))) (.bad r45)) (.bad r295)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r54)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r222)) (.bad r299))) (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r297))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r298)))) (.bad r220)) (.bad r219)))
theorem valid2505 : node2505.valid ![2,0,2,0,3,0,0,0] ![5,0,2,0,7,3,2,2]=true := by decide +kernel
def node2506 : Tree := .branch 0 2 node2504 node2505
theorem valid2506 : node2506.valid ![1,0,2,0,3,0,0,0] ![5,0,2,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2504,valid2505⟩
def node2507 : Tree := (.bad r49)
theorem valid2507 : node2507.valid ![1,0,2,0,3,4,0,0] ![5,0,2,0,7,4,2,2]=true := by decide +kernel
def node2508 : Tree := .branch 5 4 node2506 node2507
theorem valid2508 : node2508.valid ![1,0,2,0,3,0,0,0] ![5,0,2,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2506,valid2507⟩
def node2509 : Tree := (.bad r217)
theorem valid2509 : node2509.valid ![1,0,2,0,3,0,3,0] ![5,0,2,0,7,4,3,2]=true := by decide +kernel
def node2510 : Tree := .branch 6 3 node2508 node2509
theorem valid2510 : node2510.valid ![1,0,2,0,3,0,0,0] ![5,0,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2508,valid2509⟩
def node2511 : Tree := .branch 4 3 node2503 node2510
theorem valid2511 : node2511.valid ![1,0,2,0,2,0,0,0] ![5,0,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2503,valid2510⟩
def node2512 : Tree := .branch 0 1 node2502 node2511
theorem valid2512 : node2512.valid ![0,0,2,0,2,0,0,0] ![5,0,2,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2502,valid2511⟩
def node2513 : Tree := (.bad r214)
theorem valid2513 : node2513.valid ![0,0,2,0,2,0,0,3] ![5,0,2,0,7,4,3,3]=true := by decide +kernel
def node2514 : Tree := .branch 7 3 node2512 node2513
theorem valid2514 : node2514.valid ![0,0,2,0,2,0,0,0] ![5,0,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2512,valid2513⟩
def node2515 : Tree := .branch 4 2 node2501 node2514
theorem valid2515 : node2515.valid ![0,0,2,0,1,0,0,0] ![5,0,2,0,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2501,valid2514⟩
def node2516 : Tree := (.bad r292)
theorem valid2516 : node2516.valid ![0,0,2,0,1,5,0,0] ![5,0,2,0,7,5,3,3]=true := by decide +kernel
def node2517 : Tree := .branch 5 5 node2515 node2516
theorem valid2517 : node2517.valid ![0,0,2,0,1,0,0,0] ![5,0,2,0,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2515,valid2516⟩
def node2518 : Tree := (.bad r289)
theorem valid2518 : node2518.valid ![0,0,2,0,1,0,4,0] ![5,0,2,0,7,5,4,3]=true := by decide +kernel
def node2519 : Tree := .branch 6 4 node2517 node2518
theorem valid2519 : node2519.valid ![0,0,2,0,1,0,0,0] ![5,0,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2517,valid2518⟩

end
end Profile61

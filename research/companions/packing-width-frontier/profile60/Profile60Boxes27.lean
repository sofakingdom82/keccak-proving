import Profile60Boxes26
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows16
import Profile60Rows18
import Profile60Rows2
import Profile60Rows20
import Profile60Rows3
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2430 : Tree := .branch 4 4 node2428 node2429
theorem valid2430 : node2430.valid ![0,0,10,0,0,0,0] ![5,0,16,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2428,valid2429⟩
def node2431 : Tree := .branch 2 10 node2397 node2430
theorem valid2431 : node2431.valid ![0,0,9,0,0,0,0] ![5,0,16,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2397,valid2430⟩
def node2432 : Tree := (.bad r324)
theorem valid2432 : node2432.valid ![0,0,9,6,0,0,0] ![5,0,16,6,4,3,2]=true := by decide +kernel
def node2433 : Tree := .branch 3 6 node2431 node2432
theorem valid2433 : node2433.valid ![0,0,9,0,0,0,0] ![5,0,16,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2431,valid2432⟩
def node2434 : Tree := .branch 2 9 node2382 node2433
theorem valid2434 : node2434.valid ![0,0,8,0,0,0,0] ![5,0,16,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2382,valid2433⟩
def node2435 : Tree := (.bad r304)
theorem valid2435 : node2435.valid ![0,0,8,0,0,0,3] ![5,0,16,6,4,3,3]=true := by decide +kernel
def node2436 : Tree := .branch 6 3 node2434 node2435
theorem valid2436 : node2436.valid ![0,0,8,0,0,0,0] ![5,0,16,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2434,valid2435⟩
def node2437 : Tree := .branch 2 8 node2365 node2436
theorem valid2437 : node2437.valid ![0,0,7,0,0,0,0] ![5,0,16,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2365,valid2436⟩
def node2438 : Tree := (.bad r290)
theorem valid2438 : node2438.valid ![0,0,7,0,5,0,0] ![5,0,16,6,5,3,3]=true := by decide +kernel
def node2439 : Tree := .branch 4 5 node2437 node2438
theorem valid2439 : node2439.valid ![0,0,7,0,0,0,0] ![5,0,16,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2437,valid2438⟩
def node2440 : Tree := (.bad r285)
theorem valid2440 : node2440.valid ![0,0,7,0,0,4,0] ![5,0,16,6,5,4,3]=true := by decide +kernel
def node2441 : Tree := .branch 5 4 node2439 node2440
theorem valid2441 : node2441.valid ![0,0,7,0,0,0,0] ![5,0,16,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2439,valid2440⟩
def node2442 : Tree := .branch 2 7 node2346 node2441
theorem valid2442 : node2442.valid ![0,0,6,0,0,0,0] ![5,0,16,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2346,valid2441⟩
def node2443 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r260))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r265)) (.bad r413))) (.bad r235)) (.bad r264))) (.bad r262))) (.bad r233)) (.bad r261)))
theorem valid2443 : node2443.valid ![0,1,6,0,0,0,0] ![0,1,6,0,5,4,3]=true := by decide +kernel
def node2444 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r260))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r235)) (.bad r263)) (.bad r265))) (.bad r264))) (.bad r262))) (.bad r233)) (.bad r261)))
theorem valid2444 : node2444.valid ![1,1,6,0,0,0,0] ![1,1,6,0,4,4,3]=true := by decide +kernel
def node2445 : Tree := (.branch 5 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r260))) (.bad r411)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2082))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r264))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r263))) (.bad r265))) (.bad r262)) (.bad r2083))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r412))) (.bad r2082))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r413)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r263)) (.bad r2978))) (.bad r265))) (.bad r262)) (.bad r2083)))) (.bad r261))) (.bad r2081))
theorem valid2445 : node2445.valid ![2,1,6,0,0,0,0] ![5,1,6,0,4,4,3]=true := by decide +kernel
def node2446 : Tree := .branch 0 2 node2444 node2445
theorem valid2446 : node2446.valid ![1,1,6,0,0,0,0] ![5,1,6,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2444,valid2445⟩
def node2447 : Tree := (.bad r1496)
theorem valid2447 : node2447.valid ![1,1,6,0,5,0,0] ![5,1,6,0,5,4,3]=true := by decide +kernel
def node2448 : Tree := .branch 4 5 node2446 node2447
theorem valid2448 : node2448.valid ![1,1,6,0,0,0,0] ![5,1,6,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2446,valid2447⟩
def node2449 : Tree := .branch 0 1 node2443 node2448
theorem valid2449 : node2449.valid ![0,1,6,0,0,0,0] ![5,1,6,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2443,valid2448⟩
def node2450 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r239))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r242))) (.bad r416))) (.bad r269)) (.bad r415))) (.bad r268))) (.branch 5 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r275)))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r418))) (.bad r274))) (.branch 6 2 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r248))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r278))) (.branch 4 2 (.branch 6 1 .skip (.bad r251)) (.bad r279))) (.bad r277))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 6 .skip (.branch 6 1 .skip (.bad r259))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 6 1 (.branch 3 5 .skip (.branch 3 6 (.branch 5 1 .skip (.bad r258)) (.bad r410))) (.bad r282))) (.bad r281)) (.bad r420))) (.bad r419))) (.bad r276)) (.bad r417)))
theorem valid2450 : node2450.valid ![0,1,6,1,0,0,0] ![0,1,6,6,4,3,2]=true := by decide +kernel
def node2451 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r416)) (.bad r1497))) (.bad r269)) (.bad r415))) (.bad r268))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r238)) (.bad r2084)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r241))) (.branch 4 3 (.branch 6 1 .skip (.bad r270)) (.bad r1497))) (.bad r269)) (.bad r415))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3640))) (.bad r416))) (.branch 4 3 (.branch 6 1 .skip (.bad r270)) (.bad r1497))) (.bad r269)) (.bad r415)))) (.bad r268))))
theorem valid2451 : node2451.valid ![1,1,6,1,0,0,0] ![5,1,6,1,4,3,2]=true := by decide +kernel
def node2452 : Tree := (.branch 3 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r272))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r275))) (.bad r1499))) (.bad r274)) (.bad r1498))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r277)) (.bad r279)))) (.branch 5 1 (.branch 4 2 .skip (.bad r278)) (.bad r1500))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 6 .skip (.branch 6 1 .skip (.bad r259))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r410)) (.bad r282)) (.bad r1459))) (.bad r281)) (.bad r420))) (.bad r1458)) (.bad r419)))
theorem valid2452 : node2452.valid ![1,1,6,2,0,0,0] ![1,1,6,6,3,2,2]=true := by decide +kernel
def node2453 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r275))) (.bad r1499))) (.bad r274)) (.bad r1498))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1499))) (.branch 6 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r3641)) (.bad r275))) (.bad r418))) (.bad r274)) (.bad r1498))))
theorem valid2453 : node2453.valid ![2,1,6,2,0,0,0] ![5,1,6,2,3,2,2]=true := by decide +kernel
def node2454 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r277)) (.bad r279)))) (.branch 5 1 (.branch 4 2 .skip (.bad r278)) (.bad r1500))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r1460))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r410)) (.bad r282)) (.bad r1459))) (.bad r281)) (.bad r420))) (.branch 3 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r3642)) (.bad r277))) (.bad r279))) (.branch 5 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r3643)) (.bad r278))) (.bad r1500))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r1460))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r410)) (.bad r2917))) (.bad r282)) (.bad r1459))) (.bad r281)) (.bad r420)))) (.bad r1458)) (.bad r419))
theorem valid2454 : node2454.valid ![2,1,6,3,0,0,0] ![5,1,6,6,3,2,2]=true := by decide +kernel
def node2455 : Tree := .branch 3 3 node2453 node2454
theorem valid2455 : node2455.valid ![2,1,6,2,0,0,0] ![5,1,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2453,valid2454⟩
def node2456 : Tree := .branch 0 2 node2452 node2455
theorem valid2456 : node2456.valid ![1,1,6,2,0,0,0] ![5,1,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2452,valid2455⟩
def node2457 : Tree := (.bad r276)
theorem valid2457 : node2457.valid ![1,1,6,2,4,0,0] ![5,1,6,6,4,2,2]=true := by decide +kernel
def node2458 : Tree := .branch 4 4 node2456 node2457
theorem valid2458 : node2458.valid ![1,1,6,2,0,0,0] ![5,1,6,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2456,valid2457⟩
def node2459 : Tree := (.bad r417)
theorem valid2459 : node2459.valid ![1,1,6,2,0,3,0] ![5,1,6,6,4,3,2]=true := by decide +kernel
def node2460 : Tree := .branch 5 3 node2458 node2459
theorem valid2460 : node2460.valid ![1,1,6,2,0,0,0] ![5,1,6,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2458,valid2459⟩
def node2461 : Tree := .branch 3 2 node2451 node2460
theorem valid2461 : node2461.valid ![1,1,6,1,0,0,0] ![5,1,6,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2451,valid2460⟩
def node2462 : Tree := .branch 0 1 node2450 node2461
theorem valid2462 : node2462.valid ![0,1,6,1,0,0,0] ![5,1,6,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2450,valid2461⟩
def node2463 : Tree := (.bad r271)
theorem valid2463 : node2463.valid ![0,1,6,1,5,0,0] ![5,1,6,6,5,3,2]=true := by decide +kernel
def node2464 : Tree := .branch 4 5 node2462 node2463
theorem valid2464 : node2464.valid ![0,1,6,1,0,0,0] ![5,1,6,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2462,valid2463⟩
def node2465 : Tree := (.bad r266)
theorem valid2465 : node2465.valid ![0,1,6,1,0,4,0] ![5,1,6,6,5,4,2]=true := by decide +kernel
def node2466 : Tree := .branch 5 4 node2464 node2465
theorem valid2466 : node2466.valid ![0,1,6,1,0,0,0] ![5,1,6,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2464,valid2465⟩
def node2467 : Tree := (.bad r414)
theorem valid2467 : node2467.valid ![0,1,6,1,0,0,3] ![5,1,6,6,5,4,3]=true := by decide +kernel
def node2468 : Tree := .branch 6 3 node2466 node2467
theorem valid2468 : node2468.valid ![0,1,6,1,0,0,0] ![5,1,6,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2466,valid2467⟩
def node2469 : Tree := .branch 3 1 node2449 node2468
theorem valid2469 : node2469.valid ![0,1,6,0,0,0,0] ![5,1,6,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2449,valid2468⟩
def node2470 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r232))) (.bad r260))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r287))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r289)))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r423))) (.bad r288))) (.bad r261)) (.bad r422)))
theorem valid2470 : node2470.valid ![0,1,7,0,0,0,0] ![0,1,7,0,4,3,3]=true := by decide +kernel
def node2471 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r260))) (.bad r284)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r286))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r289))) (.bad r1502))) (.bad r288)) (.bad r1501))) (.bad r261)) (.bad r422))) (.branch 6 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r289))) (.bad r1502))) (.bad r288)) (.bad r1501))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1502))) (.branch 6 1 (.branch 4 3 .skip (.branch 4 4 (.branch 0 5 .skip (.bad r3648)) (.bad r289))) (.bad r423))) (.bad r288)) (.bad r1501)))) (.bad r422))) (.bad r2085)))
theorem valid2471 : node2471.valid ![1,1,7,0,0,0,0] ![5,1,7,0,4,3,3]=true := by decide +kernel
def node2472 : Tree := .branch 0 1 node2470 node2471
theorem valid2472 : node2472.valid ![0,1,7,0,0,0,0] ![5,1,7,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2470,valid2471⟩
def node2473 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r424))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r267))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r294))) (.branch 4 3 (.branch 6 1 .skip (.bad r270)) (.bad r295))) (.bad r293))) (.bad r268)) (.bad r425))) (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r274)) (.bad r297)) (.bad r299))) (.bad r298))) (.branch 6 2 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r427))) (.branch 5 1 (.branch 4 2 .skip (.bad r278)) (.bad r301))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 5 .skip (.bad r421))) (.branch 3 5 (.branch 5 1 .skip (.bad r427)) (.bad r302))) (.bad r281)) (.bad r420)) (.bad r428))) (.bad r300))) (.bad r426)) (.bad r276)) (.bad r296)))
theorem valid2473 : node2473.valid ![0,1,7,1,0,0,0] ![0,1,7,6,4,3,2]=true := by decide +kernel
def node2474 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r424))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r293)) (.bad r295)))) (.branch 5 1 (.branch 4 3 .skip (.bad r294)) (.bad r1504))) (.bad r425))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r292))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r293)) (.bad r295)))) (.branch 5 1 (.branch 4 3 .skip (.bad r294)) (.bad r1504))) (.bad r425))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r3649)) (.bad r293))) (.bad r295))) (.branch 5 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r3650)) (.bad r294))) (.bad r1504))) (.bad r425)))))
theorem valid2474 : node2474.valid ![1,1,7,1,0,0,0] ![5,1,7,1,3,2,2]=true := by decide +kernel
def node2475 : Tree := (.branch 3 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r298))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r297))) (.bad r299))) (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r278))) (.branch 4 1 (.branch 6 1 .skip (.bad r301)) (.bad r427))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 5 .skip (.bad r421))) (.branch 3 5 (.branch 5 1 .skip (.bad r427)) (.bad r302))) (.bad r420)) (.bad r428))) (.bad r1463)))
theorem valid2475 : node2475.valid ![1,1,7,2,0,0,0] ![1,1,7,6,2,2,1]=true := by decide +kernel
def node2476 : Tree := (.branch 3 6 (.branch 0 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r1462)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r273)) (.bad r297))) (.bad r299))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r420)) (.bad r302)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1464)) (.bad r428))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r421)) (.bad r301)) (.bad r427))) (.bad r1463))) (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r1462)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 (.branch 0 5 .skip (.bad r3651)) (.bad r273)) (.bad r297))) (.bad r299))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 5 (.branch 3 4 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r2923))) (.branch 4 2 (.branch 0 5 .skip (.bad r3655)) (.bad r420))) (.bad r302))) (.branch 3 4 (.branch 4 1 .skip (.bad r1464)) (.bad r428))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r421)) (.bad r2924))) (.bad r301)) (.bad r427))) (.bad r1463)))) (.bad r2086))
theorem valid2476 : node2476.valid ![2,1,7,2,0,0,0] ![5,1,7,6,2,2,1]=true := by decide +kernel
def node2477 : Tree := .branch 0 2 node2475 node2476
theorem valid2477 : node2477.valid ![1,1,7,2,0,0,0] ![5,1,7,6,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2475,valid2476⟩
def node2478 : Tree := (.bad r426)
theorem valid2478 : node2478.valid ![1,1,7,2,3,0,0] ![5,1,7,6,3,2,1]=true := by decide +kernel
def node2479 : Tree := .branch 4 3 node2477 node2478
theorem valid2479 : node2479.valid ![1,1,7,2,0,0,0] ![5,1,7,6,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2477,valid2478⟩
def node2480 : Tree := (.bad r1505)
theorem valid2480 : node2480.valid ![1,1,7,2,0,0,2] ![5,1,7,6,3,2,2]=true := by decide +kernel
def node2481 : Tree := .branch 6 2 node2479 node2480
theorem valid2481 : node2481.valid ![1,1,7,2,0,0,0] ![5,1,7,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2479,valid2480⟩
def node2482 : Tree := .branch 3 2 node2474 node2481
theorem valid2482 : node2482.valid ![1,1,7,1,0,0,0] ![5,1,7,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2474,valid2481⟩
def node2483 : Tree := (.bad r1461)
theorem valid2483 : node2483.valid ![1,1,7,1,4,0,0] ![5,1,7,6,4,2,2]=true := by decide +kernel
def node2484 : Tree := .branch 4 4 node2482 node2483
theorem valid2484 : node2484.valid ![1,1,7,1,0,0,0] ![5,1,7,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2482,valid2483⟩
def node2485 : Tree := (.bad r1503)
theorem valid2485 : node2485.valid ![1,1,7,1,0,3,0] ![5,1,7,6,4,3,2]=true := by decide +kernel
def node2486 : Tree := .branch 5 3 node2484 node2485
theorem valid2486 : node2486.valid ![1,1,7,1,0,0,0] ![5,1,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2484,valid2485⟩
def node2487 : Tree := .branch 0 1 node2473 node2486
theorem valid2487 : node2487.valid ![0,1,7,1,0,0,0] ![5,1,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2473,valid2486⟩
def node2488 : Tree := (.bad r291)
theorem valid2488 : node2488.valid ![0,1,7,1,0,0,3] ![5,1,7,6,4,3,3]=true := by decide +kernel
def node2489 : Tree := .branch 6 3 node2487 node2488
theorem valid2489 : node2489.valid ![0,1,7,1,0,0,0] ![5,1,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2487,valid2488⟩
def node2490 : Tree := .branch 3 1 node2472 node2489
theorem valid2490 : node2490.valid ![0,1,7,0,0,0,0] ![5,1,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2472,valid2489⟩
def node2491 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r288)) (.bad r306)) (.bad r308))) (.bad r307))) (.bad r305))) (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r431))) (.branch 5 1 (.branch 4 3 .skip (.bad r294)) (.bad r312))) (.bad r311))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r431))) (.bad r433))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r302)) (.bad r433)) (.bad r427))) (.bad r314))) (.bad r426)) (.bad r313)) (.bad r432))) (.bad r310)))
theorem valid2491 : node2491.valid ![0,1,8,0,0,0,0] ![0,1,8,5,3,3,2]=true := by decide +kernel
def node2492 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1506))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r307))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r306))) (.bad r308))) (.bad r305)) (.bad r1507))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1506))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r1465)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r306))) (.bad r308))) (.bad r305)) (.bad r1507))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r429))) (.bad r1506))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r1465)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r287)) (.bad r306))) (.bad r308))) (.bad r305)) (.bad r1507)))))
theorem valid2492 : node2492.valid ![1,1,8,0,0,0,0] ![5,1,8,0,3,3,2]=true := by decide +kernel
def node2493 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r294))) (.branch 4 2 (.branch 6 1 .skip (.bad r312)) (.bad r431))) (.bad r311)) (.bad r1466))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r431))) (.bad r433))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r302)) (.bad r433)) (.bad r427))) (.bad r314))) (.bad r426)) (.bad r313)) (.bad r432)))
theorem valid2493 : node2493.valid ![1,1,8,1,0,0,0] ![1,1,8,5,3,2,2]=true := by decide +kernel
def node2494 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1467))) (.branch 4 2 (.branch 6 1 .skip (.bad r312)) (.bad r431))) (.bad r311)) (.bad r1466))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r309)) (.bad r2992)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r2928))) (.bad r1467))) (.branch 4 2 (.branch 6 1 .skip (.bad r312)) (.bad r431))) (.bad r311)) (.bad r1466))))
theorem valid2494 : node2494.valid ![2,1,8,1,0,0,0] ![5,1,8,1,3,2,2]=true := by decide +kernel
def node2495 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r299))) (.branch 6 1 (.branch 4 2 .skip (.bad r431)) (.bad r1468))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r427)) (.bad r2087))) (.bad r314))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.branch 3 3 (.branch 0 5 .skip (.bad r3663)) (.bad r314))) (.bad r2087))) (.branch 4 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r428)) (.bad r2930))) (.bad r433))) (.branch 6 1 (.branch 3 4 (.branch 4 2 (.branch 3 3 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r2929))) (.branch 4 1 (.branch 0 5 .skip (.bad r3664)) (.bad r427))) (.bad r431)) (.bad r315)) (.bad r1468))) (.bad r2563))) (.bad r426)) (.bad r313)) (.bad r432))
theorem valid2495 : node2495.valid ![2,1,8,2,0,0,0] ![5,1,8,5,3,2,2]=true := by decide +kernel
def node2496 : Tree := .branch 3 2 node2494 node2495
theorem valid2496 : node2496.valid ![2,1,8,1,0,0,0] ![5,1,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2494,valid2495⟩
def node2497 : Tree := .branch 0 2 node2493 node2496
theorem valid2497 : node2497.valid ![1,1,8,1,0,0,0] ![5,1,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2493,valid2496⟩
def node2498 : Tree := (.bad r310)
theorem valid2498 : node2498.valid ![1,1,8,1,0,3,0] ![5,1,8,5,3,3,2]=true := by decide +kernel
def node2499 : Tree := .branch 5 3 node2497 node2498
theorem valid2499 : node2499.valid ![1,1,8,1,0,0,0] ![5,1,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2497,valid2498⟩
def node2500 : Tree := .branch 3 1 node2492 node2499
theorem valid2500 : node2500.valid ![1,1,8,0,0,0,0] ![5,1,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2492,valid2499⟩
def node2501 : Tree := .branch 0 1 node2491 node2500
theorem valid2501 : node2501.valid ![0,1,8,0,0,0,0] ![5,1,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2491,valid2500⟩
def node2502 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r437))) (.bad r436))) (.bad r319)) (.bad r435))) (.branch 4 3 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r438))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r312))) (.branch 5 1 (.branch 6 1 .skip (.bad r436)) (.bad r431))) (.bad r311)) (.bad r435))) (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r433))) (.branch 4 1 (.branch 6 1 .skip (.bad r438)) (.bad r321))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 4 .skip (.bad r315))) (.branch 3 4 (.branch 5 1 .skip (.bad r321)) (.bad r439))) (.bad r314)) (.bad r322))) (.bad r313)) (.bad r432))) (.bad r310)) (.bad r320)))
theorem valid2502 : node2502.valid ![0,1,9,0,0,0,0] ![0,1,9,5,3,3,2]=true := by decide +kernel
def node2503 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r317))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r437))) (.bad r436))) (.bad r319)) (.bad r435))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r431)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r438))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r439)))) (.branch 3 3 (.branch 4 1 .skip (.bad r433)) (.bad r322))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r315)) (.bad r438)) (.bad r321))) (.bad r432))) (.bad r320)) (.bad r1471)))
theorem valid2503 : node2503.valid ![1,1,9,0,0,0,0] ![1,1,9,4,3,2,2]=true := by decide +kernel
def node2504 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r437))) (.bad r436))) (.bad r319)) (.bad r435))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r436))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r437)) (.bad r2932))) (.bad r1470))) (.bad r319)) (.bad r435))))
theorem valid2504 : node2504.valid ![2,1,9,0,0,0,0] ![5,1,9,0,3,2,2]=true := by decide +kernel
def node2505 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r431)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r438))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r438)) (.bad r2089))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r439)) (.bad r433)) (.bad r321))) (.bad r432)) (.bad r2088))) (.branch 3 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r435)) (.bad r2933))) (.bad r431))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r436)) (.bad r2934))) (.bad r438))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 4 .skip (.bad r2937))) (.bad r322))) (.branch 0 4 (.branch 3 3 (.branch 6 1 .skip (.bad r438)) (.bad r2089)) (.bad r2996))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r321)) (.bad r2564))) (.bad r432)) (.bad r2088)))) (.bad r320)) (.bad r1471))
theorem valid2505 : node2505.valid ![2,1,9,1,0,0,0] ![5,1,9,4,3,2,2]=true := by decide +kernel
def node2506 : Tree := .branch 3 1 node2504 node2505
theorem valid2506 : node2506.valid ![2,1,9,0,0,0,0] ![5,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2504,valid2505⟩
def node2507 : Tree := .branch 0 2 node2503 node2506
theorem valid2507 : node2507.valid ![1,1,9,0,0,0,0] ![5,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2503,valid2506⟩
def node2508 : Tree := (.bad r1508)
theorem valid2508 : node2508.valid ![1,1,9,5,0,0,0] ![5,1,9,5,3,2,2]=true := by decide +kernel
def node2509 : Tree := .branch 3 5 node2507 node2508
theorem valid2509 : node2509.valid ![1,1,9,0,0,0,0] ![5,1,9,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2507,valid2508⟩
def node2510 : Tree := (.bad r1469)
theorem valid2510 : node2510.valid ![1,1,9,0,0,3,0] ![5,1,9,5,3,3,2]=true := by decide +kernel
def node2511 : Tree := .branch 5 3 node2509 node2510
theorem valid2511 : node2511.valid ![1,1,9,0,0,0,0] ![5,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2509,valid2510⟩
def node2512 : Tree := .branch 0 1 node2502 node2511
theorem valid2512 : node2512.valid ![0,1,9,0,0,0,0] ![5,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2502,valid2511⟩
def node2513 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 5 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r308))) (.branch 4 2 (.branch 6 1 .skip (.bad r442)) (.bad r325))) (.bad r435))) (.branch 5 2 (.branch 4 3 (.branch 3 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r325))) (.bad r328))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r329)) (.bad r444))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r321)) (.bad r445))) (.bad r443))) (.bad r320)) (.bad r327)))
theorem valid2513 : node2513.valid ![0,1,10,0,0,0,0] ![0,1,10,4,3,2,1]=true := by decide +kernel
def node2514 : Tree := (.branch 4 3 (.branch 3 4 (.branch 2 12 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r334)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r335)) (.bad r332))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r449))) (.branch 3 2 (.branch 6 1 .skip (.bad r332)) (.bad r450))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r339)) (.bad r328)) (.bad r447))) (.bad r327)) (.bad r448))) (.branch 5 2 (.branch 3 3 (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r344)) (.bad r347)))) (.branch 3 1 (.branch 4 1 .skip (.bad r452)) (.bad r454))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r346)) (.bad r332)) (.bad r453))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 15 .skip (.branch 6 1 .skip (.bad r355))) (.branch 2 14 (.branch 6 1 .skip (.bad r332)) (.bad r458))) (.branch 2 14 (.branch 5 1 (.branch 6 1 .skip (.bad r349)) (.bad r350)) (.bad r459))) (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad r352)) (.bad r353)) (.bad r456))) (.bad r351)) (.bad r457))) (.bad r455)) (.bad r451))) (.bad r340)) (.bad r446))
theorem valid2514 : node2514.valid ![0,1,11,0,0,0,0] ![0,1,15,4,3,2,1]=true := by decide +kernel
def node2515 : Tree := .branch 2 11 node2513 node2514
theorem valid2515 : node2515.valid ![0,1,10,0,0,0,0] ![0,1,15,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2513,valid2514⟩
def node2516 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r436))) (.branch 4 2 (.branch 6 1 .skip (.bad r442)) (.bad r325))) (.bad r435))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r443)) (.bad r445)))) (.branch 4 1 (.branch 3 3 .skip (.bad r322)) (.bad r328))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r325)) (.bad r321))) (.bad r444)) (.bad r438))) (.bad r320)) (.bad r327)))
theorem valid2516 : node2516.valid ![1,1,10,0,0,0,0] ![1,1,10,3,3,2,1]=true := by decide +kernel
def node2517 : Tree := (.branch 4 3 (.branch 0 3 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r318)) (.bad r442))) (.bad r436))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r443)) (.bad r445)))) (.branch 3 2 (.branch 4 1 .skip (.bad r328)) (.bad r2092))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r444)) (.bad r438)) (.bad r2091))) (.bad r327))) (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r325)) (.bad r2997)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r318)) (.bad r442)) (.bad r2938))) (.bad r436))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r2092))) (.branch 3 2 (.branch 6 1 .skip (.bad r438)) (.bad r2566))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r445)) (.bad r2942))) (.bad r328)) (.bad r2091))) (.bad r327)) (.bad r2565)))) (.bad r2090))
theorem valid2517 : node2517.valid ![2,1,10,0,0,0,0] ![5,1,10,3,3,2,1]=true := by decide +kernel
def node2518 : Tree := .branch 0 2 node2516 node2517
theorem valid2518 : node2518.valid ![1,1,10,0,0,0,0] ![5,1,10,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2516,valid2517⟩
def node2519 : Tree := (.branch 2 12 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r334)) (.bad r325)))) (.branch 5 1 (.branch 4 2 .skip (.bad r335)) (.bad r332))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r449))) (.branch 3 2 (.branch 6 1 .skip (.bad r332)) (.bad r450))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r328)) (.bad r447)) (.bad r1510))) (.bad r327)) (.bad r448))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 13 (.branch 4 1 (.branch 5 1 (.branch 3 2 .skip (.branch 6 1 .skip (.bad r345))) (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r1512))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r347)) (.bad r452)) (.bad r453))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 2 15 .skip (.branch 5 1 .skip (.bad r358))) (.branch 2 14 (.branch 5 1 .skip (.bad r350)) (.bad r459))) (.branch 2 14 (.branch 4 1 (.branch 5 1 .skip (.bad r353)) (.bad r456)) (.bad r1514))) (.bad r457)) (.bad r1513))) (.bad r455)) (.bad r451)) (.bad r1511)))
theorem valid2519 : node2519.valid ![1,1,11,0,0,0,0] ![1,1,15,3,2,2,1]=true := by decide +kernel

end
end Profile60

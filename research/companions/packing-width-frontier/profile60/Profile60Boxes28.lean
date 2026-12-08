import Profile60Boxes27
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows14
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
def node2520 : Tree := (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r448)) (.bad r1510)))) (.branch 4 1 (.branch 3 2 .skip (.bad r449)) (.bad r2094))) (.branch 6 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r325)) (.bad r447))) (.bad r450)) (.bad r332))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 2 13 .skip (.bad r457))) (.branch 2 13 (.branch 3 1 .skip (.bad r454)) (.bad r1513))) (.branch 2 13 (.branch 3 1 (.branch 6 1 .skip (.bad r332)) (.bad r1512)) (.bad r2097))) (.branch 3 1 (.branch 5 1 (.branch 6 1 .skip (.bad r452)) (.bad r453)) (.bad r2096))) (.bad r1511)))
theorem valid2520 : node2520.valid ![2,1,11,0,0,0,0] ![2,1,14,2,2,1,1]=true := by decide +kernel
def node2521 : Tree := (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r448)) (.bad r1510)))) (.branch 3 1 (.branch 4 1 .skip (.bad r2094)) (.bad r2568))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r450)) (.bad r332)) (.bad r2567))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 13 .skip (.bad r1513))) (.branch 2 13 (.branch 6 1 .skip (.bad r332)) (.bad r2097))) (.branch 2 13 (.branch 5 1 (.branch 6 1 .skip (.bad r452)) (.bad r453)) (.bad r2570))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 14 .skip (.bad r1514)) (.bad r454)) (.bad r1512)) (.bad r2096))) (.bad r1511)) (.bad r2569)))
theorem valid2521 : node2521.valid ![3,1,11,0,0,0,0] ![5,1,14,2,2,1,1]=true := by decide +kernel
def node2522 : Tree := .branch 0 3 node2520 node2521
theorem valid2522 : node2522.valid ![2,1,11,0,0,0,0] ![5,1,14,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2520,valid2521⟩
def node2523 : Tree := (.bad r2098)
theorem valid2523 : node2523.valid ![2,1,15,0,0,0,0] ![5,1,15,2,2,1,1]=true := by decide +kernel
def node2524 : Tree := .branch 2 15 node2522 node2523
theorem valid2524 : node2524.valid ![2,1,11,0,0,0,0] ![5,1,15,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2522,valid2523⟩
def node2525 : Tree := (.bad r2095)
theorem valid2525 : node2525.valid ![2,1,11,3,0,0,0] ![5,1,15,3,2,1,1]=true := by decide +kernel
def node2526 : Tree := .branch 3 3 node2524 node2525
theorem valid2526 : node2526.valid ![2,1,11,0,0,0,0] ![5,1,15,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2524,valid2525⟩
def node2527 : Tree := (.bad r2093)
theorem valid2527 : node2527.valid ![2,1,11,0,0,2,0] ![5,1,15,3,2,2,1]=true := by decide +kernel
def node2528 : Tree := .branch 5 2 node2526 node2527
theorem valid2528 : node2528.valid ![2,1,11,0,0,0,0] ![5,1,15,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2526,valid2527⟩
def node2529 : Tree := .branch 0 2 node2519 node2528
theorem valid2529 : node2529.valid ![1,1,11,0,0,0,0] ![5,1,15,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2519,valid2528⟩
def node2530 : Tree := (.bad r446)
theorem valid2530 : node2530.valid ![1,1,11,0,3,0,0] ![5,1,15,3,3,2,1]=true := by decide +kernel
def node2531 : Tree := .branch 4 3 node2529 node2530
theorem valid2531 : node2531.valid ![1,1,11,0,0,0,0] ![5,1,15,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2529,valid2530⟩
def node2532 : Tree := .branch 2 11 node2518 node2531
theorem valid2532 : node2532.valid ![1,1,10,0,0,0,0] ![5,1,15,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2518,valid2531⟩
def node2533 : Tree := (.bad r1509)
theorem valid2533 : node2533.valid ![1,1,10,4,0,0,0] ![5,1,15,4,3,2,1]=true := by decide +kernel
def node2534 : Tree := .branch 3 4 node2532 node2533
theorem valid2534 : node2534.valid ![1,1,10,0,0,0,0] ![5,1,15,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2532,valid2533⟩
def node2535 : Tree := .branch 0 1 node2515 node2534
theorem valid2535 : node2535.valid ![0,1,10,0,0,0,0] ![5,1,15,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2515,valid2534⟩
def node2536 : Tree := (.bad r331)
theorem valid2536 : node2536.valid ![0,1,10,5,0,0,0] ![5,1,15,5,3,2,1]=true := by decide +kernel
def node2537 : Tree := .branch 3 5 node2535 node2536
theorem valid2537 : node2537.valid ![0,1,10,0,0,0,0] ![5,1,15,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2535,valid2536⟩
def node2538 : Tree := (.bad r441)
theorem valid2538 : node2538.valid ![0,1,10,0,0,3,0] ![5,1,15,5,3,3,1]=true := by decide +kernel
def node2539 : Tree := .branch 5 3 node2537 node2538
theorem valid2539 : node2539.valid ![0,1,10,0,0,0,0] ![5,1,15,5,3,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2537,valid2538⟩
def node2540 : Tree := (.bad r440)
theorem valid2540 : node2540.valid ![0,1,10,0,0,0,2] ![5,1,15,5,3,3,2]=true := by decide +kernel
def node2541 : Tree := .branch 6 2 node2539 node2540
theorem valid2541 : node2541.valid ![0,1,10,0,0,0,0] ![5,1,15,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2539,valid2540⟩
def node2542 : Tree := .branch 2 10 node2512 node2541
theorem valid2542 : node2542.valid ![0,1,9,0,0,0,0] ![5,1,15,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2512,valid2541⟩
def node2543 : Tree := .branch 2 9 node2501 node2542
theorem valid2543 : node2543.valid ![0,1,8,0,0,0,0] ![5,1,15,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2501,valid2542⟩
def node2544 : Tree := (.bad r434)
theorem valid2544 : node2544.valid ![0,1,8,6,0,0,0] ![5,1,15,6,3,3,2]=true := by decide +kernel
def node2545 : Tree := .branch 3 6 node2543 node2544
theorem valid2545 : node2545.valid ![0,1,8,0,0,0,0] ![5,1,15,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2543,valid2544⟩
def node2546 : Tree := (.bad r430)
theorem valid2546 : node2546.valid ![0,1,8,0,4,0,0] ![5,1,15,6,4,3,2]=true := by decide +kernel
def node2547 : Tree := .branch 4 4 node2545 node2546
theorem valid2547 : node2547.valid ![0,1,8,0,0,0,0] ![5,1,15,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2545,valid2546⟩
def node2548 : Tree := (.bad r304)
theorem valid2548 : node2548.valid ![0,1,8,0,0,0,3] ![5,1,15,6,4,3,3]=true := by decide +kernel
def node2549 : Tree := .branch 6 3 node2547 node2548
theorem valid2549 : node2549.valid ![0,1,8,0,0,0,0] ![5,1,15,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2547,valid2548⟩
def node2550 : Tree := .branch 2 8 node2490 node2549
theorem valid2550 : node2550.valid ![0,1,7,0,0,0,0] ![5,1,15,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2490,valid2549⟩
def node2551 : Tree := (.bad r290)
theorem valid2551 : node2551.valid ![0,1,7,0,5,0,0] ![5,1,15,6,5,3,3]=true := by decide +kernel
def node2552 : Tree := .branch 4 5 node2550 node2551
theorem valid2552 : node2552.valid ![0,1,7,0,0,0,0] ![5,1,15,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2550,valid2551⟩
def node2553 : Tree := (.bad r285)
theorem valid2553 : node2553.valid ![0,1,7,0,0,4,0] ![5,1,15,6,5,4,3]=true := by decide +kernel
def node2554 : Tree := .branch 5 4 node2552 node2553
theorem valid2554 : node2554.valid ![0,1,7,0,0,0,0] ![5,1,15,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2552,valid2553⟩
def node2555 : Tree := .branch 2 7 node2469 node2554
theorem valid2555 : node2555.valid ![0,1,6,0,0,0,0] ![5,1,15,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2469,valid2554⟩
def node2556 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r232))) (.bad r260))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r533))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r265))) (.branch 4 4 (.branch 6 1 .skip (.bad r263)) (.bad r413))) (.bad r264))) (.bad r262)) (.bad r534))) (.bad r261)))
theorem valid2556 : node2556.valid ![0,2,6,0,0,0,0] ![0,2,6,0,5,3,3]=true := by decide +kernel
def node2557 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r232))) (.bad r260))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r533))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r413)))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r1537))) (.bad r534))) (.bad r261)) (.bad r1536)))
theorem valid2557 : node2557.valid ![1,2,6,0,0,0,0] ![1,2,6,0,4,3,3]=true := by decide +kernel
def node2558 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r260))) (.bad r411)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r412))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r264)) (.bad r413)))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r1537))) (.bad r534))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r412)) (.bad r533)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r264)) (.bad r3058))) (.bad r413))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r265)) (.bad r3059))) (.bad r1537))) (.bad r534)))) (.bad r261)) (.bad r1536)))
theorem valid2558 : node2558.valid ![2,2,6,0,0,0,0] ![5,2,6,0,4,3,3]=true := by decide +kernel
def node2559 : Tree := .branch 0 2 node2557 node2558
theorem valid2559 : node2559.valid ![1,2,6,0,0,0,0] ![5,2,6,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2557,valid2558⟩
def node2560 : Tree := (.bad r1496)
theorem valid2560 : node2560.valid ![1,2,6,0,5,0,0] ![5,2,6,0,5,3,3]=true := by decide +kernel
def node2561 : Tree := .branch 4 5 node2559 node2560
theorem valid2561 : node2561.valid ![1,2,6,0,0,0,0] ![5,2,6,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2559,valid2560⟩
def node2562 : Tree := .branch 0 1 node2556 node2561
theorem valid2562 : node2562.valid ![0,2,6,0,0,0,0] ![5,2,6,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2556,valid2561⟩
def node2563 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r269)) (.bad r270)) (.bad r416))) (.bad r415))) (.bad r268))) (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r537))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r418))) (.bad r274))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r279))) (.bad r539))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r410)) (.bad r282)) (.bad r530))) (.bad r420))) (.bad r529)) (.bad r419)) (.bad r538))) (.bad r417)))
theorem valid2563 : node2563.valid ![0,2,6,1,0,0,0] ![0,2,6,6,3,3,2]=true := by decide +kernel
def node2564 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1538))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r415))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r267)) (.bad r270))) (.bad r416))) (.bad r268)) (.bad r1539))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1538))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r1497)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r267)) (.bad r270))) (.bad r416))) (.bad r268)) (.bad r1539))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3061))) (.bad r1538))) (.bad r535))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r415)) (.bad r1497)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r267)) (.bad r270)) (.bad r3062))) (.bad r416))) (.bad r268)) (.bad r1539)))))
theorem valid2564 : node2564.valid ![1,2,6,1,0,0,0] ![5,2,6,1,3,3,2]=true := by decide +kernel
def node2565 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r247))) (.branch 4 2 (.branch 6 1 .skip (.bad r418)) (.bad r537))) (.bad r274)) (.bad r1498))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r279))) (.bad r539))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r410)) (.bad r282)) (.bad r530))) (.bad r420))) (.bad r529)) (.bad r419)) (.bad r538)))
theorem valid2565 : node2565.valid ![1,2,6,2,0,0,0] ![1,2,6,6,3,2,2]=true := by decide +kernel
def node2566 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1499))) (.branch 4 2 (.branch 6 1 .skip (.bad r418)) (.bad r537))) (.bad r274)) (.bad r1498))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r272)) (.bad r3065))) (.bad r273))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r2981))) (.bad r1499))) (.branch 4 2 (.branch 6 1 .skip (.bad r418)) (.bad r537))) (.bad r274)) (.bad r1498))))
theorem valid2566 : node2566.valid ![2,2,6,2,0,0,0] ![5,2,6,2,3,2,2]=true := by decide +kernel
def node2567 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r278))) (.branch 6 1 (.branch 4 2 .skip (.bad r279)) (.bad r1500))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r280)) (.bad r421))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r282)) (.bad r530)) (.bad r2132))) (.bad r420))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.branch 3 4 (.branch 0 5 .skip (.bad r3737)) (.bad r420))) (.bad r2132))) (.branch 4 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r531)) (.bad r2983))) (.bad r539))) (.branch 6 1 (.branch 3 5 (.branch 4 2 (.branch 3 4 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r2982))) (.branch 4 1 (.branch 0 5 .skip (.bad r3738)) (.bad r530))) (.bad r279)) (.bad r421)) (.bad r1500))) (.bad r2602))) (.bad r529)) (.bad r419)) (.bad r538))
theorem valid2567 : node2567.valid ![2,2,6,3,0,0,0] ![5,2,6,6,3,2,2]=true := by decide +kernel
def node2568 : Tree := .branch 3 3 node2566 node2567
theorem valid2568 : node2568.valid ![2,2,6,2,0,0,0] ![5,2,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2566,valid2567⟩
def node2569 : Tree := .branch 0 2 node2565 node2568
theorem valid2569 : node2569.valid ![1,2,6,2,0,0,0] ![5,2,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2565,valid2568⟩
def node2570 : Tree := (.bad r417)
theorem valid2570 : node2570.valid ![1,2,6,2,0,3,0] ![5,2,6,6,3,3,2]=true := by decide +kernel
def node2571 : Tree := .branch 5 3 node2569 node2570
theorem valid2571 : node2571.valid ![1,2,6,2,0,0,0] ![5,2,6,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2569,valid2570⟩
def node2572 : Tree := .branch 3 2 node2564 node2571
theorem valid2572 : node2572.valid ![1,2,6,1,0,0,0] ![5,2,6,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2564,valid2571⟩
def node2573 : Tree := .branch 0 1 node2563 node2572
theorem valid2573 : node2573.valid ![0,2,6,1,0,0,0] ![5,2,6,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2563,valid2572⟩
def node2574 : Tree := (.bad r536)
theorem valid2574 : node2574.valid ![0,2,6,1,4,0,0] ![5,2,6,6,4,3,2]=true := by decide +kernel
def node2575 : Tree := .branch 4 4 node2573 node2574
theorem valid2575 : node2575.valid ![0,2,6,1,0,0,0] ![5,2,6,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2573,valid2574⟩
def node2576 : Tree := (.bad r271)
theorem valid2576 : node2576.valid ![0,2,6,1,5,0,0] ![5,2,6,6,5,3,2]=true := by decide +kernel
def node2577 : Tree := .branch 4 5 node2575 node2576
theorem valid2577 : node2577.valid ![0,2,6,1,0,0,0] ![5,2,6,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2575,valid2576⟩
def node2578 : Tree := (.bad r414)
theorem valid2578 : node2578.valid ![0,2,6,1,0,0,3] ![5,2,6,6,5,3,3]=true := by decide +kernel
def node2579 : Tree := .branch 6 3 node2577 node2578
theorem valid2579 : node2579.valid ![0,2,6,1,0,0,0] ![5,2,6,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2577,valid2578⟩
def node2580 : Tree := .branch 3 1 node2562 node2579
theorem valid2580 : node2580.valid ![0,2,6,0,0,0,0] ![5,2,6,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2562,valid2579⟩
def node2581 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r541))) (.branch 5 1 (.branch 4 4 .skip (.bad r265)) (.bad r423))) (.bad r288))) (.bad r422)))
theorem valid2581 : node2581.valid ![0,2,7,0,0,0,0] ![0,2,7,0,4,3,2]=true := by decide +kernel
def node2582 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r260)) (.bad r284)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r265))) (.branch 4 3 (.branch 6 1 .skip (.bad r423)) (.bad r541))) (.bad r288)) (.bad r1501))) (.bad r422)))
theorem valid2582 : node2582.valid ![1,2,7,0,0,0,0] ![1,2,7,0,4,3,2]=true := by decide +kernel
def node2583 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r284)) (.bad r3068))) (.bad r1540)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r286)) (.bad r287)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1502))) (.branch 4 3 (.branch 6 1 .skip (.bad r423)) (.bad r541))) (.bad r288)) (.bad r1501))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r286)) (.bad r3070))) (.bad r287))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 .skip (.bad r2985))) (.bad r1502))) (.branch 4 3 (.branch 6 1 .skip (.bad r423)) (.bad r541))) (.bad r288)) (.bad r1501)))) (.bad r422)))
theorem valid2583 : node2583.valid ![2,2,7,0,0,0,0] ![5,2,7,0,4,3,2]=true := by decide +kernel
def node2584 : Tree := .branch 0 2 node2582 node2583
theorem valid2584 : node2584.valid ![1,2,7,0,0,0,0] ![5,2,7,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2582,valid2583⟩
def node2585 : Tree := .branch 0 1 node2581 node2584
theorem valid2585 : node2585.valid ![0,2,7,0,0,0,0] ![5,2,7,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2581,valid2584⟩
def node2586 : Tree := (.branch 3 2 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r292))) (.bad r424))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r295))) (.bad r543))) (.bad r425)) (.bad r542))) (.branch 4 3 (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r544))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r297))) (.branch 5 1 (.branch 6 1 .skip (.bad r299)) (.bad r537))) (.bad r274)) (.bad r298))) (.branch 5 2 (.branch 6 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r539))) (.branch 4 1 (.branch 6 1 .skip (.bad r301)) (.bad r427))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 3 5 .skip (.branch 5 1 (.branch 3 6 .skip (.row 1)) (.bad r421))) (.branch 3 5 (.branch 5 1 .skip (.bad r427)) (.bad r302))) (.bad r420)) (.bad r428))) (.bad r300)) (.bad r538))) (.bad r296)) (.bad r426)))
theorem valid2586 : node2586.valid ![0,2,7,1,0,0,0] ![0,2,7,6,3,3,2]=true := by decide +kernel
def node2587 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r295))) (.bad r543))) (.bad r425)) (.bad r542))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r537)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r544))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r420)) (.bad r302)))) (.branch 3 4 (.branch 4 1 .skip (.bad r539)) (.bad r428))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r421)) (.bad r301)) (.bad r427))) (.bad r538))) (.bad r426)) (.bad r1505)))
theorem valid2587 : node2587.valid ![1,2,7,1,0,0,0] ![1,2,7,5,3,2,2]=true := by decide +kernel
def node2588 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r294))) (.branch 6 1 (.branch 4 3 .skip (.bad r295)) (.bad r1504))) (.bad r425)) (.bad r542))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r292)) (.bad r424)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3741))) (.bad r543))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r295)) (.bad r2986))) (.bad r1504))) (.bad r425)) (.bad r542))))
theorem valid2588 : node2588.valid ![2,2,7,1,0,0,0] ![5,2,7,1,3,2,2]=true := by decide +kernel
def node2589 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r298)) (.bad r537)))) (.branch 5 1 (.branch 4 2 .skip (.bad r299)) (.bad r544))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r2134))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r302)) (.bad r539)) (.bad r427))) (.bad r538)) (.bad r2133))) (.branch 3 3 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r2987))) (.branch 5 2 (.branch 0 5 .skip (.bad r3742)) (.bad r298))) (.bad r537))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r299)) (.bad r2988))) (.bad r544))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 .skip (.bad r2989))) (.branch 3 4 (.branch 0 5 .skip (.bad r3743)) (.bad r428))) (.branch 0 4 (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r2134)) (.bad r3074))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r539)) (.bad r427)) (.bad r2603))) (.bad r538)) (.bad r2133)))) (.bad r426)) (.bad r1505))
theorem valid2589 : node2589.valid ![2,2,7,2,0,0,0] ![5,2,7,5,3,2,2]=true := by decide +kernel
def node2590 : Tree := .branch 3 2 node2588 node2589
theorem valid2590 : node2590.valid ![2,2,7,1,0,0,0] ![5,2,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2588,valid2589⟩
def node2591 : Tree := .branch 0 2 node2587 node2590
theorem valid2591 : node2591.valid ![1,2,7,1,0,0,0] ![5,2,7,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2587,valid2590⟩
def node2592 : Tree := (.bad r1541)
theorem valid2592 : node2592.valid ![1,2,7,6,0,0,0] ![5,2,7,6,3,2,2]=true := by decide +kernel
def node2593 : Tree := .branch 3 6 node2591 node2592
theorem valid2593 : node2593.valid ![1,2,7,1,0,0,0] ![5,2,7,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2591,valid2592⟩
def node2594 : Tree := (.bad r1503)
theorem valid2594 : node2594.valid ![1,2,7,1,0,3,0] ![5,2,7,6,3,3,2]=true := by decide +kernel
def node2595 : Tree := .branch 5 3 node2593 node2594
theorem valid2595 : node2595.valid ![1,2,7,1,0,0,0] ![5,2,7,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2593,valid2594⟩
def node2596 : Tree := .branch 0 1 node2586 node2595
theorem valid2596 : node2596.valid ![0,2,7,1,0,0,0] ![5,2,7,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2586,valid2595⟩
def node2597 : Tree := (.bad r536)
theorem valid2597 : node2597.valid ![0,2,7,1,4,0,0] ![5,2,7,6,4,3,2]=true := by decide +kernel
def node2598 : Tree := .branch 4 4 node2596 node2597
theorem valid2598 : node2598.valid ![0,2,7,1,0,0,0] ![5,2,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2596,valid2597⟩
def node2599 : Tree := .branch 3 1 node2585 node2598
theorem valid2599 : node2599.valid ![0,2,7,0,0,0,0] ![5,2,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2585,valid2598⟩
def node2600 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r260))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r546))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r306))) (.branch 5 1 (.branch 6 1 .skip (.bad r308)) (.bad r541))) (.bad r288)) (.bad r307)))) (.branch 6 2 (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r309))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r543))) (.branch 4 2 (.branch 6 1 .skip (.bad r312)) (.bad r431))) (.bad r542))) (.branch 5 2 (.branch 4 3 (.branch 3 3 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r299))) (.branch 6 1 (.branch 4 2 .skip (.bad r431)) (.bad r544))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r428))) (.branch 3 4 (.branch 6 1 .skip (.bad r301)) (.bad r315))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r433)) (.bad r427)) (.bad r548))) (.bad r314))) (.bad r426)) (.bad r432))) (.bad r547)))
theorem valid2600 : node2600.valid ![0,2,8,0,0,0,0] ![0,2,8,5,3,2,2]=true := by decide +kernel
def node2601 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r429))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r541)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r546))) (.bad r1507))) (.branch 6 2 (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r309))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r543))) (.branch 4 2 (.branch 6 1 .skip (.bad r312)) (.bad r431))) (.bad r542))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r548)))) (.branch 4 1 (.branch 3 4 .skip (.bad r428)) (.bad r433))) (.branch 6 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r431)) (.bad r427))) (.bad r315)) (.bad r544))) (.bad r426)) (.bad r432))) (.bad r547)))
theorem valid2601 : node2601.valid ![1,2,8,0,0,0,0] ![1,2,8,4,3,2,2]=true := by decide +kernel
def node2602 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r1506)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r307)) (.bad r541)))) (.branch 5 1 (.branch 4 3 .skip (.bad r308)) (.bad r546))) (.bad r1507))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r429)) (.bad r1506)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r2990))) (.branch 5 2 (.branch 0 5 .skip (.bad r3744)) (.bad r307))) (.bad r541))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r308)) (.bad r2991))) (.bad r546))) (.bad r1507))))
theorem valid2602 : node2602.valid ![2,2,8,0,0,0,0] ![5,2,8,0,3,2,2]=true := by decide +kernel
def node2603 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r542)) (.bad r431)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r309)) (.bad r312))) (.bad r543))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r314)) (.bad r548)))) (.branch 3 3 (.branch 4 1 .skip (.bad r433)) (.bad r2137))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r315)) (.bad r544)) (.bad r2136))) (.bad r432))) (.branch 3 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r3745)) (.bad r542))) (.bad r431))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r2992))) (.branch 5 1 (.branch 0 5 .skip (.bad r3746)) (.bad r312))) (.bad r309)) (.bad r543))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 4 .skip (.bad r3823))) (.bad r2137))) (.branch 3 3 (.branch 6 1 .skip (.bad r544)) (.bad r2605))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r548)) (.bad r2993))) (.bad r433)) (.bad r2136))) (.bad r432)) (.bad r2604)))) (.bad r2135)) (.bad r547))
theorem valid2603 : node2603.valid ![2,2,8,1,0,0,0] ![5,2,8,4,3,2,2]=true := by decide +kernel
def node2604 : Tree := .branch 3 1 node2602 node2603
theorem valid2604 : node2604.valid ![2,2,8,0,0,0,0] ![5,2,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2602,valid2603⟩
def node2605 : Tree := .branch 0 2 node2601 node2604
theorem valid2605 : node2605.valid ![1,2,8,0,0,0,0] ![5,2,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2601,valid2604⟩
def node2606 : Tree := (.bad r1542)
theorem valid2606 : node2606.valid ![1,2,8,5,0,0,0] ![5,2,8,5,3,2,2]=true := by decide +kernel
def node2607 : Tree := .branch 3 5 node2605 node2606
theorem valid2607 : node2607.valid ![1,2,8,0,0,0,0] ![5,2,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2605,valid2606⟩
def node2608 : Tree := .branch 0 1 node2600 node2607
theorem valid2608 : node2608.valid ![0,2,8,0,0,0,0] ![5,2,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2600,valid2607⟩
def node2609 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r317)) (.bad r318)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r308))) (.branch 6 1 (.branch 4 3 .skip (.bad r437)) (.bad r546))) (.bad r319)) (.bad r435))) (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r435)) (.bad r431)))) (.branch 5 1 (.branch 4 2 .skip (.bad r436)) (.bad r438))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r322))) (.branch 3 3 (.branch 6 1 .skip (.bad r438)) (.bad r550))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r439)) (.bad r433)) (.bad r321))) (.bad r432)) (.bad r549))) (.bad r320)) (.bad r547)))
theorem valid2609 : node2609.valid ![0,2,9,0,0,0,0] ![0,2,9,4,3,2,2]=true := by decide +kernel

end
end Profile60

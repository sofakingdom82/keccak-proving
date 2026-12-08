import Profile61Boxes27
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows28
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2520 : Tree := .branch 4 1 node2500 node2519
theorem valid2520 : node2520.valid ![0,0,2,0,0,0,0,0] ![5,0,2,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2500,valid2519⟩
def node2521 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid2521 : node2521.valid ![0,0,2,1,0,0,0,0] ![0,0,2,1,0,5,4,3]=true := by decide +kernel
def node2522 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r227))) (.bad r226))) (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225)))
theorem valid2522 : node2522.valid ![1,0,2,1,0,0,0,0] ![5,0,2,1,0,5,4,3]=true := by decide +kernel
def node2523 : Tree := .branch 0 1 node2521 node2522
theorem valid2523 : node2523.valid ![0,0,2,1,0,0,0,0] ![5,0,2,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2521,valid2522⟩
def node2524 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r310))) (.bad r234))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid2524 : node2524.valid ![0,0,2,1,1,0,0,0] ![0,0,2,1,6,4,3,2]=true := by decide +kernel
def node2525 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304)))) (.bad r228))))
theorem valid2525 : node2525.valid ![1,0,2,1,1,0,0,0] ![5,0,2,1,1,4,3,2]=true := by decide +kernel
def node2526 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r310))) (.bad r234))) (.bad r309)) (.bad r308)))
theorem valid2526 : node2526.valid ![1,0,2,1,2,0,0,0] ![1,0,2,1,6,3,2,2]=true := by decide +kernel
def node2527 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r307))) (.bad r231))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))))
theorem valid2527 : node2527.valid ![2,0,2,1,2,0,0,0] ![5,0,2,1,2,3,2,2]=true := by decide +kernel
def node2528 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r236))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r311))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r310))) (.bad r234))) (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r236)))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r311))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r310))) (.bad r234)))) (.bad r309)) (.bad r308))
theorem valid2528 : node2528.valid ![2,0,2,1,3,0,0,0] ![5,0,2,1,6,3,2,2]=true := by decide +kernel
def node2529 : Tree := .branch 4 3 node2527 node2528
theorem valid2529 : node2529.valid ![2,0,2,1,2,0,0,0] ![5,0,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2527,valid2528⟩
def node2530 : Tree := .branch 0 2 node2526 node2529
theorem valid2530 : node2530.valid ![1,0,2,1,2,0,0,0] ![5,0,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2526,valid2529⟩
def node2531 : Tree := (.bad r232)
theorem valid2531 : node2531.valid ![1,0,2,1,2,4,0,0] ![5,0,2,1,6,4,2,2]=true := by decide +kernel
def node2532 : Tree := .branch 5 4 node2530 node2531
theorem valid2532 : node2532.valid ![1,0,2,1,2,0,0,0] ![5,0,2,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2530,valid2531⟩
def node2533 : Tree := (.bad r306)
theorem valid2533 : node2533.valid ![1,0,2,1,2,0,3,0] ![5,0,2,1,6,4,3,2]=true := by decide +kernel
def node2534 : Tree := .branch 6 3 node2532 node2533
theorem valid2534 : node2534.valid ![1,0,2,1,2,0,0,0] ![5,0,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2532,valid2533⟩
def node2535 : Tree := .branch 4 2 node2525 node2534
theorem valid2535 : node2535.valid ![1,0,2,1,1,0,0,0] ![5,0,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2525,valid2534⟩
def node2536 : Tree := .branch 0 1 node2524 node2535
theorem valid2536 : node2536.valid ![0,0,2,1,1,0,0,0] ![5,0,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2524,valid2535⟩
def node2537 : Tree := (.bad r80)
theorem valid2537 : node2537.valid ![0,0,2,1,1,5,0,0] ![5,0,2,1,6,5,3,2]=true := by decide +kernel
def node2538 : Tree := .branch 5 5 node2536 node2537
theorem valid2538 : node2538.valid ![0,0,2,1,1,0,0,0] ![5,0,2,1,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2536,valid2537⟩
def node2539 : Tree := (.bad r75)
theorem valid2539 : node2539.valid ![0,0,2,1,1,0,4,0] ![5,0,2,1,6,5,4,2]=true := by decide +kernel
def node2540 : Tree := .branch 6 4 node2538 node2539
theorem valid2540 : node2540.valid ![0,0,2,1,1,0,0,0] ![5,0,2,1,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2538,valid2539⟩
def node2541 : Tree := (.bad r303)
theorem valid2541 : node2541.valid ![0,0,2,1,1,0,0,3] ![5,0,2,1,6,5,4,3]=true := by decide +kernel
def node2542 : Tree := .branch 7 3 node2540 node2541
theorem valid2542 : node2542.valid ![0,0,2,1,1,0,0,0] ![5,0,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2540,valid2541⟩
def node2543 : Tree := .branch 4 1 node2523 node2542
theorem valid2543 : node2543.valid ![0,0,2,1,0,0,0,0] ![5,0,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2523,valid2542⟩
def node2544 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r239))) (.bad r100)) (.bad r313)))
theorem valid2544 : node2544.valid ![0,0,2,2,0,0,0,0] ![0,0,2,2,0,4,3,3]=true := by decide +kernel
def node2545 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r239))) (.bad r100)) (.bad r313))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67)))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r314))) (.bad r239))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239)))) (.bad r100)) (.bad r313))))
theorem valid2545 : node2545.valid ![1,0,2,2,0,0,0,0] ![5,0,2,2,0,4,3,3]=true := by decide +kernel
def node2546 : Tree := .branch 0 1 node2544 node2545
theorem valid2546 : node2546.valid ![0,0,2,2,0,0,0,0] ![5,0,2,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2544,valid2545⟩
def node2547 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r242))) (.bad r316))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r244))) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r245))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r247))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r321))) (.bad r246))) (.bad r117)) (.bad r115)) (.bad r319))) (.bad r111)))
theorem valid2547 : node2547.valid ![0,0,2,2,1,0,0,0] ![0,0,2,2,6,3,3,2]=true := by decide +kernel
def node2548 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r242))) (.bad r316))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r242))) (.bad r316))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r316)))))
theorem valid2548 : node2548.valid ![1,0,2,2,1,0,0,0] ![5,0,2,2,1,3,3,2]=true := by decide +kernel
def node2549 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r320))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r321))) (.bad r246))) (.bad r117)) (.bad r115)) (.bad r319)))
theorem valid2549 : node2549.valid ![1,0,2,2,2,0,0,0] ![1,0,2,2,6,3,2,2]=true := by decide +kernel
def node2550 : Tree := (.branch 4 3 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 5 2 (.branch 7 1 .skip (.bad r113)) (.bad r318))) (.bad r112)) (.bad r243)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.bad r320))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r247))) (.branch 4 5 (.branch 7 1 .skip (.bad r119)) (.bad r321))) (.bad r246))) (.branch 4 6 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r321)))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r320))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r4365))) (.bad r117)) (.bad r115)) (.bad r319)))
theorem valid2550 : node2550.valid ![2,0,2,2,2,0,0,0] ![5,0,2,2,6,3,2,2]=true := by decide +kernel
def node2551 : Tree := .branch 0 2 node2549 node2550
theorem valid2551 : node2551.valid ![1,0,2,2,2,0,0,0] ![5,0,2,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2549,valid2550⟩
def node2552 : Tree := (.bad r111)
theorem valid2552 : node2552.valid ![1,0,2,2,2,0,3,0] ![5,0,2,2,6,3,3,2]=true := by decide +kernel
def node2553 : Tree := .branch 6 3 node2551 node2552
theorem valid2553 : node2553.valid ![1,0,2,2,2,0,0,0] ![5,0,2,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2551,valid2552⟩
def node2554 : Tree := .branch 4 2 node2548 node2553
theorem valid2554 : node2554.valid ![1,0,2,2,1,0,0,0] ![5,0,2,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2548,valid2553⟩
def node2555 : Tree := .branch 0 1 node2547 node2554
theorem valid2555 : node2555.valid ![0,0,2,2,1,0,0,0] ![5,0,2,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2547,valid2554⟩
def node2556 : Tree := (.bad r317)
theorem valid2556 : node2556.valid ![0,0,2,2,1,4,0,0] ![5,0,2,2,6,4,3,2]=true := by decide +kernel
def node2557 : Tree := .branch 5 4 node2555 node2556
theorem valid2557 : node2557.valid ![0,0,2,2,1,0,0,0] ![5,0,2,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2555,valid2556⟩
def node2558 : Tree := (.bad r105)
theorem valid2558 : node2558.valid ![0,0,2,2,1,0,0,3] ![5,0,2,2,6,4,3,3]=true := by decide +kernel
def node2559 : Tree := .branch 7 3 node2557 node2558
theorem valid2559 : node2559.valid ![0,0,2,2,1,0,0,0] ![5,0,2,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2557,valid2558⟩
def node2560 : Tree := .branch 4 1 node2546 node2559
theorem valid2560 : node2560.valid ![0,0,2,2,0,0,0,0] ![5,0,2,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2546,valid2559⟩
def node2561 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r252)) (.bad r325))) (.bad r324))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r137)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r256)) (.bad r328))) (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r255))) (.bad r139)) (.bad r327))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid2561 : node2561.valid ![0,0,2,3,0,0,0,0] ![0,0,2,3,5,4,3,2]=true := by decide +kernel
def node2562 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 5 3 (.branch 7 1 .skip (.bad r128)) (.bad r323))) (.bad r127)) (.bad r249)))) (.bad r126))))
theorem valid2562 : node2562.valid ![1,0,2,3,0,0,0,0] ![5,0,2,3,0,4,3,2]=true := by decide +kernel
def node2563 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r252)) (.bad r325))) (.bad r324))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r137)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r256)) (.bad r328))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r255))) (.bad r139)) (.bad r327))) (.bad r254)) (.bad r253)))
theorem valid2563 : node2563.valid ![1,0,2,3,1,0,0,0] ![1,0,2,3,5,3,2,2]=true := by decide +kernel
def node2564 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r325))) (.bad r132)) (.bad r324))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r325))) (.bad r132)) (.bad r324))))
theorem valid2564 : node2564.valid ![2,0,2,3,1,0,0,0] ![5,0,2,3,1,3,2,2]=true := by decide +kernel
def node2565 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r328))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r255))) (.bad r139)) (.bad r327))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r256))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r328))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r255)) (.bad r4366))) (.bad r139)) (.bad r327)))) (.bad r254)) (.bad r253))
theorem valid2565 : node2565.valid ![2,0,2,3,2,0,0,0] ![5,0,2,3,5,3,2,2]=true := by decide +kernel
def node2566 : Tree := .branch 4 2 node2564 node2565
theorem valid2566 : node2566.valid ![2,0,2,3,1,0,0,0] ![5,0,2,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2564,valid2565⟩
def node2567 : Tree := .branch 0 2 node2563 node2566
theorem valid2567 : node2567.valid ![1,0,2,3,1,0,0,0] ![5,0,2,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2563,valid2566⟩
def node2568 : Tree := (.bad r134)
theorem valid2568 : node2568.valid ![1,0,2,3,1,4,0,0] ![5,0,2,3,5,4,2,2]=true := by decide +kernel
def node2569 : Tree := .branch 5 4 node2567 node2568
theorem valid2569 : node2569.valid ![1,0,2,3,1,0,0,0] ![5,0,2,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2567,valid2568⟩
def node2570 : Tree := (.bad r251)
theorem valid2570 : node2570.valid ![1,0,2,3,1,0,3,0] ![5,0,2,3,5,4,3,2]=true := by decide +kernel
def node2571 : Tree := .branch 6 3 node2569 node2570
theorem valid2571 : node2571.valid ![1,0,2,3,1,0,0,0] ![5,0,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2569,valid2570⟩
def node2572 : Tree := .branch 4 1 node2562 node2571
theorem valid2572 : node2572.valid ![1,0,2,3,0,0,0,0] ![5,0,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2562,valid2571⟩
def node2573 : Tree := .branch 0 1 node2561 node2572
theorem valid2573 : node2573.valid ![0,0,2,3,0,0,0,0] ![5,0,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2561,valid2572⟩
def node2574 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r330))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r264))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r334))) (.branch 5 1 (.branch 7 1 .skip (.bad r154)) (.bad r333))) (.bad r262))) (.bad r332)) (.bad r331)))
theorem valid2574 : node2574.valid ![0,0,2,4,0,0,0,0] ![0,0,2,4,4,3,2,2]=true := by decide +kernel
def node2575 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r330))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.bad r261))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r157))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r334))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r333))) (.bad r262))) (.bad r332)) (.bad r331)))
theorem valid2575 : node2575.valid ![1,0,2,4,0,0,0,0] ![1,0,2,4,4,3,2,2]=true := by decide +kernel
def node2576 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r330))) (.bad r259))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r330))) (.bad r259))))
theorem valid2576 : node2576.valid ![2,0,2,4,0,0,0,0] ![5,0,2,4,0,3,2,2]=true := by decide +kernel
def node2577 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r261))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r264)))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r334))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r333))) (.bad r262))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r334))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r4368))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r333))) (.bad r262)) (.bad r4367)))) (.bad r332)) (.bad r331))
theorem valid2577 : node2577.valid ![2,0,2,4,1,0,0,0] ![5,0,2,4,4,3,2,2]=true := by decide +kernel
def node2578 : Tree := .branch 4 1 node2576 node2577
theorem valid2578 : node2578.valid ![2,0,2,4,0,0,0,0] ![5,0,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2576,valid2577⟩
def node2579 : Tree := .branch 0 2 node2575 node2578
theorem valid2579 : node2579.valid ![1,0,2,4,0,0,0,0] ![5,0,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2575,valid2578⟩
def node2580 : Tree := .branch 0 1 node2574 node2579
theorem valid2580 : node2580.valid ![0,0,2,4,0,0,0,0] ![5,0,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2574,valid2579⟩
def node2581 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r336))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338))) (.branch 7 1 (.branch 4 3 (.branch 5 2 .skip (.bad r167)) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r337)))
theorem valid2581 : node2581.valid ![0,0,2,5,0,0,0,0] ![0,0,2,5,3,3,2,2]=true := by decide +kernel
def node2582 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r175))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r341))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r343))) (.branch 4 2 (.branch 6 1 .skip (.bad r272)) (.bad r344))) (.bad r179)) (.bad r342))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r347)) (.bad r348))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r277)) (.bad r276)) (.bad r345))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r203))) (.branch 3 9 (.branch 6 1 .skip (.bad r194)) (.bad r351))) (.branch 3 9 (.branch 6 1 .skip (.bad r280)) (.bad r352))) (.bad r350)) (.bad r349))) (.bad r278)) (.bad r275)) (.bad r346))) (.bad r271)) (.bad r270))
theorem valid2582 : node2582.valid ![0,0,2,6,0,0,0,0] ![0,0,2,10,3,3,2,2]=true := by decide +kernel
def node2583 : Tree := .branch 3 6 node2581 node2582
theorem valid2583 : node2583.valid ![0,0,2,5,0,0,0,0] ![0,0,2,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2581,valid2582⟩
def node2584 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r336))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r339))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r338))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r337)))
theorem valid2584 : node2584.valid ![1,0,2,5,0,0,0,0] ![1,0,2,5,3,3,2,2]=true := by decide +kernel
def node2585 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r341))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r343))) (.branch 4 2 (.branch 7 1 .skip (.bad r180)) (.bad r344))) (.bad r179)) (.bad r342))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 4 1 .skip (.bad r352))) (.branch 3 8 (.branch 4 1 .skip (.bad r347)) (.bad r349))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r348))) (.branch 6 1 (.branch 7 1 (.branch 3 9 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r277)) (.bad r281))) (.bad r351)) (.bad r276)) (.bad r345))) (.bad r278)) (.bad r275)) (.bad r346))) (.bad r271)) (.bad r270))
theorem valid2585 : node2585.valid ![1,0,2,6,0,0,0,0] ![1,0,2,9,3,3,2,2]=true := by decide +kernel
def node2586 : Tree := .branch 3 6 node2584 node2585
theorem valid2586 : node2586.valid ![1,0,2,5,0,0,0,0] ![1,0,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2584,valid2585⟩
def node2587 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r336))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r268))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r338))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r337)))
theorem valid2587 : node2587.valid ![2,0,2,5,0,0,0,0] ![2,0,2,5,3,3,2,2]=true := by decide +kernel
def node2588 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r164))) (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r336))) (.bad r163)) (.bad r265))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r338)) (.bad r4371))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r4370))) (.bad r166)) (.bad r337))) (.bad r4369))
theorem valid2588 : node2588.valid ![3,0,2,5,0,0,0,0] ![5,0,2,5,3,3,2,2]=true := by decide +kernel
def node2589 : Tree := .branch 0 3 node2587 node2588
theorem valid2589 : node2589.valid ![2,0,2,5,0,0,0,0] ![5,0,2,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2587,valid2588⟩
def node2590 : Tree := (.branch 3 7 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r179)) (.bad r272)) (.bad r343))) (.bad r342))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r176)) (.bad r180))) (.bad r273)) (.bad r341))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 8 .skip (.bad r350))) (.branch 3 8 (.branch 4 1 .skip (.bad r347)) (.bad r349))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r348)) (.bad r3543))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345)) (.bad r3542))) (.bad r275)) (.bad r346)))
theorem valid2590 : node2590.valid ![2,0,2,6,0,0,0,0] ![2,0,2,9,2,2,2,1]=true := by decide +kernel
def node2591 : Tree := (.branch 6 2 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r342)) (.bad r344)))) (.branch 5 1 (.branch 4 2 .skip (.bad r273)) (.bad r4373))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r272))) (.bad r343)) (.bad r341))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r350)) (.bad r352)))) (.branch 3 8 (.branch 4 1 .skip (.bad r347)) (.bad r349))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r348)) (.bad r3543))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r351)) (.bad r276)) (.bad r345)) (.bad r3542))) (.bad r346))) (.bad r4372))
theorem valid2591 : node2591.valid ![3,0,2,6,0,0,0,0] ![5,0,2,9,2,2,2,1]=true := by decide +kernel
def node2592 : Tree := .branch 0 3 node2590 node2591
theorem valid2592 : node2592.valid ![2,0,2,6,0,0,0,0] ![5,0,2,9,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2590,valid2591⟩
def node2593 : Tree := (.bad r271)
theorem valid2593 : node2593.valid ![2,0,2,6,0,3,0,0] ![5,0,2,9,2,3,2,1]=true := by decide +kernel
def node2594 : Tree := .branch 5 3 node2592 node2593
theorem valid2594 : node2594.valid ![2,0,2,6,0,0,0,0] ![5,0,2,9,2,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2592,valid2593⟩
def node2595 : Tree := (.bad r3541)
theorem valid2595 : node2595.valid ![2,0,2,6,3,0,0,0] ![5,0,2,9,3,3,2,1]=true := by decide +kernel
def node2596 : Tree := .branch 4 3 node2594 node2595
theorem valid2596 : node2596.valid ![2,0,2,6,0,0,0,0] ![5,0,2,9,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2594,valid2595⟩
def node2597 : Tree := (.bad r270)
theorem valid2597 : node2597.valid ![2,0,2,6,0,0,0,2] ![5,0,2,9,3,3,2,2]=true := by decide +kernel
def node2598 : Tree := .branch 7 2 node2596 node2597
theorem valid2598 : node2598.valid ![2,0,2,6,0,0,0,0] ![5,0,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2596,valid2597⟩
def node2599 : Tree := .branch 3 6 node2589 node2598
theorem valid2599 : node2599.valid ![2,0,2,5,0,0,0,0] ![5,0,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2589,valid2598⟩
def node2600 : Tree := .branch 0 2 node2586 node2599
theorem valid2600 : node2600.valid ![1,0,2,5,0,0,0,0] ![5,0,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2586,valid2599⟩
def node2601 : Tree := (.bad r2604)
theorem valid2601 : node2601.valid ![1,0,2,10,0,0,0,0] ![5,0,2,10,3,3,2,2]=true := by decide +kernel
def node2602 : Tree := .branch 3 10 node2600 node2601
theorem valid2602 : node2602.valid ![1,0,2,5,0,0,0,0] ![5,0,2,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2600,valid2601⟩
def node2603 : Tree := .branch 0 1 node2583 node2602
theorem valid2603 : node2603.valid ![0,0,2,5,0,0,0,0] ![5,0,2,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2583,valid2602⟩
def node2604 : Tree := (.bad r340)
theorem valid2604 : node2604.valid ![0,0,2,5,4,0,0,0] ![5,0,2,10,4,3,2,2]=true := by decide +kernel
def node2605 : Tree := .branch 4 4 node2603 node2604
theorem valid2605 : node2605.valid ![0,0,2,5,0,0,0,0] ![5,0,2,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2603,valid2604⟩
def node2606 : Tree := .branch 3 5 node2580 node2605
theorem valid2606 : node2606.valid ![0,0,2,4,0,0,0,0] ![5,0,2,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2580,valid2605⟩
def node2607 : Tree := (.bad r335)
theorem valid2607 : node2607.valid ![0,0,2,4,5,0,0,0] ![5,0,2,10,5,3,2,2]=true := by decide +kernel
def node2608 : Tree := .branch 4 5 node2606 node2607
theorem valid2608 : node2608.valid ![0,0,2,4,0,0,0,0] ![5,0,2,10,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2606,valid2607⟩
def node2609 : Tree := (.bad r260)
theorem valid2609 : node2609.valid ![0,0,2,4,0,4,0,0] ![5,0,2,10,5,4,2,2]=true := by decide +kernel

end
end Profile61

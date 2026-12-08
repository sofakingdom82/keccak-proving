import Bounds51
import Boxes51Part35
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1474 : Tree 2893 209 := (.branch 0 1 (.branch 2 1 (.branch 3 2 (.branch 5 3 (.branch 6 1 .skip (.bad 2575)) (.bad 2614)) (.bad 2613)) (.bad 2612)) (.bad 2611))
theorem node1474_ok : node1474.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 4 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2)=true := by decide +kernel

def node1472 : Tree 2893 209 := .branch 1 9 node1473 node1474
theorem node1472_ok : node1472.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1473_ok,node1474_ok⟩

def node1466 : Tree 2893 209 := .branch 4 1 node1467 node1472
theorem node1466_ok : node1466.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1467_ok,node1472_ok⟩

def node1475 : Tree 2893 209 := (.branch 5 3 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 4 1 (.branch 6 1 (.branch 3 4 (.branch 2 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 6 .skip (.bad 2631)))) (.branch 1 6 (.branch 1 1 .skip (.branch 1 5 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 4 .skip (.bad 2633))) (.branch 1 3 .skip (.bad 2634))))) (.branch 0 1 (.branch 2 2 .skip (.bad 2628)) (.bad 2632)))) (.branch 0 1 (.branch 2 2 .skip (.bad 2628)) (.bad 2632)))) (.branch 1 1 .skip (.branch 1 6 (.branch 1 5 (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 4 .skip (.bad 2636))) (.branch 1 3 .skip (.bad 2637)))) (.branch 1 2 .skip (.branch 1 3 (.branch 2 1 .skip (.bad 2638)) (.bad 2635)))) (.bad 2565)) (.bad 2556)) (.bad 2556)))) (.bad 2573)) (.branch 2 1 (.branch 3 4 (.branch 6 1 (.branch 1 3 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 2629)) (.bad 2639))) (.bad 2575)) (.bad 2574)) (.bad 2630))) (.bad 2555)) (.bad 2555)) (.bad 2555)) (.bad 1239))
theorem node1475_ok : node1475.valid bad endpoint (put (put (put lower 3 1) 5 2) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2)=true := by decide +kernel

def node1465 : Tree 2893 209 := .branch 3 3 node1466 node1475
theorem node1465_ok : node1465.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2)=true := Bool.and_eq_true_iff.mpr ⟨node1466_ok,node1475_ok⟩

def node1482 : Tree 2893 209 := (.branch 1 6 (.branch 1 5 (.branch 3 3 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 2 5 .skip (.branch 3 2 .skip (.bad 2647)))) (.branch 3 2 (.branch 0 1 .skip (.branch 2 5 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 4 .skip (.branch 0 5 (.row 194) (.bad 2651)))))) (.branch 0 5 (.branch 1 3 .skip (.bad 2650)) (.bad 2648)))) (.branch 2 4 (.branch 1 4 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 2654))) (.branch 0 1 .skip (.bad 2652))) (.branch 0 3 (.branch 1 3 (.branch 2 5 .skip (.bad 2649)) (.bad 2655)) (.bad 2653))))) (.bad 2568)) (.branch 2 4 (.branch 1 2 (.branch 6 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2657))) (.bad 2573)) (.branch 0 1 (.branch 1 3 (.branch 6 1 .skip (.bad 2573)) (.bad 2641)) (.bad 2656))) (.bad 2564))) (.branch 2 4 (.branch 3 3 (.branch 0 5 (.branch 3 2 (.branch 6 1 .skip (.bad 2568)) (.branch 0 1 (.branch 6 1 .skip (.bad 2593)) (.bad 2652))) (.bad 2640)) (.bad 2641)) (.bad 2577))) (.branch 2 4 (.branch 0 3 (.branch 3 2 (.branch 6 1 .skip (.bad 2568)) (.bad 2584)) (.bad 2646)) (.bad 2577)))
theorem node1482_ok : node1482.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7) 1 6) 4 0) 5 2)=true := by decide +kernel

def node1483 : Tree 2893 209 := (.branch 2 4 (.branch 3 2 (.branch 1 3 (.branch 6 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 2659))) (.bad 1240)) (.branch 0 1 (.branch 1 4 (.branch 6 1 .skip (.bad 1240)) (.bad 2643)) (.bad 2658))) (.bad 2601)) (.bad 1238))
theorem node1483_ok : node1483.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7) 1 6) 4 0)=true := by decide +kernel

def node1481 : Tree 2893 209 := .branch 5 3 node1482 node1483
theorem node1481_ok : node1481.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7) 1 6) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1482_ok,node1483_ok⟩

def node1484 : Tree 2893 209 := (.branch 3 2 (.branch 5 3 (.branch 2 5 (.branch 1 6 (.branch 1 5 (.branch 1 4 (.branch 6 1 (.branch 0 5 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2660))) (.branch 1 2 .skip (.bad 2662)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 4 .skip (.bad 2663)) (.bad 2661)))) (.bad 2575)) (.bad 2642)) (.bad 2642)) (.bad 2642)) (.bad 2566)) (.bad 2615)) (.bad 2644))
theorem node1484_ok : node1484.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7) 1 6)=true := by decide +kernel

def node1480 : Tree 2893 209 := .branch 4 1 node1481 node1484
theorem node1480_ok : node1480.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node1481_ok,node1484_ok⟩

def node1485 : Tree 2893 209 := (.branch 0 1 (.branch 2 4 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 .skip (.bad 2568)) (.bad 2643)) (.bad 2642)) (.bad 2584)) (.bad 2577)) (.bad 2645))
theorem node1485_ok : node1485.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7)=true := by decide +kernel

def node1479 : Tree 2893 209 := .branch 1 7 node1480 node1485
theorem node1479_ok : node1479.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1480_ok,node1485_ok⟩

def node1486 : Tree 2893 209 := (.bad 2580)
theorem node1486_ok : node1486.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8)=true := by decide +kernel

def node1478 : Tree 2893 209 := .branch 1 8 node1479 node1486
theorem node1478_ok : node1478.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1479_ok,node1486_ok⟩

def node1487 : Tree 2893 209 := (.bad 2580)
theorem node1487_ok : node1487.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3)=true := by decide +kernel

def node1477 : Tree 2893 209 := .branch 1 9 node1478 node1487
theorem node1477_ok : node1477.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1478_ok,node1487_ok⟩

def node1488 : Tree 2893 209 := (.bad 2565)
theorem node1488_ok : node1488.valid bad endpoint (put (put (put (put lower 3 1) 5 2) 2 3) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0)=true := by decide +kernel

def node1476 : Tree 2893 209 := .branch 3 4 node1477 node1488
theorem node1476_ok : node1476.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1477_ok,node1488_ok⟩

def node1464 : Tree 2893 209 := .branch 2 3 node1465 node1476
theorem node1464_ok : node1464.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1465_ok,node1476_ok⟩

def node1489 : Tree 2893 209 := (.bad 78)
theorem node1489_ok : node1489.valid bad endpoint (put (put (put lower 3 1) 5 2) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5)=true := by decide +kernel

def node1463 : Tree 2893 209 := .branch 12 1 node1464 node1489
theorem node1463_ok : node1463.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1464_ok,node1489_ok⟩

def node1490 : Tree 2893 209 := (.branch 1 5 (.branch 1 2 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 12 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2664))) (.bad 78)) (.bad 2568)) (.bad 1238)) (.bad 2566)) (.bad 2563)) (.bad 2553)) (.bad 2553))
theorem node1490_ok : node1490.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9)=true := by decide +kernel

def node1462 : Tree 2893 209 := .branch 2 6 node1463 node1490
theorem node1462_ok : node1462.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1463_ok,node1490_ok⟩

def node1491 : Tree 2893 209 := (.branch 2 3 (.branch 0 3 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 0 2 (.branch 2 2 (.branch 12 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2665))) (.bad 78)) (.bad 2581)) .skip) (.bad 2559)) (.bad 1237)) (.bad 2557)) (.bad 2554)) .skip) (.bad 2580))
theorem node1491_ok : node1491.valid bad endpoint (put (put (put lower 3 1) 5 2) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1)=true := by decide +kernel

def node1461 : Tree 2893 209 := .branch 1 10 node1462 node1491
theorem node1461_ok : node1461.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1462_ok,node1491_ok⟩

def node1492 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 5 3 (.branch 6 1 (.branch 2 2 (.branch 1 5 (.branch 12 1 (.branch 0 3 .skip (.branch 1 4 (.branch 1 3 .skip (.branch 2 1 .skip (.bad 2669))) (.branch 2 1 .skip (.bad 2668)))) (.bad 78)) (.branch 0 3 (.branch 1 6 (.branch 2 1 (.branch 12 1 .skip (.bad 78)) (.bad 2667)) (.bad 2558)) (.bad 2666))) (.bad 2567)) (.bad 166)) (.bad 138)) (.bad 2570)) (.bad 2567))
theorem node1492_ok : node1492.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0)=true := by decide +kernel

def node1460 : Tree 2893 209 := .branch 4 2 node1461 node1492
theorem node1460_ok : node1460.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1461_ok,node1492_ok⟩

def node1493 : Tree 2893 209 := (.branch 3 2 (.branch 2 3 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 2 2 (.branch 1 10 (.branch 1 9 (.branch 12 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 2672))) (.branch 0 5 (.branch 1 7 (.branch 2 1 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 2671))) (.branch 0 1 .skip (.bad 2673))) (.bad 2560)) (.bad 2670)))) (.bad 1162)) (.bad 2560)) (.bad 2560)) (.bad 2569)) (.bad 150)) (.bad 82)) (.bad 2576)) (.bad 2569)) (.bad 2571))
theorem node1493_ok : node1493.valid bad endpoint (put (put (put lower 3 1) 5 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6)=true := by decide +kernel

def node1459 : Tree 2893 209 := .branch 7 1 node1460 node1493
theorem node1459_ok : node1459.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1460_ok,node1493_ok⟩

def node1494 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 .skip (.bad 78)) (.bad 2569)) (.bad 2568)) (.bad 1238)) (.bad 2566)) (.bad 2563)) (.bad 2579)) (.bad 2578))
theorem node1494_ok : node1494.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7)=true := by decide +kernel

def node1458 : Tree 2893 209 := .branch 2 7 node1459 node1494
theorem node1458_ok : node1458.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node1459_ok,node1494_ok⟩

def node1495 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.row 195) (.bad 78)) (.bad 2569)) (.bad 2568)) (.bad 1238)) (.bad 2566)) (.bad 2563)) (.bad 2579)) (.bad 2578))
theorem node1495_ok : node1495.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8)=true := by decide +kernel

def node1457 : Tree 2893 209 := .branch 2 8 node1458 node1495
theorem node1457_ok : node1457.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node1458_ok,node1495_ok⟩

def node1496 : Tree 2893 209 := (.bad 15)
theorem node1496_ok : node1496.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9)=true := by decide +kernel

def node1456 : Tree 2893 209 := .branch 2 9 node1457 node1496
theorem node1456_ok : node1456.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node1457_ok,node1496_ok⟩

def node1497 : Tree 2893 209 := (.bad 15)
theorem node1497_ok : node1497.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10)=true := by decide +kernel

def node1455 : Tree 2893 209 := .branch 2 10 node1456 node1497
theorem node1455_ok : node1455.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node1456_ok,node1497_ok⟩

def node1498 : Tree 2893 209 := (.bad 15)
theorem node1498_ok : node1498.valid bad endpoint (put (put (put lower 3 1) 5 2) 2 11) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2)=true := by decide +kernel

def node1454 : Tree 2893 209 := .branch 2 11 node1455 node1498
theorem node1454_ok : node1454.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1455_ok,node1498_ok⟩

def node1499 : Tree 2893 209 := (.bad 1216)
theorem node1499_ok : node1499.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3)=true := by decide +kernel
end Exhaustive51

import Bounds51
import Boxes51Part35
import Boxes51Part36
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1453 : Tree 2893 209 := .branch 4 3 node1454 node1499
theorem node1453_ok : node1453.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node1454_ok,node1499_ok⟩

def node1500 : Tree 2893 209 := (.bad 66)
theorem node1500_ok : node1500.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0)=true := by decide +kernel

def node1452 : Tree 2893 209 := .branch 4 4 node1453 node1500
theorem node1452_ok : node1452.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1453_ok,node1500_ok⟩

def node1501 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2561)) (.branch 0 3 (.branch 1 6 .skip (.bad 2675)) (.bad 2674)))) (.bad 109)) (.bad 177)) (.bad 151)) (.bad 83)) (.bad 159)) (.bad 2572)) (.bad 2562))
theorem node1501_ok : node1501.valid bad endpoint (put (put (put lower 3 1) 5 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1)=true := by decide +kernel

def node1451 : Tree 2893 209 := .branch 8 1 node1452 node1501
theorem node1451_ok : node1451.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1452_ok,node1501_ok⟩

def node1502 : Tree 2893 209 := (.bad 75)
theorem node1502_ok : node1502.valid bad endpoint (put (put (put lower 3 1) 5 2) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1450 : Tree 2893 209 := .branch 6 2 node1451 node1502
theorem node1450_ok : node1450.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1451_ok,node1502_ok⟩

def node1503 : Tree 2893 209 := (.bad 77)
theorem node1503_ok : node1503.valid bad endpoint (put (put (put lower 3 1) 5 2) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0)=true := by decide +kernel

def node1449 : Tree 2893 209 := .branch 11 1 node1450 node1503
theorem node1449_ok : node1449.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1450_ok,node1503_ok⟩

def node1504 : Tree 2893 209 := (.bad 1223)
theorem node1504_ok : node1504.valid bad endpoint (put (put (put lower 3 1) 5 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0)=true := by decide +kernel

def node1448 : Tree 2893 209 := .branch 10 1 node1449 node1504
theorem node1448_ok : node1448.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1449_ok,node1504_ok⟩

def node1505 : Tree 2893 209 := (.bad 1222)
theorem node1505_ok : node1505.valid bad endpoint (put (put (put lower 3 1) 5 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4)=true := by decide +kernel

def node1447 : Tree 2893 209 := .branch 9 1 node1448 node1505
theorem node1447_ok : node1447.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node1448_ok,node1505_ok⟩

def node719 : Tree 2893 209 := .branch 5 2 node720 node1447
theorem node719_ok : node719.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node720_ok,node1447_ok⟩

def node1529 : Tree 2893 209 := (.branch 0 1 (.branch 1 7 .skip (.branch 2 1 .skip (.branch 3 6 .skip (.bad 2697)))) (.branch 1 1 .skip (.branch 1 4 .skip (.branch 0 5 (.branch 3 6 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 2 1 .skip (.bad 2698)))) (.branch 1 6 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 1 .skip (.bad 2703)))) (.branch 0 4 (.branch 2 1 (.branch 0 2 .skip (.branch 1 7 .skip (.bad 2699))) (.bad 2702)) (.bad 2700)))) (.branch 3 6 (.branch 1 6 .skip (.branch 2 1 .skip (.bad 2705))) (.branch 1 5 (.branch 2 1 .skip (.bad 2701)) (.bad 2704)))))))
theorem node1529_ok : node1529.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6) 2 3) 6 0) 2 1)=true := by decide +kernel

def node1530 : Tree 2893 209 := (.branch 1 4 (.branch 3 6 (.branch 0 5 .skip (.branch 1 3 .skip (.branch 2 3 .skip (.bad 2709)))) (.branch 0 5 (.branch 0 1 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 1 3 .skip (.row 196))) (.branch 1 2 .skip (.bad 2711)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 3 .skip (.bad 2712)) (.bad 2710))))) (.branch 0 5 (.branch 1 7 (.branch 3 6 (.branch 0 2 (.branch 1 5 .skip (.branch 2 3 .skip (.branch 0 1 (.branch 1 6 .skip (.bad 2696)) (.bad 2715)))) (.branch 1 5 (.branch 0 3 .skip (.branch 2 3 .skip (.branch 0 4 (.row 197) (.bad 2709)))) (.branch 1 6 (.branch 0 4 (.branch 2 3 .skip (.bad 2715)) (.bad 2714)) (.bad 2713)))) (.bad 2708)) (.branch 0 1 (.branch 2 3 (.branch 3 6 (.row 198) (.bad 2708)) (.bad 2696)) (.bad 2706))) (.bad 2707)))
theorem node1530_ok : node1530.valid bad endpoint (put (put (put lower 3 1) 3 5) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6) 2 3) 6 0)=true := by decide +kernel

def node1528 : Tree 2893 209 := .branch 2 2 node1529 node1530
theorem node1528_ok : node1528.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6) 2 3) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1529_ok,node1530_ok⟩

def node1531 : Tree 2893 209 := (.branch 1 4 (.branch 2 1 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 3 6 .skip (.bad 2720)))) (.branch 2 3 (.branch 3 6 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2721))) (.branch 1 2 .skip (.bad 2723)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 2 .skip (.bad 2724)) (.bad 2722)))) (.bad 2719)) (.bad 2692))) (.branch 2 1 (.branch 1 5 (.branch 0 5 (.branch 3 6 .skip (.bad 2718)) (.bad 2716)) (.branch 0 1 (.branch 1 7 (.branch 3 6 .skip (.bad 2718)) (.bad 2691)) (.bad 2725))) (.bad 2717)))
theorem node1531_ok : node1531.valid bad endpoint (put (put (put lower 3 1) 3 5) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6) 2 3)=true := by decide +kernel

def node1527 : Tree 2893 209 := .branch 6 1 node1528 node1531
theorem node1527_ok : node1527.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1528_ok,node1531_ok⟩

def node1532 : Tree 2893 209 := (.branch 1 4 (.branch 1 3 (.branch 3 6 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 2 .skip (.branch 0 5 (.row 199) (.bad 2727))))) (.bad 2692)) (.branch 0 3 (.branch 1 1 (.branch 6 1 .skip (.bad 2719)) (.bad 2728)) (.bad 2726))) (.bad 2695)) (.bad 2695))
theorem node1532_ok : node1532.valid bad endpoint (put (put (put lower 3 1) 3 5) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6)=true := by decide +kernel

def node1526 : Tree 2893 209 := .branch 2 4 node1527 node1532
theorem node1526_ok : node1526.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0) 3 6)=true := Bool.and_eq_true_iff.mpr ⟨node1527_ok,node1532_ok⟩

def node1533 : Tree 2893 209 := (.branch 1 7 (.branch 1 6 (.branch 1 5 (.branch 2 4 (.branch 2 3 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 2 2 .skip (.bad 2733)))) (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 4 .skip (.branch 1 4 .skip (.row 200))) (.branch 1 3 .skip (.bad 2735)))) (.branch 1 3 (.branch 2 1 .skip (.bad 2734)) (.bad 2730))) (.bad 2732))) (.bad 38)) (.branch 0 1 (.branch 1 1 (.branch 6 1 .skip (.bad 38)) (.bad 2731)) (.bad 2729))) (.branch 0 1 (.branch 1 1 (.branch 6 1 (.row 201) (.bad 38)) (.bad 2731)) (.bad 2729))) (.bad 2676)) (.bad 2676)) (.bad 2676))
theorem node1533_ok : node1533.valid bad endpoint (put (put (put lower 3 1) 3 5) 3 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0)=true := by decide +kernel

def node1525 : Tree 2893 209 := .branch 3 7 node1526 node1533
theorem node1525_ok : node1525.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1526_ok,node1533_ok⟩

def node1534 : Tree 2893 209 := (.branch 3 7 (.branch 2 4 (.branch 1 7 (.branch 1 6 (.branch 6 1 (.branch 1 3 (.branch 2 2 (.branch 0 3 .skip (.branch 2 1 .skip (.branch 1 1 .skip (.branch 3 6 .skip (.bad 2743))))) (.branch 3 6 (.branch 0 3 (.branch 1 2 .skip (.branch 2 3 .skip (.bad 2741))) (.branch 1 2 (.branch 2 3 .skip (.bad 2740)) (.bad 2744))) (.bad 2739))) (.branch 3 6 (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 2742))) (.branch 1 4 .skip (.bad 2748)))) (.branch 1 4 (.branch 2 1 .skip (.bad 2746)) (.bad 2736))) (.bad 2737)) (.branch 1 4 (.branch 0 3 (.branch 2 1 .skip (.bad 2747)) (.bad 2745)) (.bad 2738)))) (.bad 2690)) (.bad 2688)) (.bad 2688)) (.bad 2689)) (.bad 35))
theorem node1534_ok : node1534.valid bad endpoint (put (put (put lower 3 1) 3 5) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0)=true := by decide +kernel

def node1524 : Tree 2893 209 := .branch 5 1 node1525 node1534
theorem node1524_ok : node1524.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1525_ok,node1534_ok⟩

def node1538 : Tree 2893 209 := (.branch 3 7 (.branch 1 6 (.branch 1 5 (.branch 2 3 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 2 2 .skip (.branch 3 6 .skip (.bad 2763)))) (.branch 3 6 (.branch 0 1 .skip (.branch 2 2 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 1 .skip (.branch 0 5 (.row 202) (.bad 2767)))))) (.branch 0 5 (.branch 1 3 .skip (.bad 2766)) (.bad 2764)))) (.branch 2 1 (.branch 1 4 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 2770))) (.branch 0 1 .skip (.bad 2768))) (.branch 0 3 (.branch 1 3 (.branch 2 2 .skip (.bad 2765)) (.bad 2771)) (.bad 2769))))) (.bad 2685)) (.branch 1 2 (.branch 3 6 (.branch 6 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2772))) (.bad 2685)) (.bad 2758)) (.bad 2760))) (.branch 2 1 (.branch 0 5 (.branch 3 6 (.branch 6 1 .skip (.bad 2685)) (.branch 0 1 (.branch 6 1 .skip (.bad 2685)) (.bad 2768))) (.bad 2762)) (.bad 2754))) (.branch 0 3 (.branch 2 1 (.branch 3 6 (.branch 6 1 .skip (.bad 2685)) (.bad 2755)) (.bad 2754)) (.bad 2761))) (.branch 1 3 (.branch 2 1 (.branch 0 3 (.branch 6 1 .skip (.bad 2685)) (.branch 1 1 (.branch 6 1 .skip (.bad 2685)) (.bad 2773))) (.bad 2756)) (.bad 2752)))
theorem node1538_ok : node1538.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 5 0) 2 3) 1 6)=true := by decide +kernel

def node1539 : Tree 2893 209 := (.branch 0 1 (.branch 2 1 (.branch 3 6 (.branch 6 1 .skip (.bad 2685)) (.bad 2755)) (.bad 2754)) (.bad 2749))
theorem node1539_ok : node1539.valid bad endpoint (put (put (put (put lower 3 1) 3 5) 4 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 5 0) 2 3)=true := by decide +kernel

def node1537 : Tree 2893 209 := .branch 1 7 node1538 node1539
theorem node1537_ok : node1537.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 5 0) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1538_ok,node1539_ok⟩

def node1540 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 3 6 (.branch 6 1 .skip (.bad 2685)) (.bad 2758)) (.bad 2751)) (.bad 2750))
theorem node1540_ok : node1540.valid bad endpoint (put (put (put (put lower 3 1) 3 5) 4 1) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 5 0)=true := by decide +kernel

def node1536 : Tree 2893 209 := .branch 2 4 node1537 node1540
theorem node1536_ok : node1536.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1537_ok,node1540_ok⟩

def node1541 : Tree 2893 209 := (.branch 2 1 (.branch 1 4 (.branch 3 6 (.branch 6 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 2774))) (.bad 1272)) (.bad 2759)) (.bad 2753)) (.bad 2757))
theorem node1541_ok : node1541.valid bad endpoint (put (put (put (put lower 3 1) 3 5) 4 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0)=true := by decide +kernel

def node1535 : Tree 2893 209 := .branch 5 1 node1536 node1541
theorem node1535_ok : node1535.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1536_ok,node1541_ok⟩

def node1523 : Tree 2893 209 := .branch 4 1 node1524 node1535
theorem node1523_ok : node1523.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1524_ok,node1535_ok⟩

def node1542 : Tree 2893 209 := (.bad 49)
theorem node1542_ok : node1542.valid bad endpoint (put (put (put lower 3 1) 3 5) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7)=true := by decide +kernel

def node1522 : Tree 2893 209 := .branch 12 1 node1523 node1542
theorem node1522_ok : node1522.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4) 3 7)=true := Bool.and_eq_true_iff.mpr ⟨node1523_ok,node1542_ok⟩

def node1543 : Tree 2893 209 := (.branch 1 4 (.branch 2 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 3 (.branch 12 1 (.branch 0 3 (.branch 1 2 .skip (.branch 2 1 .skip (.bad 2776))) (.branch 1 2 (.branch 2 1 .skip (.bad 2775)) (.bad 2777))) (.bad 49)) (.bad 2)) (.bad 38)) (.bad 35)) (.bad 32)) (.bad 8)) (.bad 2))
theorem node1543_ok : node1543.valid bad endpoint (put (put (put lower 3 1) 3 5) 3 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4)=true := by decide +kernel

def node1521 : Tree 2893 209 := .branch 3 8 node1522 node1543
theorem node1521_ok : node1521.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1522_ok,node1543_ok⟩

def node1544 : Tree 2893 209 := (.branch 1 4 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 1 1 (.branch 0 5 (.branch 4 1 (.branch 12 1 .skip (.bad 49)) (.branch 0 1 (.branch 12 1 (.row 203) (.bad 2411)) (.bad 2750))) (.bad 2694)) (.branch 0 1 (.branch 4 1 (.branch 1 3 (.branch 12 1 .skip (.bad 49)) (.bad 2695)) (.bad 2751)) (.bad 2778))) (.bad 2692)) (.bad 2689)) (.bad 2683)) (.bad 2695))
theorem node1544_ok : node1544.valid bad endpoint (put (put (put lower 3 1) 3 5) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7)=true := by decide +kernel

def node1520 : Tree 2893 209 := .branch 2 5 node1521 node1544
theorem node1520_ok : node1520.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1521_ok,node1544_ok⟩

def node1545 : Tree 2893 209 := (.branch 2 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 1 (.branch 12 1 (.branch 0 3 .skip (.branch 0 4 .skip .skip)) (.bad 49)) (.branch 0 1 (.branch 12 1 (.branch 2 2 .skip (.row 204)) (.bad 49)) (.bad 2779))) (.bad 2691)) (.bad 2688)) (.bad 2684)) (.bad 2682)) (.bad 2696))
theorem node1545_ok : node1545.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1)=true := by decide +kernel
end Exhaustive51

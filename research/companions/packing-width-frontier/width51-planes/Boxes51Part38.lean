import Bounds51
import Boxes51Part37
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1519 : Tree 2893 209 := .branch 1 8 node1520 node1545
theorem node1519_ok : node1519.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1520_ok,node1545_ok⟩

def node1546 : Tree 2893 209 := (.branch 1 4 (.branch 2 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 2 2 (.branch 12 1 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 2780))) (.branch 1 2 .skip (.bad 2782)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 1 .skip (.bad 2783)) (.bad 2781)))) (.bad 1248)) (.bad 2687)) (.bad 1271)) (.bad 1273)) (.bad 1243)) (.bad 2687)) (.bad 2677))
theorem node1546_ok : node1546.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8)=true := by decide +kernel

def node1518 : Tree 2893 209 := .branch 4 2 node1519 node1546
theorem node1518_ok : node1518.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1519_ok,node1546_ok⟩

def node1547 : Tree 2893 209 := (.branch 2 1 (.branch 3 6 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 2 (.branch 12 1 .skip (.bad 49)) (.bad 2784)) (.bad 2691)) (.bad 2688)) (.bad 2684)) .skip) (.bad 2682)) (.bad 2680))
theorem node1547_ok : node1547.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0)=true := by decide +kernel

def node1517 : Tree 2893 209 := .branch 1 9 node1518 node1547
theorem node1517_ok : node1517.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1518_ok,node1547_ok⟩

def node1548 : Tree 2893 209 := (.branch 3 6 (.branch 1 5 (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 2 (.branch 12 1 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 4 .skip (.bad 2786))) (.branch 0 3 (.branch 1 4 .skip (.bad 2785)) (.branch 1 2 .skip (.bad 2787))))) (.bad 1232)) (.bad 2693)) (.bad 1285)) (.bad 1284)) (.bad 2686)) (.bad 2693)) (.bad 2678)) (.bad 41))
theorem node1548_ok : node1548.valid bad endpoint (put (put (put lower 3 1) 3 5) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9)=true := by decide +kernel

def node1516 : Tree 2893 209 := .branch 7 1 node1517 node1548
theorem node1516_ok : node1516.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1517_ok,node1548_ok⟩

def node1549 : Tree 2893 209 := (.bad 1198)
theorem node1549_ok : node1549.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0)=true := by decide +kernel

def node1515 : Tree 2893 209 := .branch 1 10 node1516 node1549
theorem node1515_ok : node1515.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1516_ok,node1549_ok⟩

def node1550 : Tree 2893 209 := (.branch 2 1 (.branch 3 6 (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2789))) (.branch 0 1 .skip (.bad 2788))) (.bad 109)) (.bad 1283)) (.bad 1276)) (.bad 1278)) (.bad 1277)) (.bad 2679)) (.bad 43)) (.bad 2681))
theorem node1550_ok : node1550.valid bad endpoint (put (put (put lower 3 1) 3 5) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := by decide +kernel

def node1514 : Tree 2893 209 := .branch 8 1 node1515 node1550
theorem node1514_ok : node1514.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1515_ok,node1550_ok⟩

def node1551 : Tree 2893 209 := (.bad 33)
theorem node1551_ok : node1551.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3)=true := by decide +kernel

def node1513 : Tree 2893 209 := .branch 4 3 node1514 node1551
theorem node1513_ok : node1513.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node1514_ok,node1551_ok⟩

def node1552 : Tree 2893 209 := (.bad 1244)
theorem node1552_ok : node1552.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1)=true := by decide +kernel

def node1512 : Tree 2893 209 := .branch 4 4 node1513 node1552
theorem node1512_ok : node1512.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1513_ok,node1552_ok⟩

def node1553 : Tree 2893 209 := (.bad 39)
theorem node1553_ok : node1553.valid bad endpoint (put (put (put lower 3 1) 3 5) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1511 : Tree 2893 209 := .branch 6 2 node1512 node1553
theorem node1511_ok : node1511.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1512_ok,node1553_ok⟩

def node1554 : Tree 2893 209 := (.bad 48)
theorem node1554_ok : node1554.valid bad endpoint (put (put (put lower 3 1) 3 5) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0)=true := by decide +kernel

def node1510 : Tree 2893 209 := .branch 11 1 node1511 node1554
theorem node1510_ok : node1510.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1511_ok,node1554_ok⟩

def node1555 : Tree 2893 209 := (.bad 47)
theorem node1555_ok : node1555.valid bad endpoint (put (put (put lower 3 1) 3 5) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0)=true := by decide +kernel

def node1509 : Tree 2893 209 := .branch 10 1 node1510 node1555
theorem node1509_ok : node1509.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1510_ok,node1555_ok⟩

def node1556 : Tree 2893 209 := (.bad 45)
theorem node1556_ok : node1556.valid bad endpoint (put (put (put lower 3 1) 3 5) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1)=true := by decide +kernel

def node1508 : Tree 2893 209 := .branch 9 1 node1509 node1556
theorem node1508_ok : node1508.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node1509_ok,node1556_ok⟩

def node1557 : Tree 2893 209 := (.bad 36)
theorem node1557_ok : node1557.valid bad endpoint (put (put (put lower 3 1) 3 5) 5 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5)=true := by decide +kernel

def node1507 : Tree 2893 209 := .branch 5 2 node1508 node1557
theorem node1507_ok : node1507.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1508_ok,node1557_ok⟩

def node1558 : Tree 2893 209 := (.bad 1206)
theorem node1558_ok : node1558.valid bad endpoint (put (put (put lower 3 1) 3 5) 2 6) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11)=true := by decide +kernel

def node1506 : Tree 2893 209 := .branch 2 6 node1507 node1558
theorem node1506_ok : node1506.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11)=true := Bool.and_eq_true_iff.mpr ⟨node1507_ok,node1558_ok⟩

def node718 : Tree 2893 209 := .branch 3 5 node719 node1506
theorem node718_ok : node718.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11)=true := Bool.and_eq_true_iff.mpr ⟨node719_ok,node1506_ok⟩

def node1559 : Tree 2893 209 := (.branch 1 1 (.branch 0 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.row 205) (.bad 1212)) (.bad 1211)) (.bad 1210)) (.bad 1235)) (.bad 22)) (.bad 1230)) (.bad 1224)) (.bad 1219)) (.bad 11)) (.bad 1214)) (.bad 1251)) (.bad 1252))
theorem node1559_ok : node1559.valid bad endpoint (put (put lower 3 1) 2 12) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1)=true := by decide +kernel

def node717 : Tree 2893 209 := .branch 2 12 node718 node1559
theorem node717_ok : node717.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node718_ok,node1559_ok⟩

def node1571 : Tree 2893 209 := (.branch 2 4 (.branch 1 10 (.branch 1 9 (.branch 4 1 (.branch 12 1 (.branch 2 2 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 2 .skip (.bad 2791))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 1 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 2 .skip (.bad 2799)))) (.branch 3 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2800))) (.branch 0 3 (.branch 1 6 .skip (.bad 2797)) (.branch 1 4 .skip (.bad 2801))))) (.branch 2 1 (.branch 3 2 .skip (.bad 2791)) (.bad 2798))))) (.branch 0 5 (.branch 0 4 (.branch 2 1 (.branch 3 2 .skip (.bad 2791)) (.branch 0 1 (.branch 3 2 .skip (.bad 2797)) (.bad 2798))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 2 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 2802))) (.branch 0 3 (.branch 1 5 .skip (.bad 2795)) (.branch 1 3 .skip (.bad 2803))))) (.bad 2792)) (.bad 2796)) (.bad 2796)) (.bad 2796)))) (.bad 107)) (.branch 2 1 (.branch 3 2 (.branch 12 1 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2794)) (.bad 2804)))) (.bad 107)) (.bad 2793)) (.bad 2790))) (.bad 1201)) (.bad 1201)) (.bad 1208))
theorem node1571_ok : node1571.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0) 10 0) 11 0) 2 4)=true := by decide +kernel

def node1572 : Tree 2893 209 := (.bad 1208)
theorem node1572_ok : node1572.valid bad endpoint (put (put (put lower 3 1) 7 2) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1570 : Tree 2893 209 := .branch 2 5 node1571 node1572
theorem node1570_ok : node1570.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1571_ok,node1572_ok⟩

def node1573 : Tree 2893 209 := (.bad 106)
theorem node1573_ok : node1573.valid bad endpoint (put (put (put lower 3 1) 7 2) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0) 10 0)=true := by decide +kernel

def node1569 : Tree 2893 209 := .branch 11 1 node1570 node1573
theorem node1569_ok : node1569.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1570_ok,node1573_ok⟩

def node1574 : Tree 2893 209 := (.bad 105)
theorem node1574_ok : node1574.valid bad endpoint (put (put (put lower 3 1) 7 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0)=true := by decide +kernel

def node1568 : Tree 2893 209 := .branch 10 1 node1569 node1574
theorem node1568_ok : node1568.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1569_ok,node1574_ok⟩

def node1575 : Tree 2893 209 := (.bad 104)
theorem node1575_ok : node1575.valid bad endpoint (put (put (put lower 3 1) 7 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0)=true := by decide +kernel

def node1567 : Tree 2893 209 := .branch 9 1 node1568 node1575
theorem node1567_ok : node1567.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1568_ok,node1575_ok⟩

def node1576 : Tree 2893 209 := (.bad 103)
theorem node1576_ok : node1576.valid bad endpoint (put (put (put lower 3 1) 7 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2)=true := by decide +kernel
end Exhaustive51

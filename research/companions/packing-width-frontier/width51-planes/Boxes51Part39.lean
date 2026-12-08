import Bounds51
import Boxes51Part17
import Boxes51Part38
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1566 : Tree 2893 209 := .branch 8 1 node1567 node1576
theorem node1566_ok : node1566.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1567_ok,node1576_ok⟩

def node1577 : Tree 2893 209 := (.bad 42)
theorem node1577_ok : node1577.valid bad endpoint (put (put (put lower 3 1) 7 2) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4)=true := by decide +kernel

def node1565 : Tree 2893 209 := .branch 3 3 node1566 node1577
theorem node1565_ok : node1565.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5) 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node1566_ok,node1577_ok⟩

def node1578 : Tree 2893 209 := (.bad 42)
theorem node1578_ok : node1578.valid bad endpoint (put (put (put lower 3 1) 7 2) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5)=true := by decide +kernel

def node1564 : Tree 2893 209 := .branch 3 5 node1565 node1578
theorem node1564_ok : node1564.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1565_ok,node1578_ok⟩

def node1579 : Tree 2893 209 := (.bad 1208)
theorem node1579_ok : node1579.valid bad endpoint (put (put (put lower 3 1) 7 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1)=true := by decide +kernel

def node1563 : Tree 2893 209 := .branch 2 6 node1564 node1579
theorem node1563_ok : node1563.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1564_ok,node1579_ok⟩

def node1580 : Tree 2893 209 := (.bad 57)
theorem node1580_ok : node1580.valid bad endpoint (put (put (put lower 3 1) 7 2) 4 2) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0)=true := by decide +kernel

def node1562 : Tree 2893 209 := .branch 4 2 node1563 node1580
theorem node1562_ok : node1562.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1563_ok,node1580_ok⟩

def node1581 : Tree 2893 209 := (.bad 1225)
theorem node1581_ok : node1581.valid bad endpoint (put (put (put lower 3 1) 7 2) 6 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0)=true := by decide +kernel

def node1561 : Tree 2893 209 := .branch 6 1 node1562 node1581
theorem node1561_ok : node1561.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1562_ok,node1581_ok⟩

def node1582 : Tree 2893 209 := (.bad 1220)
theorem node1582_ok : node1582.valid bad endpoint (put (put (put lower 3 1) 7 2) 5 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12)=true := by decide +kernel

def node1560 : Tree 2893 209 := .branch 5 1 node1561 node1582
theorem node1560_ok : node1560.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node1561_ok,node1582_ok⟩

def node716 : Tree 2893 209 := .branch 7 2 node717 node1560
theorem node716_ok : node716.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node717_ok,node1560_ok⟩

def node1583 : Tree 2893 209 := (.bad 9)
theorem node1583_ok : node1583.valid bad endpoint (put (put lower 3 1) 2 13) (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4)=true := by decide +kernel

def node715 : Tree 2893 209 := .branch 2 13 node716 node1583
theorem node715_ok : node715.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node716_ok,node1583_ok⟩

def node1584 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 5 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2806))) (.branch 0 1 .skip (.bad 2805))) (.bad 61)) (.bad 60)) (.bad 59)) (.bad 70)) (.bad 69)) (.bad 1199)) (.bad 68)) (.bad 67)) (.bad 65)) (.bad 34)) (.bad 1204))
theorem node1584_ok : node1584.valid bad endpoint (put (put lower 3 1) 4 5) (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0)=true := by decide +kernel

def node714 : Tree 2893 209 := .branch 4 5 node715 node1584
theorem node714_ok : node714.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node715_ok,node1584_ok⟩

def node1589 : Tree 2893 209 := (.branch 2 7 (.branch 3 5 (.branch 3 3 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 2 6 (.branch 2 5 (.branch 2 4 (.branch 1 10 (.branch 12 1 (.branch 2 2 (.branch 1 1 .skip (.branch 1 9 (.branch 0 1 (.branch 1 8 .skip (.branch 3 2 .skip (.bad 2808))) (.branch 1 2 .skip (.branch 1 8 (.branch 2 1 (.branch 1 7 .skip (.branch 0 2 .skip (.branch 3 2 .skip (.bad 2816)))) (.branch 3 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 7 .skip (.bad 2814)) (.branch 1 5 .skip (.bad 2817))))) (.branch 2 1 (.branch 3 2 .skip (.bad 2808)) (.bad 2815))))) (.branch 0 3 (.branch 3 2 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2815))) (.bad 2808)) .skip))) (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 3 2 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 2818))) (.branch 0 3 (.branch 1 6 .skip (.bad 2812)) (.branch 1 4 .skip (.bad 2819))))) (.bad 2809)) (.bad 2813)) (.bad 2813)) (.bad 2813))))) (.bad 131)) (.bad 1203)) (.bad 1213)) (.bad 1213)) (.bad 1213)) (.bad 128)) (.bad 124)) (.bad 118)) (.bad 110)) (.bad 50)) (.bad 50)) (.bad 1213))
theorem node1589_ok : node1589.valid bad endpoint (put (put lower 3 1) 13 1) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0) 6 0) 7 0) 4 0)=true := by decide +kernel

def node1590 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 2 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 2811)) (.branch 1 6 .skip (.bad 2820)))) (.bad 131)) (.bad 128)) (.bad 124)) (.bad 118)) (.bad 110)) (.bad 62)) (.bad 2810)) (.bad 2807))
theorem node1590_ok : node1590.valid bad endpoint (put (put (put lower 3 1) 13 1) 4 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0) 6 0) 7 0)=true := by decide +kernel

def node1588 : Tree 2893 209 := .branch 4 1 node1589 node1590
theorem node1588_ok : node1588.valid bad endpoint (put (put lower 3 1) 13 1) (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1589_ok,node1590_ok⟩

def node1591 : Tree 2893 209 := (.bad 100)
theorem node1591_ok : node1591.valid bad endpoint (put (put (put lower 3 1) 13 1) 7 1) (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0) 6 0)=true := by decide +kernel

def node1587 : Tree 2893 209 := .branch 7 1 node1588 node1591
theorem node1587_ok : node1587.valid bad endpoint (put (put lower 3 1) 13 1) (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1588_ok,node1591_ok⟩

def node1592 : Tree 2893 209 := (.bad 1227)
theorem node1592_ok : node1592.valid bad endpoint (put (put (put lower 3 1) 13 1) 6 1) (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0)=true := by decide +kernel

def node1586 : Tree 2893 209 := .branch 6 1 node1587 node1592
theorem node1586_ok : node1586.valid bad endpoint (put (put lower 3 1) 13 1) (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1587_ok,node1592_ok⟩

def node1593 : Tree 2893 209 := (.bad 1221)
theorem node1593_ok : node1593.valid bad endpoint (put (put (put lower 3 1) 13 1) 5 1) (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2)=true := by decide +kernel

def node1585 : Tree 2893 209 := .branch 5 1 node1586 node1593
theorem node1585_ok : node1585.valid bad endpoint (put (put lower 3 1) 13 1) (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2)=true := Bool.and_eq_true_iff.mpr ⟨node1586_ok,node1593_ok⟩

def node713 : Tree 2893 209 := .branch 13 1 node714 node1585
theorem node713_ok : node713.valid bad endpoint (put lower 3 1) (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2)=true := Bool.and_eq_true_iff.mpr ⟨node714_ok,node1585_ok⟩

def node1594 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 1200)) (.branch 0 3 (.branch 1 6 .skip (.bad 2822)) (.bad 2821)))) (.bad 95)) (.bad 94)) (.bad 93)) (.bad 92)) (.bad 91)) (.bad 97)) (.bad 96)) (.bad 71)) (.bad 54)) (.bad 40)) (.bad 1205))
theorem node1594_ok : node1594.valid bad endpoint (put (put lower 3 1) 6 3) (put (put (put (put upper 15 0) 14 0) 5 3) 8 1)=true := by decide +kernel

def node712 : Tree 2893 209 := .branch 6 3 node713 node1594
theorem node712_ok : node712.valid bad endpoint (put lower 3 1) (put (put (put (put upper 15 0) 14 0) 5 3) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node713_ok,node1594_ok⟩

def node1595 : Tree 2893 209 := (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 2824))) (.bad 1202))) (.bad 110)) (.bad 109)) (.bad 115)) (.bad 114)) (.bad 113)) (.branch 2 2 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2823)) (.branch 0 3 (.branch 1 6 .skip (.bad 2826)) (.bad 2825)))) (.bad 110)) (.bad 109)) (.bad 115)) (.bad 114)) (.bad 113)) (.bad 1209))) (.bad 98)) (.bad 86)) (.bad 72)) (.bad 1215)) (.bad 44))
theorem node1595_ok : node1595.valid bad endpoint (put (put lower 3 1) 8 2) (put (put (put upper 15 0) 14 0) 5 3)=true := by decide +kernel

def node711 : Tree 2893 209 := .branch 8 2 node712 node1595
theorem node711_ok : node711.valid bad endpoint (put lower 3 1) (put (put (put upper 15 0) 14 0) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node712_ok,node1595_ok⟩

def node1596 : Tree 2893 209 := (.bad 37)
theorem node1596_ok : node1596.valid bad endpoint (put (put lower 3 1) 5 4) (put (put upper 15 0) 14 0)=true := by decide +kernel

def node710 : Tree 2893 209 := .branch 5 4 node711 node1596
theorem node710_ok : node710.valid bad endpoint (put lower 3 1) (put (put upper 15 0) 14 0)=true := Bool.and_eq_true_iff.mpr ⟨node711_ok,node1596_ok⟩

def node2 : Tree 2893 209 := .branch 3 1 node3 node710
theorem node2_ok : node2.valid bad endpoint lower (put (put upper 15 0) 14 0)=true := Bool.and_eq_true_iff.mpr ⟨node3_ok,node710_ok⟩

def node1618 : Tree 2893 209 := .skip
theorem node1618_ok : node1618.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0) 1 0)=true := by decide +kernel

def node1621 : Tree 2893 209 := (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip)))
theorem node1621_ok : node1621.valid bad endpoint (put (put lower 14 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0) 1 8) 2 0)=true := by decide +kernel

def node1622 : Tree 2893 209 := (.branch 2 3 (.branch 1 2 .skip (.branch 1 8 (.branch 3 1 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.bad 2841))))) (.branch 1 3 .skip (.branch 1 4 .skip (.branch 0 1 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 2843))) (.branch 1 7 (.branch 0 2 .skip (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2844))) (.branch 1 5 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2845)) (.bad 2846))))) (.branch 0 2 (.branch 2 2 .skip (.bad 2843)) (.bad 2842))))))) (.branch 0 5 (.branch 2 2 (.branch 3 1 .skip (.bad 2840)) (.branch 0 1 (.branch 3 1 .skip (.bad 2843)) (.bad 2847))) .skip))) (.branch 1 2 .skip (.branch 1 8 (.branch 1 7 (.branch 3 1 (.branch 1 3 .skip (.branch 0 1 (.branch 1 6 .skip (.branch 2 4 .skip (.bad 2839))) (.branch 1 6 (.branch 0 2 .skip (.branch 2 4 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 2848))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 2850)) (.bad 2851))))) (.branch 0 2 (.branch 2 4 .skip (.bad 2839)) (.bad 2849))))) (.bad 2831)) (.bad 2838)) (.bad 2838))))
theorem node1622_ok : node1622.valid bad endpoint (put (put (put lower 14 1) 1 1) 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0) 1 8)=true := by decide +kernel

def node1620 : Tree 2893 209 := .branch 2 1 node1621 node1622
theorem node1620_ok : node1620.valid bad endpoint (put (put lower 14 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1621_ok,node1622_ok⟩

def node1623 : Tree 2893 209 := (.branch 2 2 (.branch 3 1 (.branch 0 3 .skip .skip) (.branch 0 1 (.branch 2 1 .skip (.bad 2840)) (.bad 2852))) (.branch 0 1 (.branch 2 3 (.branch 3 1 (.row 206) (.bad 2843)) (.bad 2838)) (.bad 2847)))
theorem node1623_ok : node1623.valid bad endpoint (put (put (put lower 14 1) 1 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0)=true := by decide +kernel
end Exhaustive51

import Bounds51
import Boxes51Part39
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1619 : Tree 2893 209 := .branch 1 9 node1620 node1623
theorem node1619_ok : node1619.valid bad endpoint (put (put lower 14 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1620_ok,node1623_ok⟩

def node1617 : Tree 2893 209 := .branch 1 1 node1618 node1619
theorem node1617_ok : node1617.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1618_ok,node1619_ok⟩

def node1624 : Tree 2893 209 := (.branch 2 2 (.branch 3 1 (.branch 1 5 .skip (.branch 1 6 .skip (.branch 0 5 (.branch 1 8 (.branch 0 2 .skip (.branch 2 1 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2856)) (.bad 2855)))) (.branch 0 2 (.branch 1 9 (.branch 2 1 .skip (.bad 2853)) (.bad 2828)) (.bad 2854))) (.branch 1 7 (.branch 2 1 .skip (.bad 2855)) .skip)))) (.bad 2832)) (.bad 2834))
theorem node1624_ok : node1624.valid bad endpoint (put (put lower 14 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0)=true := by decide +kernel

def node1616 : Tree 2893 209 := .branch 4 1 node1617 node1624
theorem node1616_ok : node1616.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node1617_ok,node1624_ok⟩

def node1625 : Tree 2893 209 := (.bad 134)
theorem node1625_ok : node1625.valid bad endpoint (put (put lower 14 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9)=true := by decide +kernel

def node1615 : Tree 2893 209 := .branch 13 1 node1616 node1625
theorem node1615_ok : node1615.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1616_ok,node1625_ok⟩

def node1626 : Tree 2893 209 := (.branch 0 3 (.branch 2 1 (.branch 4 1 (.branch 13 1 (.branch 3 1 .skip (.branch 0 1 (.row 207) (.bad 2852))) (.bad 134)) (.bad 2828)) (.bad 2827)) .skip)
theorem node1626_ok : node1626.valid bad endpoint (put (put lower 14 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1)=true := by decide +kernel

def node1614 : Tree 2893 209 := .branch 1 10 node1615 node1626
theorem node1614_ok : node1614.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1615_ok,node1626_ok⟩

def node1627 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 13 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 (.branch 0 1 .skip (.branch 1 7 .skip (.bad 2858))) (.bad 2836)) (.branch 1 6 .skip (.bad 2857)))) (.bad 134)) (.bad 2832)) (.bad 2837))
theorem node1627_ok : node1627.valid bad endpoint (put (put lower 14 1) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4)=true := by decide +kernel

def node1613 : Tree 2893 209 := .branch 3 2 node1614 node1627
theorem node1613_ok : node1613.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1614_ok,node1627_ok⟩

def node1628 : Tree 2893 209 := (.bad 30)
theorem node1628_ok : node1628.valid bad endpoint (put (put lower 14 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5)=true := by decide +kernel

def node1612 : Tree 2893 209 := .branch 2 5 node1613 node1628
theorem node1612_ok : node1612.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1613_ok,node1628_ok⟩

def node1629 : Tree 2893 209 := (.bad 30)
theorem node1629_ok : node1629.valid bad endpoint (put (put lower 14 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0)=true := by decide +kernel

def node1611 : Tree 2893 209 := .branch 2 6 node1612 node1629
theorem node1611_ok : node1611.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1612_ok,node1629_ok⟩

def node1630 : Tree 2893 209 := (.branch 2 1 (.branch 3 1 (.branch 4 1 (.branch 13 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.branch 0 1 (.branch 1 9 .skip (.bad 2829)) (.bad 2859))) (.branch 1 7 .skip (.bad 2860))))) (.bad 134)) (.bad 2835)) (.bad 2833)) (.bad 2830))
theorem node1630_ok : node1630.valid bad endpoint (put (put lower 14 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2)=true := by decide +kernel

def node1610 : Tree 2893 209 := .branch 5 1 node1611 node1630
theorem node1610_ok : node1610.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1611_ok,node1630_ok⟩

def node1631 : Tree 2893 209 := (.bad 51)
theorem node1631_ok : node1631.valid bad endpoint (put (put lower 14 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1)=true := by decide +kernel

def node1609 : Tree 2893 209 := .branch 3 3 node1610 node1631
theorem node1609_ok : node1609.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1610_ok,node1631_ok⟩

def node1632 : Tree 2893 209 := (.bad 63)
theorem node1632_ok : node1632.valid bad endpoint (put (put lower 14 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0)=true := by decide +kernel

def node1608 : Tree 2893 209 := .branch 4 2 node1609 node1632
theorem node1608_ok : node1608.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1609_ok,node1632_ok⟩

def node1633 : Tree 2893 209 := (.bad 132)
theorem node1633_ok : node1633.valid bad endpoint (put (put lower 14 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1607 : Tree 2893 209 := .branch 12 1 node1608 node1633
theorem node1607_ok : node1607.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1608_ok,node1633_ok⟩

def node1634 : Tree 2893 209 := (.bad 129)
theorem node1634_ok : node1634.valid bad endpoint (put (put lower 14 1) 11 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0)=true := by decide +kernel

def node1606 : Tree 2893 209 := .branch 11 1 node1607 node1634
theorem node1606_ok : node1606.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1607_ok,node1634_ok⟩

def node1635 : Tree 2893 209 := (.bad 125)
theorem node1635_ok : node1635.valid bad endpoint (put (put lower 14 1) 10 1) (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0)=true := by decide +kernel

def node1605 : Tree 2893 209 := .branch 10 1 node1606 node1635
theorem node1605_ok : node1605.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1606_ok,node1635_ok⟩

def node1636 : Tree 2893 209 := (.bad 119)
theorem node1636_ok : node1636.valid bad endpoint (put (put lower 14 1) 9 1) (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2)=true := by decide +kernel

def node1604 : Tree 2893 209 := .branch 9 1 node1605 node1636
theorem node1604_ok : node1604.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node1605_ok,node1636_ok⟩

def node1637 : Tree 2893 209 := (.bad 63)
theorem node1637_ok : node1637.valid bad endpoint (put (put lower 14 1) 4 3) (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6)=true := by decide +kernel

def node1603 : Tree 2893 209 := .branch 4 3 node1604 node1637
theorem node1603_ok : node1603.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1604_ok,node1637_ok⟩

def node1638 : Tree 2893 209 := (.bad 30)
theorem node1638_ok : node1638.valid bad endpoint (put (put lower 14 1) 2 7) (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3)=true := by decide +kernel

def node1602 : Tree 2893 209 := .branch 2 7 node1603 node1638
theorem node1602_ok : node1602.valid bad endpoint (put lower 14 1) (put (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1603_ok,node1638_ok⟩

def node1639 : Tree 2893 209 := (.bad 51)
theorem node1639_ok : node1639.valid bad endpoint (put (put lower 14 1) 3 4) (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1)=true := by decide +kernel

def node1601 : Tree 2893 209 := .branch 3 4 node1602 node1639
theorem node1601_ok : node1601.valid bad endpoint (put lower 14 1) (put (put (put (put (put upper 15 0) 6 0) 7 0) 8 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node1602_ok,node1639_ok⟩

def node1640 : Tree 2893 209 := (.bad 80)
theorem node1640_ok : node1640.valid bad endpoint (put (put lower 14 1) 5 2) (put (put (put (put upper 15 0) 6 0) 7 0) 8 0)=true := by decide +kernel

def node1600 : Tree 2893 209 := .branch 5 2 node1601 node1640
theorem node1600_ok : node1600.valid bad endpoint (put lower 14 1) (put (put (put (put upper 15 0) 6 0) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1601_ok,node1640_ok⟩

def node1641 : Tree 2893 209 := (.bad 111)
theorem node1641_ok : node1641.valid bad endpoint (put (put lower 14 1) 8 1) (put (put (put upper 15 0) 6 0) 7 0)=true := by decide +kernel

def node1599 : Tree 2893 209 := .branch 8 1 node1600 node1641
theorem node1599_ok : node1599.valid bad endpoint (put lower 14 1) (put (put (put upper 15 0) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1600_ok,node1641_ok⟩

def node1642 : Tree 2893 209 := (.bad 101)
theorem node1642_ok : node1642.valid bad endpoint (put (put lower 14 1) 7 1) (put (put upper 15 0) 6 0)=true := by decide +kernel

def node1598 : Tree 2893 209 := .branch 7 1 node1599 node1642
theorem node1598_ok : node1598.valid bad endpoint (put lower 14 1) (put (put upper 15 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1599_ok,node1642_ok⟩
end Exhaustive51

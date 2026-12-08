import Bounds51
import Boxes51Part39
import Boxes51Part40
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1643 : Tree 2893 209 := (.bad 88)
theorem node1643_ok : node1643.valid bad endpoint (put (put lower 14 1) 6 1) (put upper 15 0)=true := by decide +kernel

def node1597 : Tree 2893 209 := .branch 6 1 node1598 node1643
theorem node1597_ok : node1597.valid bad endpoint (put lower 14 1) (put upper 15 0)=true := Bool.and_eq_true_iff.mpr ⟨node1598_ok,node1643_ok⟩

def node1 : Tree 2893 209 := .branch 14 1 node2 node1597
theorem node1_ok : node1.valid bad endpoint lower (put upper 15 0)=true := Bool.and_eq_true_iff.mpr ⟨node2_ok,node1597_ok⟩

def node1659 : Tree 2893 209 := (.branch 2 4 (.branch 14 1 (.branch 2 2 (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 10 (.branch 1 3 .skip (.branch 1 9 (.branch 3 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 4 .skip (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.branch 2 1 .skip (.bad 2869))) (.branch 1 8 (.branch 0 2 .skip (.branch 2 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2870)) (.bad 2871))))) (.branch 0 2 (.branch 2 1 .skip (.bad 2869)) (.bad 2868))))))) (.branch 0 3 (.branch 3 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2872))) (.bad 2861)) .skip))) (.branch 0 3 (.branch 3 1 (.branch 2 1 .skip (.branch 0 1 (.row 208) (.bad 2872))) (.bad 2861)) .skip)))) (.branch 3 1 (.branch 1 5 .skip (.branch 0 5 (.branch 1 6 (.branch 0 4 .skip (.branch 2 3 .skip (.bad 2873))) (.branch 0 2 (.branch 2 3 (.branch 1 8 .skip (.bad 2867)) (.branch 1 7 .skip (.bad 2866))) (.branch 1 7 (.branch 2 3 .skip (.bad 2875)) (.bad 2876)))) (.branch 1 6 (.branch 2 3 .skip (.bad 2873)) (.bad 2874)))) (.bad 2864))) (.bad 136)) (.bad 31))
theorem node1659_ok : node1659.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 13 0) 2 5) 2 4)=true := by decide +kernel

def node1660 : Tree 2893 209 := (.bad 31)
theorem node1660_ok : node1660.valid bad endpoint (put (put lower 15 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 13 0) 2 5)=true := by decide +kernel

def node1658 : Tree 2893 209 := .branch 2 5 node1659 node1660
theorem node1658_ok : node1658.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 13 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1659_ok,node1660_ok⟩

def node1661 : Tree 2893 209 := (.bad 31)
theorem node1661_ok : node1661.valid bad endpoint (put (put lower 15 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 13 0)=true := by decide +kernel

def node1657 : Tree 2893 209 := .branch 2 6 node1658 node1661
theorem node1657_ok : node1657.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node1658_ok,node1661_ok⟩

def node1662 : Tree 2893 209 := (.bad 135)
theorem node1662_ok : node1662.valid bad endpoint (put (put lower 15 1) 13 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0)=true := by decide +kernel

def node1656 : Tree 2893 209 := .branch 13 1 node1657 node1662
theorem node1656_ok : node1656.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1657_ok,node1662_ok⟩

def node1663 : Tree 2893 209 := (.bad 133)
theorem node1663_ok : node1663.valid bad endpoint (put (put lower 15 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0)=true := by decide +kernel

def node1655 : Tree 2893 209 := .branch 12 1 node1656 node1663
theorem node1655_ok : node1655.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1656_ok,node1663_ok⟩

def node1664 : Tree 2893 209 := (.bad 130)
theorem node1664_ok : node1664.valid bad endpoint (put (put lower 15 1) 11 1) (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0)=true := by decide +kernel

def node1654 : Tree 2893 209 := .branch 11 1 node1655 node1664
theorem node1654_ok : node1654.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1655_ok,node1664_ok⟩

def node1665 : Tree 2893 209 := (.bad 126)
theorem node1665_ok : node1665.valid bad endpoint (put (put lower 15 1) 10 1) (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0)=true := by decide +kernel

def node1653 : Tree 2893 209 := .branch 10 1 node1654 node1665
theorem node1653_ok : node1653.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1654_ok,node1665_ok⟩

def node1666 : Tree 2893 209 := (.bad 120)
theorem node1666_ok : node1666.valid bad endpoint (put (put lower 15 1) 9 1) (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1)=true := by decide +kernel

def node1652 : Tree 2893 209 := .branch 9 1 node1653 node1666
theorem node1652_ok : node1652.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node1653_ok,node1666_ok⟩

def node1667 : Tree 2893 209 := (.bad 52)
theorem node1667_ok : node1667.valid bad endpoint (put (put lower 15 1) 3 2) (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6)=true := by decide +kernel

def node1651 : Tree 2893 209 := .branch 3 2 node1652 node1667
theorem node1651_ok : node1651.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node1652_ok,node1667_ok⟩

def node1668 : Tree 2893 209 := (.bad 31)
theorem node1668_ok : node1668.valid bad endpoint (put (put lower 15 1) 2 7) (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0)=true := by decide +kernel

def node1650 : Tree 2893 209 := .branch 2 7 node1651 node1668
theorem node1650_ok : node1650.valid bad endpoint (put lower 15 1) (put (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1651_ok,node1668_ok⟩

def node1669 : Tree 2893 209 := (.branch 2 1 (.branch 3 1 (.branch 4 2 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 13 1 (.branch 14 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.branch 0 1 (.branch 1 9 .skip (.bad 2862)) (.bad 2877))) (.branch 1 7 .skip (.bad 2878))))) (.bad 136)) (.bad 135)) (.bad 133)) (.bad 130)) (.bad 126)) (.bad 120)) (.bad 64)) (.bad 2865)) (.bad 2863))
theorem node1669_ok : node1669.valid bad endpoint (put (put lower 15 1) 4 1) (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3)=true := by decide +kernel

def node1649 : Tree 2893 209 := .branch 4 1 node1650 node1669
theorem node1649_ok : node1649.valid bad endpoint (put lower 15 1) (put (put (put (put (put upper 5 0) 6 0) 7 0) 8 0) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1650_ok,node1669_ok⟩

def node1670 : Tree 2893 209 := (.bad 52)
theorem node1670_ok : node1670.valid bad endpoint (put (put lower 15 1) 3 4) (put (put (put (put upper 5 0) 6 0) 7 0) 8 0)=true := by decide +kernel

def node1648 : Tree 2893 209 := .branch 3 4 node1649 node1670
theorem node1648_ok : node1648.valid bad endpoint (put lower 15 1) (put (put (put (put upper 5 0) 6 0) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1649_ok,node1670_ok⟩

def node1671 : Tree 2893 209 := (.bad 112)
theorem node1671_ok : node1671.valid bad endpoint (put (put lower 15 1) 8 1) (put (put (put upper 5 0) 6 0) 7 0)=true := by decide +kernel

def node1647 : Tree 2893 209 := .branch 8 1 node1648 node1671
theorem node1647_ok : node1647.valid bad endpoint (put lower 15 1) (put (put (put upper 5 0) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1648_ok,node1671_ok⟩

def node1672 : Tree 2893 209 := (.bad 102)
theorem node1672_ok : node1672.valid bad endpoint (put (put lower 15 1) 7 1) (put (put upper 5 0) 6 0)=true := by decide +kernel

def node1646 : Tree 2893 209 := .branch 7 1 node1647 node1672
theorem node1646_ok : node1646.valid bad endpoint (put lower 15 1) (put (put upper 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1647_ok,node1672_ok⟩

def node1673 : Tree 2893 209 := (.bad 89)
theorem node1673_ok : node1673.valid bad endpoint (put (put lower 15 1) 6 1) (put upper 5 0)=true := by decide +kernel

def node1645 : Tree 2893 209 := .branch 6 1 node1646 node1673
theorem node1645_ok : node1645.valid bad endpoint (put lower 15 1) (put upper 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1646_ok,node1673_ok⟩

def node1674 : Tree 2893 209 := (.bad 74)
theorem node1674_ok : node1674.valid bad endpoint (put (put lower 15 1) 5 1) upper=true := by decide +kernel

def node1644 : Tree 2893 209 := .branch 5 1 node1645 node1674
theorem node1644_ok : node1644.valid bad endpoint (put lower 15 1) upper=true := Bool.and_eq_true_iff.mpr ⟨node1645_ok,node1674_ok⟩

def node0 : Tree 2893 209 := .branch 15 1 node1 node1644
theorem node0_ok : node0.valid bad endpoint lower upper=true := Bool.and_eq_true_iff.mpr ⟨node1_ok,node1644_ok⟩
end Exhaustive51

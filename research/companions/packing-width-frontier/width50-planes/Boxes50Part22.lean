import Bounds50
import Boxes50Part21
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node893 : Tree 2205 125 := .branch 2 8 node894 node905
theorem node893_ok : node893.valid bad endpoint (put (put lower 2 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2) 0 2) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node894_ok,node905_ok⟩

def node906 : Tree 2205 125 := .skip
theorem node906_ok : node906.valid bad endpoint (put (put (put lower 2 1) 1 10) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2) 0 2)=true := by decide +kernel

def node892 : Tree 2205 125 := .branch 0 2 node893 node906
theorem node892_ok : node892.valid bad endpoint (put (put lower 2 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node893_ok,node906_ok⟩

def node907 : Tree 2205 125 := .skip
theorem node907_ok : node907.valid bad endpoint (put (put (put lower 2 1) 1 10) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2)=true := by decide +kernel

def node891 : Tree 2205 125 := .branch 0 3 node892 node907
theorem node891_ok : node891.valid bad endpoint (put (put lower 2 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node892_ok,node907_ok⟩

def node393 : Tree 2205 125 := .branch 1 10 node394 node891
theorem node393_ok : node393.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node394_ok,node891_ok⟩

def node923 : Tree 2205 125 := (.branch 1 1 .skip (.branch 2 2 (.branch 0 3 .skip (.branch 1 7 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 3 1 .skip (.bad 1633)))) (.branch 3 1 .skip (.bad 1632)))) (.branch 1 7 (.branch 3 1 (.branch 1 4 .skip (.branch 2 4 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 3 .skip (.branch 0 4 (.branch 1 6 .skip (.bad 1636)) (.bad 1637))))) (.branch 1 5 (.branch 0 5 (.branch 0 4 .skip (.row 81)) (.bad 1635)) (.bad 1618)))) (.branch 1 2 .skip (.branch 1 3 (.branch 0 3 .skip (.branch 2 4 .skip (.bad 1640))) (.branch 1 6 (.branch 2 4 (.branch 0 5 (.branch 0 1 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 1641))) (.branch 1 4 .skip (.bad 1643)))) (.branch 1 4 (.branch 2 3 .skip (.bad 1642)) (.bad 1638))) (.bad 1639)) (.bad 1634))))) (.branch 2 4 (.branch 0 5 (.branch 0 4 (.branch 2 3 (.branch 3 1 .skip (.bad 1634)) (.branch 0 1 (.branch 3 1 .skip (.bad 1634)) (.bad 1644))) (.bad 1645)) .skip) (.bad 1618)))))
theorem node923_ok : node923.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0) 3 1) 2 4) 5 0)=true := by decide +kernel

def node924 : Tree 2205 125 := (.branch 3 1 (.branch 1 1 .skip (.branch 2 4 (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 3 .skip (.bad 1651)))) (.branch 1 6 (.branch 2 2 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 1653))) (.branch 0 3 (.branch 0 2 (.branch 2 3 .skip (.bad 1647)) (.bad 1652)) (.bad 1652))) (.branch 0 1 (.branch 2 2 .skip (.bad 1648)) (.bad 1646)))) (.bad 1626))) (.branch 1 7 (.branch 2 2 (.branch 1 3 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 1649)) (.bad 1654))) (.bad 1650)) (.bad 1649)))
theorem node924_ok : node924.valid bad endpoint (put (put (put lower 2 1) 4 3) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0) 3 1) 2 4)=true := by decide +kernel

def node922 : Tree 2205 125 := .branch 5 1 node923 node924
theorem node922_ok : node922.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0) 3 1) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node923_ok,node924_ok⟩

def node925 : Tree 2205 125 := (.branch 1 4 (.branch 1 3 (.branch 5 1 (.branch 3 1 (.branch 0 5 .skip (.branch 1 2 .skip (.bad 1658))) (.branch 0 3 (.branch 1 2 .skip (.bad 1657)) (.bad 1656))) (.bad 1626)) (.branch 0 1 (.branch 3 1 (.branch 5 1 .skip (.bad 1626)) (.bad 1657)) (.bad 1655))) (.branch 0 1 (.branch 1 5 (.branch 3 1 (.branch 5 1 .skip (.bad 1626)) (.bad 1657)) (.bad 1618)) (.bad 1655)))
theorem node925_ok : node925.valid bad endpoint (put (put (put lower 2 1) 4 3) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0) 3 1)=true := by decide +kernel

def node921 : Tree 2205 125 := .branch 2 5 node922 node925
theorem node921_ok : node921.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node922_ok,node925_ok⟩

def node926 : Tree 2205 125 := (.branch 2 5 (.branch 2 4 (.branch 1 7 (.branch 5 1 (.branch 1 3 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 2 3 .skip (.bad 1663)))) (.branch 1 5 (.branch 2 2 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 1659))) (.branch 0 3 (.branch 0 2 (.branch 2 3 .skip (.bad 1661)) (.bad 1664)) (.bad 1664))) (.branch 0 1 (.branch 2 2 .skip (.bad 1660)) (.bad 1662)))) (.bad 451)) (.bad 450)) (.bad 1624)) (.bad 1624))
theorem node926_ok : node926.valid bad endpoint (put (put (put lower 2 1) 4 3) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0)=true := by decide +kernel

def node920 : Tree 2205 125 := .branch 3 2 node921 node926
theorem node920_ok : node920.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node921_ok,node926_ok⟩

def node927 : Tree 2205 125 := (.bad 58)
theorem node927_ok : node927.valid bad endpoint (put (put (put lower 2 1) 4 3) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7)=true := by decide +kernel

def node919 : Tree 2205 125 := .branch 9 1 node920 node927
theorem node919_ok : node919.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node920_ok,node927_ok⟩

def node928 : Tree 2205 125 := (.branch 2 3 (.branch 5 1 (.branch 3 2 (.branch 0 5 (.branch 0 4 (.branch 3 1 (.branch 9 1 (.branch 0 2 .skip (.branch 2 2 .skip (.bad 1666))) (.bad 58)) (.branch 0 1 (.branch 2 2 (.branch 9 1 .skip (.bad 58)) (.bad 1634)) (.bad 1665))) .skip) .skip) (.bad 450)) (.bad 270)) (.bad 1631))
theorem node928_ok : node928.valid bad endpoint (put (put (put lower 2 1) 4 3) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5)=true := by decide +kernel

def node918 : Tree 2205 125 := .branch 1 8 node919 node928
theorem node918_ok : node918.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node919_ok,node928_ok⟩

def node929 : Tree 2205 125 := (.branch 1 4 (.branch 1 2 (.branch 3 1 (.branch 5 1 (.branch 9 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 1667))) (.bad 58)) (.bad 1626)) (.bad 1623)) (.bad 1630)) (.bad 1630))
theorem node929_ok : node929.valid bad endpoint (put (put (put lower 2 1) 4 3) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0)=true := by decide +kernel

def node917 : Tree 2205 125 := .branch 2 6 node918 node929
theorem node917_ok : node917.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node918_ok,node929_ok⟩

def node930 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 5 1 (.branch 2 3 (.branch 1 8 (.branch 1 7 (.branch 9 1 (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 2 .skip (.bad 1668))) (.branch 1 5 (.branch 2 2 .skip (.bad 1670)) (.bad 1669))) (.bad 1621))) (.bad 147)) (.bad 1621)) (.bad 1621)) (.bad 1627)) (.bad 274)) (.bad 1629)) (.bad 1627))
theorem node930_ok : node930.valid bad endpoint (put (put (put lower 2 1) 4 3) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8)=true := by decide +kernel

def node916 : Tree 2205 125 := .branch 6 1 node917 node930
theorem node916_ok : node916.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node917_ok,node930_ok⟩

def node931 : Tree 2205 125 := (.branch 2 2 (.branch 0 3 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 58)) (.bad 1621)) (.bad 270)) (.bad 1619)) .skip) (.bad 1617))
theorem node931_ok : node931.valid bad endpoint (put (put (put lower 2 1) 4 3) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9)=true := by decide +kernel

def node915 : Tree 2205 125 := .branch 1 9 node916 node931
theorem node915_ok : node915.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node916_ok,node931_ok⟩

def node932 : Tree 2205 125 := (.branch 0 1 (.branch 2 2 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 58)) (.bad 1621)) (.bad 270)) (.bad 1619)) (.bad 1617)) (.bad 1614))
theorem node932_ok : node932.valid bad endpoint (put (put (put lower 2 1) 4 3) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6)=true := by decide +kernel

def node914 : Tree 2205 125 := .branch 1 10 node915 node932
theorem node914_ok : node914.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node915_ok,node932_ok⟩

def node933 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 58)) (.bad 1627)) (.bad 1626)) (.bad 1623)) (.bad 1616)) (.bad 1615))
theorem node933_ok : node933.valid bad endpoint (put (put (put lower 2 1) 4 3) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7)=true := by decide +kernel

def node913 : Tree 2205 125 := .branch 2 7 node914 node933
theorem node913_ok : node913.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node914_ok,node933_ok⟩

def node934 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.row 82) (.bad 58)) (.bad 1627)) (.bad 1626)) (.bad 1623)) (.bad 1616)) (.bad 1615))
theorem node934_ok : node934.valid bad endpoint (put (put (put lower 2 1) 4 3) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2)=true := by decide +kernel

def node912 : Tree 2205 125 := .branch 2 8 node913 node934
theorem node912_ok : node912.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node913_ok,node934_ok⟩

def node935 : Tree 2205 125 := (.branch 1 5 (.branch 2 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.branch 0 3 (.branch 1 4 .skip (.bad 1620)) (.branch 1 2 .skip (.bad 1671))) (.bad 58)) (.bad 452)) (.bad 451)) (.bad 1625)) (.bad 1620))
theorem node935_ok : node935.valid bad endpoint (put (put (put lower 2 1) 4 3) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1)=true := by decide +kernel

def node911 : Tree 2205 125 := .branch 3 3 node912 node935
theorem node911_ok : node911.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node912_ok,node935_ok⟩

def node936 : Tree 2205 125 := (.bad 54)
theorem node936_ok : node936.valid bad endpoint (put (put (put lower 2 1) 4 3) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0)=true := by decide +kernel

def node910 : Tree 2205 125 := .branch 9 2 node911 node936
theorem node910_ok : node910.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node911_ok,node936_ok⟩

def node937 : Tree 2205 125 := (.branch 2 2 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 (.branch 1 9 (.branch 9 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1622)) (.bad 1672))) (.bad 137)) (.bad 1622)) (.bad 1622)) (.bad 138)) (.bad 275)) (.bad 293)) (.bad 1628))
theorem node937_ok : node937.valid bad endpoint (put (put (put lower 2 1) 4 3) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0)=true := by decide +kernel

def node909 : Tree 2205 125 := .branch 7 1 node910 node937
theorem node909_ok : node909.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node910_ok,node937_ok⟩

def node938 : Tree 2205 125 := (.bad 628)
theorem node938_ok : node938.valid bad endpoint (put (put (put lower 2 1) 4 3) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3)=true := by decide +kernel

def node908 : Tree 2205 125 := .branch 8 1 node909 node938
theorem node908_ok : node908.valid bad endpoint (put (put lower 2 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node909_ok,node938_ok⟩

def node392 : Tree 2205 125 := .branch 4 3 node393 node908
theorem node392_ok : node392.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node393_ok,node908_ok⟩

def node939 : Tree 2205 125 := (.branch 2 5 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 9 2 (.branch 9 1 (.branch 2 3 (.branch 1 1 .skip (.branch 0 3 (.branch 3 1 (.branch 1 6 .skip (.branch 0 1 .skip (.branch 2 2 .skip (.bad 1677)))) (.branch 1 4 .skip (.branch 1 5 (.branch 2 2 .skip (.bad 1679)) (.bad 1673)))) (.branch 1 4 (.branch 2 2 .skip (.branch 1 2 .skip (.branch 3 1 .skip (.bad 1680)))) (.branch 2 2 (.branch 3 1 (.branch 0 4 .skip (.branch 1 6 .skip (.bad 1676))) (.bad 1678)) (.branch 0 4 (.branch 1 5 (.branch 3 1 .skip (.bad 1679)) (.bad 1677)) (.bad 1681)))))) (.branch 1 6 (.branch 1 5 (.branch 1 4 (.branch 3 1 (.branch 0 5 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 1682))) (.branch 1 2 .skip (.bad 1684)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 4 .skip (.bad 1685)) (.bad 1683)))) (.bad 1674)) (.bad 1675)) (.bad 1675)) (.bad 1675))) (.bad 58)) (.bad 54)) (.bad 640)) (.bad 640)) (.bad 640)) (.bad 640)) (.bad 67)) (.bad 66)) (.bad 65)) (.bad 644)) (.bad 648)) (.bad 641))
theorem node939_ok : node939.valid bad endpoint (put (put lower 2 1) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8)=true := by decide +kernel

def node391 : Tree 2205 125 := .branch 4 4 node392 node939
theorem node391_ok : node391.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node392_ok,node939_ok⟩
end Exhaustive50

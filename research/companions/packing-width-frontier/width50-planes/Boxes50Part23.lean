import Bounds50
import Boxes50Part22
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node952 : Tree 2205 125 := (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 0 1 .skip (.branch 1 1 (.branch 0 5 .skip (.branch 6 1 .skip (.bad 1691))) (.branch 6 1 .skip (.bad 1702)))) (.branch 1 2 (.branch 6 1 (.branch 0 5 (.branch 0 4 .skip (.branch 1 1 .skip (.row 83))) (.bad 1690)) (.bad 749)) (.bad 1697))) (.branch 6 1 (.branch 5 1 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 0 4 (.branch 1 2 .skip (.row 84)) (.bad 1703)))) (.bad 1700)) (.branch 0 1 (.branch 1 1 (.branch 5 1 (.row 85) (.bad 691)) (.bad 935)) (.bad 748)))) (.branch 5 1 (.branch 4 1 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 2 .skip (.branch 0 5 (.row 86) (.bad 1705))))) (.bad 1699)) (.branch 0 1 (.branch 1 2 (.branch 6 1 .skip (.bad 689)) (.bad 982)) (.bad 1704))) (.bad 1698)))
theorem node952_ok : node952.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0) 1 2)=true := by decide +kernel

def node953 : Tree 2205 125 := (.branch 5 1 (.branch 4 1 (.branch 6 1 (.branch 3 1 (.branch 0 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 4 .skip (.branch 0 5 (.row 88) (.row 87))))) (.branch 0 2 .skip (.bad 1687)))) (.branch 0 3 (.branch 1 4 (.branch 0 2 .skip (.row 89)) (.branch 0 1 (.branch 1 5 (.row 90) (.bad 1695)) (.bad 1708))) (.bad 1706))) (.bad 978)) (.branch 0 3 (.branch 1 4 (.branch 3 1 (.branch 0 2 (.branch 6 1 (.branch 0 1 .skip (.row 91)) (.bad 935)) (.bad 1707)) (.bad 982)) (.bad 1696)) (.bad 1707))) (.bad 1697))
theorem node953_ok : node953.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0)=true := by decide +kernel

def node951 : Tree 2205 125 := .branch 1 3 node952 node953
theorem node951_ok : node951.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node952_ok,node953_ok⟩

def node954 : Tree 2205 125 := (.bad 25)
theorem node954_ok : node954.valid bad endpoint (put (put (put lower 2 1) 2 9) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5)=true := by decide +kernel

def node950 : Tree 2205 125 := .branch 9 1 node951 node954
theorem node950_ok : node950.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1) 1 5)=true := Bool.and_eq_true_iff.mpr ⟨node951_ok,node954_ok⟩

def node955 : Tree 2205 125 := (.branch 0 1 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.row 92) (.bad 25)) (.bad 978)) (.bad 1697)) (.bad 1696)) (.bad 1695)) (.bad 1701))
theorem node955_ok : node955.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1)=true := by decide +kernel

def node949 : Tree 2205 125 := .branch 1 6 node950 node955
theorem node949_ok : node949.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node950_ok,node955_ok⟩

def node956 : Tree 2205 125 := (.bad 10)
theorem node956_ok : node956.valid bad endpoint (put (put (put lower 2 1) 2 9) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6)=true := by decide +kernel

def node948 : Tree 2205 125 := .branch 9 2 node949 node956
theorem node948_ok : node948.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node949_ok,node956_ok⟩

def node957 : Tree 2205 125 := (.bad 655)
theorem node957_ok : node957.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7)=true := by decide +kernel

def node947 : Tree 2205 125 := .branch 1 7 node948 node957
theorem node947_ok : node947.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node948_ok,node957_ok⟩

def node958 : Tree 2205 125 := (.bad 655)
theorem node958_ok : node958.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8)=true := by decide +kernel

def node946 : Tree 2205 125 := .branch 1 8 node947 node958
theorem node946_ok : node946.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node947_ok,node958_ok⟩

def node959 : Tree 2205 125 := (.bad 655)
theorem node959_ok : node959.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9)=true := by decide +kernel

def node945 : Tree 2205 125 := .branch 1 9 node946 node959
theorem node945_ok : node945.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node946_ok,node959_ok⟩

def node960 : Tree 2205 125 := (.bad 655)
theorem node960_ok : node960.valid bad endpoint (put (put (put lower 2 1) 2 9) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0)=true := by decide +kernel

def node944 : Tree 2205 125 := .branch 1 10 node945 node960
theorem node944_ok : node944.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node945_ok,node960_ok⟩

def node961 : Tree 2205 125 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 672)) (.bad 760)) (.bad 759)) (.bad 757)) (.bad 754)) (.bad 1694)) (.bad 1686))
theorem node961_ok : node961.valid bad endpoint (put (put (put lower 2 1) 2 9) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0)=true := by decide +kernel

def node943 : Tree 2205 125 := .branch 8 1 node944 node961
theorem node943_ok : node943.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node944_ok,node961_ok⟩

def node962 : Tree 2205 125 := (.branch 1 1 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 3 1 .skip (.branch 0 1 (.row 93) (.bad 747))) (.bad 682)) (.bad 761)) (.bad 716)) (.bad 715)) (.bad 713)) (.bad 1688)) (.bad 1693))
theorem node962_ok : node962.valid bad endpoint (put (put (put lower 2 1) 2 9) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1)=true := by decide +kernel

def node942 : Tree 2205 125 := .branch 7 1 node943 node962
theorem node942_ok : node942.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node943_ok,node962_ok⟩

def node963 : Tree 2205 125 := (.branch 1 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 0 5 (.branch 9 1 (.branch 3 3 (.branch 0 4 .skip (.row 95)) (.branch 0 1 (.row 94) (.bad 727))) (.bad 693)) (.bad 1689)) (.bad 755)) (.bad 711)) (.bad 1699)) (.bad 699)) (.bad 687)) (.bad 1692))
theorem node963_ok : node963.valid bad endpoint (put (put (put lower 2 1) 2 9) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1)=true := by decide +kernel

def node941 : Tree 2205 125 := .branch 3 2 node942 node963
theorem node941_ok : node941.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node942_ok,node963_ok⟩

def node964 : Tree 2205 125 := (.bad 14)
theorem node964_ok : node964.valid bad endpoint (put (put (put lower 2 1) 2 9) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9)=true := by decide +kernel

def node940 : Tree 2205 125 := .branch 4 2 node941 node964
theorem node940_ok : node940.valid bad endpoint (put (put lower 2 1) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node941_ok,node964_ok⟩

def node390 : Tree 2205 125 := .branch 2 9 node391 node940
theorem node390_ok : node390.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node391_ok,node940_ok⟩

def node969 : Tree 2205 125 := (.branch 3 3 (.branch 5 1 (.branch 8 1 (.branch 9 2 (.branch 4 1 (.branch 3 2 (.branch 9 1 (.branch 0 5 (.branch 1 4 (.branch 1 3 (.branch 1 1 .skip (.branch 0 1 .skip (.branch 3 1 .skip (.branch 1 2 (.branch 0 3 .skip (.branch 0 4 (.row 97) (.bad 1711))) (.branch 0 2 (.row 96) (.bad 1717)))))) (.branch 3 1 (.branch 0 4 (.branch 0 3 .skip (.row 98)) (.bad 1716)) (.bad 1714))) (.branch 0 2 (.branch 3 1 (.branch 0 1 .skip (.row 99)) (.bad 1714)) (.bad 1715))) (.branch 1 2 (.branch 3 1 .skip (.bad 1711)) (.bad 1716))) (.bad 25)) (.branch 0 3 (.branch 1 1 (.branch 0 2 (.branch 9 1 (.branch 0 1 .skip (.row 100)) (.bad 693)) (.bad 1710)) (.bad 1692)) (.bad 1710))) (.branch 1 1 (.branch 3 2 (.branch 0 5 (.branch 3 1 (.branch 9 1 (.branch 0 4 .skip (.row 101)) (.bad 694)) (.branch 0 1 (.branch 9 1 (.row 102) (.bad 696)) (.bad 1704))) (.bad 1712)) (.bad 687)) (.bad 1713))) (.bad 10)) (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 9 1 (.row 103) (.bad 672)) (.bad 757)) (.bad 754)) (.bad 1694)) (.bad 1686))) (.branch 0 1 (.branch 3 1 (.branch 1 2 (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 695)) (.bad 759)) (.bad 1700)) (.bad 1697)) (.bad 1698)) (.bad 1709))) (.bad 647))
theorem node969_ok : node969.valid bad endpoint (put (put lower 2 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1) 1 4) 6 0) 7 0)=true := by decide +kernel

def node970 : Tree 2205 125 := (.bad 21)
theorem node970_ok : node970.valid bad endpoint (put (put (put lower 2 1) 2 10) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1) 1 4) 6 0)=true := by decide +kernel

def node968 : Tree 2205 125 := .branch 7 1 node969 node970
theorem node968_ok : node968.valid bad endpoint (put (put lower 2 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1) 1 4) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node969_ok,node970_ok⟩

def node971 : Tree 2205 125 := (.bad 18)
theorem node971_ok : node971.valid bad endpoint (put (put (put lower 2 1) 2 10) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1) 1 4)=true := by decide +kernel

def node967 : Tree 2205 125 := .branch 6 1 node968 node971
theorem node967_ok : node967.valid bad endpoint (put (put lower 2 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1) 1 4)=true := Bool.and_eq_true_iff.mpr ⟨node968_ok,node971_ok⟩

def node972 : Tree 2205 125 := (.bad 654)
theorem node972_ok : node972.valid bad endpoint (put (put (put lower 2 1) 2 10) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1)=true := by decide +kernel

def node966 : Tree 2205 125 := .branch 1 5 node967 node972
theorem node966_ok : node966.valid bad endpoint (put (put lower 2 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node967_ok,node972_ok⟩

def node973 : Tree 2205 125 := (.bad 14)
theorem node973_ok : node973.valid bad endpoint (put (put (put lower 2 1) 2 10) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1)=true := by decide +kernel

def node965 : Tree 2205 125 := .branch 4 2 node966 node973
theorem node965_ok : node965.valid bad endpoint (put (put lower 2 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node966_ok,node973_ok⟩

def node389 : Tree 2205 125 := .branch 2 10 node390 node965
theorem node389_ok : node389.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node390_ok,node965_ok⟩

def node991 : Tree 2205 125 := (.branch 3 1 (.branch 1 4 .skip (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 7 (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1731))) (.branch 0 3 (.branch 1 6 .skip (.bad 1732)) (.branch 1 5 .skip (.bad 1733)))) (.branch 0 1 (.branch 2 2 .skip (.bad 1732)) (.bad 1730))))) (.branch 2 2 (.branch 3 2 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 1736)))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1734)) (.bad 1737)))) (.branch 4 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 1721)) (.branch 1 5 .skip (.bad 1738)))) (.bad 470))) (.branch 1 1 .skip (.branch 4 1 (.branch 1 2 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 3 2 .skip (.bad 1742)))) (.branch 0 1 (.branch 3 2 .skip (.bad 1740)) (.branch 1 6 (.branch 0 5 (.branch 3 2 .skip (.bad 1740)) (.bad 1741)) (.bad 1739))))) (.bad 1735)))))
theorem node991_ok : node991.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5) 2 4) 9 0) 2 2)=true := by decide +kernel

def node992 : Tree 2205 125 := (.branch 1 7 (.branch 4 1 (.branch 3 2 (.branch 1 1 .skip (.branch 0 3 (.branch 3 1 (.branch 1 6 .skip (.branch 0 1 .skip (.branch 2 4 .skip (.bad 1746)))) (.branch 1 4 .skip (.branch 1 5 (.branch 2 4 .skip (.bad 1748)) (.bad 1743)))) (.branch 1 4 (.branch 2 4 .skip (.branch 1 2 .skip (.branch 3 1 .skip (.bad 1749)))) (.branch 2 4 (.branch 3 1 (.branch 0 4 .skip (.branch 1 6 .skip (.bad 1745))) (.bad 1747)) (.branch 0 4 (.branch 1 5 (.branch 3 1 .skip (.bad 1748)) (.bad 1746)) (.bad 1750)))))) (.bad 1724)) (.branch 2 4 (.branch 3 1 (.branch 1 3 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 1744)) (.bad 1751))) (.bad 1735)) (.bad 1725))) (.bad 1729))
theorem node992_ok : node992.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5) 2 4) 9 0)=true := by decide +kernel

def node990 : Tree 2205 125 := .branch 2 3 node991 node992
theorem node990_ok : node990.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5) 2 4) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node991_ok,node992_ok⟩

def node993 : Tree 2205 125 := (.bad 88)
theorem node993_ok : node993.valid bad endpoint (put (put (put lower 2 1) 6 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5) 2 4)=true := by decide +kernel
end Exhaustive50

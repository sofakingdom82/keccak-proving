import Bounds51
import Boxes51Part13
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node578 : Tree 2893 209 := (.branch 2 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 2 2 (.branch 1 9 (.branch 10 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 981))) (.branch 0 5 (.branch 1 7 (.branch 2 1 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 980))) (.branch 0 1 .skip (.bad 982))) (.bad 906)) (.bad 979)))) (.bad 164)) (.bad 906)) (.bad 914)) (.bad 170)) (.bad 917)) (.bad 69)) (.bad 914))
theorem node578_ok : node578.valid bad endpoint (put (put lower 4 3) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0)=true := by decide +kernel

def node562 : Tree 2893 209 := .branch 8 1 node563 node578
theorem node562_ok : node562.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node563_ok,node578_ok⟩

def node579 : Tree 2893 209 := (.branch 2 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 8 1 (.branch 1 9 (.branch 10 1 (.branch 1 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 2 .skip (.bad 986)))) (.branch 1 7 (.branch 2 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 988))) (.branch 0 3 (.branch 0 2 (.branch 2 2 .skip (.bad 984)) (.bad 987)) (.bad 987))) (.branch 0 1 (.branch 2 1 .skip (.bad 983)) (.bad 985))))) (.bad 162)) (.bad 905)) (.bad 173)) (.bad 918)) (.bad 916)) (.bad 68)) (.bad 913))
theorem node579_ok : node579.valid bad endpoint (put (put lower 4 3) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9)=true := by decide +kernel

def node561 : Tree 2893 209 := .branch 7 1 node562 node579
theorem node561_ok : node561.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node562_ok,node579_ok⟩

def node580 : Tree 2893 209 := (.branch 2 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 0 2 (.branch 2 2 (.branch 10 1 .skip (.bad 59)) (.bad 989)) .skip) (.bad 906)) (.bad 905)) (.bad 904)) (.bad 902)) (.bad 901)) .skip) (.bad 919))
theorem node580_ok : node580.valid bad endpoint (put (put lower 4 3) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6)=true := by decide +kernel

def node560 : Tree 2893 209 := .branch 1 10 node561 node580
theorem node560_ok : node560.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node561_ok,node580_ok⟩

def node581 : Tree 2893 209 := (.branch 1 1 (.branch 2 8 (.branch 0 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 10 1 .skip (.bad 59)) (.bad 914)) (.bad 913)) (.bad 912)) (.bad 911)) (.bad 910)) (.bad 899)) (.bad 12)) (.bad 900))
theorem node581_ok : node581.valid bad endpoint (put (put lower 4 3) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0)=true := by decide +kernel

def node559 : Tree 2893 209 := .branch 2 7 node560 node581
theorem node559_ok : node559.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node560_ok,node581_ok⟩

def node582 : Tree 2893 209 := (.branch 2 1 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 10 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 907)) (.branch 0 3 (.branch 1 6 .skip (.bad 991)) (.bad 990)))) (.bad 165)) (.bad 163)) (.bad 174)) (.bad 168)) (.bad 167)) (.bad 70)) (.bad 909))
theorem node582_ok : node582.valid bad endpoint (put (put lower 4 3) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1)=true := by decide +kernel

def node558 : Tree 2893 209 := .branch 9 1 node559 node582
theorem node558_ok : node558.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node559_ok,node582_ok⟩

def node583 : Tree 2893 209 := (.branch 2 1 (.branch 4 4 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 1 5 (.branch 10 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 993))) (.bad 161)) (.branch 0 1 (.branch 1 6 (.branch 10 1 .skip (.bad 161)) (.bad 903)) (.bad 992))) (.bad 160)) (.bad 159)) (.bad 172)) (.bad 166)) (.bad 138)) (.bad 66)) (.bad 908))
theorem node583_ok : node583.valid bad endpoint (put (put lower 4 3) 5 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1)=true := by decide +kernel

def node557 : Tree 2893 209 := .branch 5 2 node558 node583
theorem node557_ok : node557.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node558_ok,node583_ok⟩

def node584 : Tree 2893 209 := (.bad 57)
theorem node584_ok : node584.valid bad endpoint (put (put lower 4 3) 7 2) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3)=true := by decide +kernel

def node556 : Tree 2893 209 := .branch 7 2 node557 node584
theorem node556_ok : node556.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node557_ok,node584_ok⟩

def node10 : Tree 2893 209 := .branch 4 3 node11 node556
theorem node10_ok : node10.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node11_ok,node556_ok⟩

def node585 : Tree 2893 209 := (.branch 4 1 (.branch 2 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 1 5 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 4)) (.bad 995)))) (.bad 85)) (.bad 84)) (.bad 83)) (.bad 82)) (.bad 81)) (.branch 2 2 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 1 5 (.branch 10 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 997))) (.bad 85)) (.branch 0 1 (.branch 1 6 (.branch 10 1 .skip (.bad 85)) (.bad 994)) (.bad 996))) (.bad 84)) (.bad 83)) (.bad 82)) (.bad 81)) (.bad 16))) (.bad 53))
theorem node585_ok : node585.valid bad endpoint (put lower 5 4) (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0)=true := by decide +kernel

def node9 : Tree 2893 209 := .branch 5 4 node10 node585
theorem node9_ok : node9.valid bad endpoint lower (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node10_ok,node585_ok⟩

def node598 : Tree 2893 209 := (.branch 4 2 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 2 .skip (.branch 1 8 (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 5 .skip (.branch 0 3 (.branch 2 1 .skip (.bad 1023)) (.branch 1 6 (.branch 2 1 .skip (.bad 1023)) (.bad 1024))))) (.branch 2 1 (.branch 4 1 .skip (.bad 1022)) (.branch 0 1 (.branch 4 1 .skip (.bad 1023)) (.bad 1025)))))) (.branch 0 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 1022))) (.branch 0 2 (.branch 5 1 .skip (.branch 2 1 (.branch 4 1 .skip (.bad 1022)) (.bad 1025))) (.branch 0 3 (.branch 2 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 1022))) (.branch 4 1 (.branch 5 1 .skip (.bad 1025)) (.bad 1026))) .skip))))) (.branch 0 3 (.branch 5 1 (.branch 2 1 .skip (.branch 4 1 .skip (.bad 1026))) (.bad 999)) .skip)) (.branch 5 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 1 .skip (.bad 1027))) (.branch 1 7 (.branch 2 1 .skip (.bad 1028)) (.bad 1029))) (.bad 1017))) (.bad 1010)))
theorem node598_ok : node598.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4) 10 0) 2 1)=true := by decide +kernel

def node600 : Tree 2893 209 := (.branch 1 1 .skip (.branch 4 2 (.branch 1 2 .skip (.branch 1 10 (.branch 4 1 (.branch 2 3 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 3 .skip (.branch 1 9 (.branch 1 4 .skip (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 4 .skip (.bad 1033))))) (.branch 2 4 (.branch 0 3 .skip (.branch 0 4 (.branch 1 8 .skip (.bad 1032)) (.bad 1034))) (.bad 1021))))) (.branch 0 1 (.branch 2 4 .skip (.bad 1021)) (.bad 1031))))) (.branch 1 6 (.branch 1 3 .skip (.branch 2 4 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 3 .skip (.bad 1039)))) (.branch 0 3 (.branch 1 5 .skip (.bad 1037)) (.bad 1038)))) (.branch 1 9 (.branch 0 5 (.branch 1 7 (.branch 2 3 .skip (.bad 1036)) (.branch 0 1 (.branch 2 3 .skip (.bad 1036)) (.bad 1040))) (.bad 1035)) (.bad 1026)))) (.branch 0 3 (.branch 2 3 (.branch 0 2 (.branch 4 1 .skip (.bad 1026)) .skip) (.bad 1019)) .skip))) (.bad 1018)))
theorem node600_ok : node600.valid bad endpoint (put (put lower 11 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4) 10 0) 5 0)=true := by decide +kernel

def node601 : Tree 2893 209 := (.branch 2 4 (.branch 1 10 (.branch 1 9 (.branch 4 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 3 .skip (.bad 1043))) (.branch 0 5 (.branch 1 7 (.branch 2 3 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 1042))) (.branch 0 1 .skip (.bad 1044))) (.bad 1030)) (.bad 1041)))) (.bad 1023)) (.bad 1030)) (.bad 1030)) (.bad 1004))
theorem node601_ok : node601.valid bad endpoint (put (put (put lower 11 1) 2 2) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4) 10 0)=true := by decide +kernel

def node599 : Tree 2893 209 := .branch 5 1 node600 node601
theorem node599_ok : node599.valid bad endpoint (put (put lower 11 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node600_ok,node601_ok⟩

def node597 : Tree 2893 209 := .branch 2 2 node598 node599
theorem node597_ok : node597.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node598_ok,node599_ok⟩

def node602 : Tree 2893 209 := (.bad 122)
theorem node602_ok : node602.valid bad endpoint (put (put lower 11 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4)=true := by decide +kernel

def node596 : Tree 2893 209 := .branch 10 1 node597 node602
theorem node596_ok : node596.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node597_ok,node602_ok⟩

def node603 : Tree 2893 209 := (.branch 4 1 (.branch 5 1 (.branch 1 5 (.branch 10 1 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 1046))) (.bad 122)) (.branch 0 1 (.branch 1 8 (.branch 1 7 (.branch 10 1 .skip (.bad 122)) (.bad 1021)) (.bad 1021)) (.bad 1045))) (.bad 1004)) (.bad 1003))
theorem node603_ok : node603.valid bad endpoint (put (put lower 11 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5)=true := by decide +kernel

def node595 : Tree 2893 209 := .branch 2 5 node596 node603
theorem node595_ok : node595.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node596_ok,node603_ok⟩

def node604 : Tree 2893 209 := (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 10 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 1047))) (.bad 1020)) (.bad 122)) (.bad 1004)) (.bad 1003)) (.bad 1020))
theorem node604_ok : node604.valid bad endpoint (put (put lower 11 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0)=true := by decide +kernel

def node594 : Tree 2893 209 := .branch 2 6 node595 node604
theorem node594_ok : node594.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node595_ok,node604_ok⟩

def node605 : Tree 2893 209 := (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 10 1 (.branch 1 5 .skip (.branch 1 10 (.branch 1 9 (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 8 .skip (.bad 1048))) (.branch 1 7 .skip (.bad 1049)))) (.branch 1 6 .skip (.branch 1 7 (.branch 2 1 .skip (.bad 1050)) .skip))) (.bad 1006)) (.bad 1000)) (.bad 1000))) (.bad 122)) (.bad 1012)) (.bad 1008)) (.bad 1006))
theorem node605_ok : node605.valid bad endpoint (put (put lower 11 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0)=true := by decide +kernel

def node593 : Tree 2893 209 := .branch 7 1 node594 node605
theorem node593_ok : node593.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node594_ok,node605_ok⟩

def node606 : Tree 2893 209 := (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 10 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 2 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 1053))) (.branch 1 7 (.branch 2 2 .skip (.bad 1055)) (.bad 1054))) (.bad 1052)))) (.branch 0 1 (.branch 2 1 .skip (.bad 1052)) (.bad 1051)))) (.branch 0 1 (.branch 2 1 .skip (.bad 1052)) (.bad 1051))) (.bad 122)) (.bad 1014)) (.bad 1011)) (.bad 1007)) (.bad 1005))
theorem node606_ok : node606.valid bad endpoint (put (put lower 11 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6)=true := by decide +kernel

def node592 : Tree 2893 209 := .branch 6 1 node593 node606
theorem node592_ok : node592.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node593_ok,node606_ok⟩

def node607 : Tree 2893 209 := (.branch 2 8 (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 2 (.branch 10 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 1056))) (.bad 122)) (.branch 0 1 (.branch 1 3 (.branch 10 1 .skip (.bad 122)) (.bad 998)) (.bad 1057))) (.bad 1006)) (.bad 1005)) (.bad 1004)) (.bad 1003)) (.bad 998)) (.bad 27))
theorem node607_ok : node607.valid bad endpoint (put (put lower 11 1) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0)=true := by decide +kernel

def node591 : Tree 2893 209 := .branch 2 7 node592 node607
theorem node591_ok : node591.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node592_ok,node607_ok⟩

def node608 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 1059))) (.branch 0 1 (.branch 1 9 .skip (.bad 1001)) (.bad 1058))))) (.bad 122)) (.bad 1016)) (.bad 1015)) (.bad 1013)) (.bad 1009)) (.bad 1002))
theorem node608_ok : node608.valid bad endpoint (put (put lower 11 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1)=true := by decide +kernel

def node590 : Tree 2893 209 := .branch 8 1 node591 node608
theorem node590_ok : node590.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node591_ok,node608_ok⟩

def node609 : Tree 2893 209 := (.bad 106)
theorem node609_ok : node609.valid bad endpoint (put (put lower 11 1) 7 2) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0)=true := by decide +kernel

def node589 : Tree 2893 209 := .branch 7 2 node590 node609
theorem node589_ok : node589.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node590_ok,node609_ok⟩

def node610 : Tree 2893 209 := (.bad 116)
theorem node610_ok : node610.valid bad endpoint (put (put lower 11 1) 9 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1)=true := by decide +kernel

def node588 : Tree 2893 209 := .branch 9 1 node589 node610
theorem node588_ok : node588.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 4 2) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node589_ok,node610_ok⟩
end Exhaustive51

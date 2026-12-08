import Bounds51
import Boxes51Part11
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node17 : Tree 2893 209 := .branch 1 9 node18 node471
theorem node17_ok : node17.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node18_ok,node471_ok⟩

def node502 : Tree 2893 209 := (.branch 2 10 (.branch 2 9 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 2 4 (.branch 6 1 (.branch 2 3 .skip (.branch 10 1 .skip (.bad 812))) (.branch 10 1 .skip (.bad 808))) (.branch 2 8 (.branch 6 1 (.branch 10 1 (.branch 2 7 .skip (.branch 0 1 (.row 72) (.bad 769))) (.bad 768)) (.branch 0 1 (.branch 2 5 (.branch 10 1 .skip (.bad 214)) (.bad 760)) (.bad 813))) (.bad 143))) (.branch 2 4 (.branch 10 1 (.branch 6 1 (.branch 0 1 .skip (.branch 2 3 .skip (.bad 814))) (.branch 2 1 .skip (.bad 802))) (.bad 765)) (.bad 767))) (.branch 2 4 (.branch 9 1 (.branch 10 1 (.branch 6 1 .skip (.branch 2 1 .skip (.branch 0 1 (.branch 2 2 .skip (.bad 696)) (.bad 815)))) (.bad 764)) (.branch 0 1 (.branch 2 1 (.branch 6 1 (.branch 10 1 .skip (.bad 181)) (.bad 156)) (.bad 689)) (.bad 801))) (.bad 811))) (.branch 2 4 (.branch 8 1 (.branch 10 1 (.branch 9 1 (.branch 2 2 .skip (.branch 6 1 .skip (.bad 816))) (.bad 809)) (.branch 0 1 (.branch 2 1 (.branch 6 1 (.branch 9 1 .skip (.bad 180)) (.bad 155)) (.bad 688)) (.bad 798))) (.branch 2 1 (.branch 6 1 (.branch 9 1 (.branch 10 1 .skip (.bad 179)) (.bad 178)) (.bad 153)) (.bad 773))) (.bad 810))) (.bad 142)) (.bad 141))
theorem node502_ok : node502.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 4 0) 5 0)=true := by decide +kernel

def node503 : Tree 2893 209 := (.branch 10 1 (.branch 2 10 (.branch 2 5 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 5 2 (.branch 2 2 .skip (.branch 6 1 .skip (.branch 0 1 (.branch 2 3 .skip (.bad 781)) (.bad 820)))) (.branch 6 1 (.branch 2 1 .skip (.branch 2 3 .skip (.bad 822))) (.branch 0 1 (.branch 2 1 .skip (.bad 729)) (.bad 821)))) (.branch 2 2 (.branch 5 2 (.branch 6 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 823))) (.bad 680)) (.bad 671)) (.bad 695))) (.branch 2 2 (.branch 5 2 (.branch 6 1 (.branch 9 1 .skip (.bad 146)) (.bad 679)) (.bad 807)) (.bad 819))) (.branch 2 2 (.branch 5 2 (.branch 6 1 (.branch 8 1 (.branch 9 1 .skip (.bad 144)) (.bad 681)) (.bad 817)) (.bad 763)) (.bad 818))) (.bad 805)) (.bad 755)) (.branch 2 1 (.branch 5 2 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 .skip (.bad 148)) (.bad 147)) (.bad 145)) (.bad 149)) (.bad 672)) (.bad 799)))
theorem node503_ok : node503.valid bad endpoint (put (put lower 1 10) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 4 0)=true := by decide +kernel

def node501 : Tree 2893 209 := .branch 5 1 node502 node503
theorem node501_ok : node501.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node502_ok,node503_ok⟩

def node508 : Tree 2893 209 := (.branch 9 1 (.branch 10 1 (.branch 6 1 (.branch 5 1 (.branch 2 4 (.branch 2 3 (.branch 2 1 .skip (.branch 7 1 .skip (.branch 4 2 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 830))) (.bad 829)))) (.branch 7 1 (.branch 0 1 .skip (.branch 4 2 .skip (.bad 831))) (.bad 784))) (.branch 4 2 (.branch 7 1 .skip (.bad 697)) (.bad 766))) (.branch 2 4 (.branch 2 1 (.branch 7 1 .skip (.branch 0 1 (.branch 4 2 .skip (.bad 593)) (.bad 832))) (.branch 2 3 (.branch 7 1 (.branch 4 2 .skip (.branch 0 1 (.branch 2 2 .skip (.bad 794)) (.bad 834))) (.bad 698)) (.bad 833))) (.bad 779))) (.branch 2 4 (.branch 2 3 (.branch 4 2 (.branch 7 1 (.branch 2 1 .skip (.branch 5 1 .skip (.bad 837))) (.bad 772)) (.branch 2 1 (.branch 5 1 (.branch 7 1 .skip (.bad 594)) (.bad 793)) (.bad 836))) (.bad 835)) (.bad 692))) (.branch 2 2 (.branch 4 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 838))) (.bad 162)) (.bad 684)) (.bad 682)) (.bad 806)) (.bad 691))) (.branch 2 2 (.branch 4 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 .skip (.bad 165)) (.bad 686)) (.bad 683)) (.bad 825)) (.bad 762)) (.bad 828)))
theorem node508_ok : node508.valid bad endpoint (put (put lower 1 10) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1) 2 9) 2 4) 8 0)=true := by decide +kernel

def node509 : Tree 2893 209 := (.branch 2 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 10 1 (.branch 4 2 .skip (.branch 0 1 (.branch 2 1 .skip (.bad 687)) (.bad 839))) (.bad 164)) (.bad 163)) (.bad 685)) (.bad 826)) (.bad 771)) (.bad 827))
theorem node509_ok : node509.valid bad endpoint (put (put (put lower 1 10) 4 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1) 2 9) 2 4)=true := by decide +kernel

def node507 : Tree 2893 209 := .branch 8 1 node508 node509
theorem node507_ok : node507.valid bad endpoint (put (put lower 1 10) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1) 2 9) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node508_ok,node509_ok⟩

def node510 : Tree 2893 209 := (.bad 804)
theorem node510_ok : node510.valid bad endpoint (put (put (put lower 1 10) 4 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1) 2 9)=true := by decide +kernel

def node506 : Tree 2893 209 := .branch 2 5 node507 node510
theorem node506_ok : node506.valid bad endpoint (put (put lower 1 10) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node507_ok,node510_ok⟩

def node511 : Tree 2893 209 := (.bad 756)
theorem node511_ok : node511.valid bad endpoint (put (put (put lower 1 10) 4 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1)=true := by decide +kernel

def node505 : Tree 2893 209 := .branch 2 10 node506 node511
theorem node505_ok : node505.valid bad endpoint (put (put lower 1 10) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node506_ok,node511_ok⟩

def node512 : Tree 2893 209 := (.branch 2 1 (.branch 4 2 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 .skip (.bad 161)) (.bad 160)) (.bad 159)) (.bad 591)) (.bad 590)) (.bad 670)) (.bad 824))
theorem node512_ok : node512.valid bad endpoint (put (put (put lower 1 10) 4 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1)=true := by decide +kernel

def node504 : Tree 2893 209 := .branch 5 2 node505 node512
theorem node504_ok : node504.valid bad endpoint (put (put lower 1 10) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node505_ok,node512_ok⟩

def node500 : Tree 2893 209 := .branch 4 1 node501 node504
theorem node500_ok : node500.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node501_ok,node504_ok⟩

def node513 : Tree 2893 209 := .skip
theorem node513_ok : node513.valid bad endpoint (put (put lower 1 10) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2)=true := by decide +kernel

def node499 : Tree 2893 209 := .branch 0 2 node500 node513
theorem node499_ok : node499.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node500_ok,node513_ok⟩

def node514 : Tree 2893 209 := .skip
theorem node514_ok : node514.valid bad endpoint (put (put lower 1 10) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10)=true := by decide +kernel

def node498 : Tree 2893 209 := .branch 0 3 node499 node514
theorem node498_ok : node498.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node499_ok,node514_ok⟩

def node16 : Tree 2893 209 := .branch 1 10 node17 node498
theorem node16_ok : node16.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node17_ok,node498_ok⟩

def node515 : Tree 2893 209 := (.branch 1 5 (.branch 4 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 5 2 (.branch 1 4 (.branch 6 1 (.branch 5 1 (.branch 10 1 (.branch 0 5 (.branch 0 1 .skip (.branch 1 2 .skip (.branch 1 3 (.branch 0 3 .skip (.branch 0 4 (.row 74) (.bad 841))) (.branch 0 2 (.row 73) (.bad 843))))) (.branch 1 1 .skip (.bad 841))) (.bad 26)) (.branch 0 3 (.branch 1 1 (.branch 0 2 (.branch 10 1 (.branch 0 1 .skip (.row 75)) (.bad 213)) (.bad 840)) (.bad 755)) (.bad 840))) (.branch 0 1 (.branch 1 1 (.branch 5 1 (.branch 10 1 (.row 76) (.bad 214)) (.bad 757)) (.bad 842)) (.bad 751))) (.bad 140)) (.bad 15)) (.bad 24)) (.bad 22)) (.bad 20)) (.bad 11)) (.bad 140))
theorem node515_ok : node515.valid bad endpoint (put lower 2 11) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11)=true := by decide +kernel

def node15 : Tree 2893 209 := .branch 2 11 node16 node515
theorem node15_ok : node15.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11)=true := Bool.and_eq_true_iff.mpr ⟨node16_ok,node515_ok⟩

def node516 : Tree 2893 209 := (.branch 4 1 (.branch 1 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 1 2 (.branch 10 1 (.branch 0 3 (.branch 0 2 .skip (.branch 1 1 .skip (.row 78))) (.branch 1 1 (.branch 0 4 .skip (.branch 0 5 (.row 79) (.row 77))) (.bad 844))) (.bad 26)) (.branch 0 1 (.branch 1 3 (.branch 10 1 (.row 80) (.bad 26)) (.bad 139)) (.bad 845))) (.bad 24)) (.bad 22)) (.bad 20)) (.bad 17)) (.bad 14)) (.bad 139)) (.bad 11))
theorem node516_ok : node516.valid bad endpoint (put lower 2 12) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1)=true := by decide +kernel

def node14 : Tree 2893 209 := .branch 2 12 node15 node516
theorem node14_ok : node14.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node15_ok,node516_ok⟩

def node525 : Tree 2893 209 := (.branch 4 1 (.branch 2 2 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 1 .skip (.bad 857))) (.branch 1 7 (.branch 2 1 .skip (.bad 859)) (.bad 858))) (.bad 847)))) (.branch 0 3 (.branch 5 1 .skip (.bad 847)) .skip))) (.branch 0 3 (.branch 5 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 860))) (.bad 847)) .skip)) (.branch 5 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 861)))) (.bad 855))) (.bad 853))) (.branch 1 1 .skip (.branch 1 10 (.branch 5 1 (.branch 1 2 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 1 4 .skip (.branch 2 2 .skip (.bad 865)))) (.branch 1 8 (.branch 2 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 0 2 (.branch 2 2 .skip (.bad 863)) (.bad 866)) (.bad 866))) (.branch 0 1 (.branch 2 1 .skip (.bad 862)) (.bad 864))))) (.bad 851)) (.bad 846))))
theorem node525_ok : node525.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1) 6 0) 10 0) 2 2)=true := by decide +kernel

def node526 : Tree 2893 209 := (.branch 4 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 5 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 5 .skip (.bad 870)))) (.branch 1 6 (.branch 2 4 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 867))) (.branch 0 3 (.branch 0 2 (.branch 2 5 .skip (.bad 856)) (.bad 871)) (.bad 871))) (.branch 0 1 (.branch 2 4 .skip (.bad 868)) (.bad 869)))) (.bad 853)) (.bad 855)) (.bad 855)) (.bad 855)) (.bad 850))
theorem node526_ok : node526.valid bad endpoint (put (put lower 7 2) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1) 6 0) 10 0)=true := by decide +kernel

def node524 : Tree 2893 209 := .branch 2 3 node525 node526
theorem node524_ok : node524.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1) 6 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node525_ok,node526_ok⟩

def node527 : Tree 2893 209 := (.bad 105)
theorem node527_ok : node527.valid bad endpoint (put (put lower 7 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1) 6 0)=true := by decide +kernel

def node523 : Tree 2893 209 := .branch 10 1 node524 node527
theorem node523_ok : node523.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node524_ok,node527_ok⟩

def node528 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 10 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 848)) (.branch 1 6 .skip (.bad 872)))) (.bad 105)) (.bad 854)) (.bad 852)) (.bad 849))
theorem node528_ok : node528.valid bad endpoint (put (put lower 7 2) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1)=true := by decide +kernel

def node522 : Tree 2893 209 := .branch 6 1 node523 node528
theorem node522_ok : node522.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node523_ok,node528_ok⟩

def node529 : Tree 2893 209 := (.bad 76)
theorem node529_ok : node529.valid bad endpoint (put (put lower 7 2) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1)=true := by decide +kernel

def node521 : Tree 2893 209 := .branch 5 2 node522 node529
theorem node521_ok : node521.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node522_ok,node529_ok⟩

def node530 : Tree 2893 209 := (.bad 57)
theorem node530_ok : node530.valid bad endpoint (put (put lower 7 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0)=true := by decide +kernel

def node520 : Tree 2893 209 := .branch 4 2 node521 node530
theorem node520_ok : node520.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node521_ok,node530_ok⟩

def node531 : Tree 2893 209 := (.bad 104)
theorem node531_ok : node531.valid bad endpoint (put (put lower 7 2) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0)=true := by decide +kernel

def node519 : Tree 2893 209 := .branch 9 1 node520 node531
theorem node519_ok : node519.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node520_ok,node531_ok⟩

def node532 : Tree 2893 209 := (.bad 103)
theorem node532_ok : node532.valid bad endpoint (put (put lower 7 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5)=true := by decide +kernel

def node518 : Tree 2893 209 := .branch 8 1 node519 node532
theorem node518_ok : node518.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node519_ok,node532_ok⟩

def node533 : Tree 2893 209 := (.bad 21)
theorem node533_ok : node533.valid bad endpoint (put (put lower 7 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12)=true := by decide +kernel

def node517 : Tree 2893 209 := .branch 2 6 node518 node533
theorem node517_ok : node517.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12)=true := Bool.and_eq_true_iff.mpr ⟨node518_ok,node533_ok⟩
end Exhaustive51

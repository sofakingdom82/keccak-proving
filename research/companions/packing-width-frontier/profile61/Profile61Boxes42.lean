import Profile61Boxes41
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows18
import Profile61Rows2
import Profile61Rows24
import Profile61Rows25
import Profile61Rows32
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows6
import Profile61Rows7
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3780 : Tree := (.bad r3723)
theorem valid3780 : node3780.valid ![2,2,3,2,0,4,0,0] ![5,2,3,2,4,4,3,2]=true := by decide +kernel
def node3781 : Tree := .branch 5 4 node3779 node3780
theorem valid3781 : node3781.valid ![2,2,3,2,0,0,0,0] ![5,2,3,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3779,valid3780⟩
def node3782 : Tree := .branch 0 2 node3770 node3781
theorem valid3782 : node3782.valid ![1,2,3,2,0,0,0,0] ![5,2,3,2,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3770,valid3781⟩
def node3783 : Tree := (.bad r2712)
theorem valid3783 : node3783.valid ![1,2,3,2,5,0,0,0] ![5,2,3,2,5,4,3,2]=true := by decide +kernel
def node3784 : Tree := .branch 4 5 node3782 node3783
theorem valid3784 : node3784.valid ![1,2,3,2,0,0,0,0] ![5,2,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3782,valid3783⟩
def node3785 : Tree := .branch 0 1 node3769 node3784
theorem valid3785 : node3785.valid ![0,2,3,2,0,0,0,0] ![5,2,3,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3769,valid3784⟩
def node3786 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r931))) (.bad r388))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r324))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r934))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392)) (.bad r727))) (.bad r391)) (.bad r933))) (.bad r726)) (.bad r932)))
theorem valid3786 : node3786.valid ![0,2,3,3,0,0,0,0] ![0,2,3,3,4,3,2,2]=true := by decide +kernel
def node3787 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r398)) (.bad r400)))) (.branch 4 2 (.branch 5 1 .skip (.bad r731)) (.bad r937))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r936))) (.bad r331)) (.bad r730)))
theorem valid3787 : node3787.valid ![0,2,3,4,0,0,0,0] ![0,2,3,4,3,2,2,2]=true := by decide +kernel
def node3788 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r336))) (.bad r939))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r405))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r406))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r338)) (.bad r403)) (.bad r734))) (.bad r404))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 7 1 .skip (.bad r349))) (.branch 7 1 (.branch 3 8 .skip (.bad r414)) (.bad r341))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409)) (.bad r941))) (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 3 8 (.branch 5 1 .skip (.bad r412)) (.bad r916))) (.bad r410)) (.bad r736))) (.bad r735)) (.bad r940))) (.bad r401)) (.bad r938))
theorem valid3788 : node3788.valid ![0,2,3,5,0,0,0,0] ![0,2,3,8,3,2,2,2]=true := by decide +kernel
def node3789 : Tree := .branch 3 5 node3787 node3788
theorem valid3789 : node3789.valid ![0,2,3,4,0,0,0,0] ![0,2,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3787,valid3788⟩
def node3790 : Tree := (.bad r732)
theorem valid3790 : node3790.valid ![0,2,3,4,4,0,0,0] ![0,2,3,8,4,2,2,2]=true := by decide +kernel
def node3791 : Tree := .branch 4 4 node3789 node3790
theorem valid3791 : node3791.valid ![0,2,3,4,0,0,0,0] ![0,2,3,8,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3789,valid3790⟩
def node3792 : Tree := (.bad r935)
theorem valid3792 : node3792.valid ![0,2,3,4,0,3,0,0] ![0,2,3,8,4,3,2,2]=true := by decide +kernel
def node3793 : Tree := .branch 5 3 node3791 node3792
theorem valid3793 : node3793.valid ![0,2,3,4,0,0,0,0] ![0,2,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3791,valid3792⟩
def node3794 : Tree := .branch 3 4 node3786 node3793
theorem valid3794 : node3794.valid ![0,2,3,3,0,0,0,0] ![0,2,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3786,valid3793⟩
def node3795 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r931))) (.bad r388))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r934))) (.branch 4 3 (.branch 7 1 .skip (.bad r392)) (.bad r2713))) (.bad r391)) (.bad r933))) (.bad r726)) (.bad r932)))
theorem valid3795 : node3795.valid ![1,2,3,3,0,0,0,0] ![1,2,3,3,4,3,2,2]=true := by decide +kernel
def node3796 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r3728))) (.bad r388)) (.bad r3727))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3728))) (.branch 7 1 (.branch 5 3 .skip (.bad r323)) (.bad r931))) (.bad r388)) (.bad r3727))))
theorem valid3796 : node3796.valid ![2,2,3,3,0,0,0,0] ![5,2,3,3,0,3,2,2]=true := by decide +kernel
def node3797 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r3729))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r728))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r934))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r392)) (.bad r727)) (.bad r2713))) (.bad r391)) (.bad r933))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r3729))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5300))) (.bad r728))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r934))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r392)) (.bad r727)) (.bad r2713))) (.bad r391)) (.bad r933)))) (.bad r726)) (.bad r932))
theorem valid3797 : node3797.valid ![2,2,3,3,1,0,0,0] ![5,2,3,3,4,3,2,2]=true := by decide +kernel
def node3798 : Tree := .branch 4 1 node3796 node3797
theorem valid3798 : node3798.valid ![2,2,3,3,0,0,0,0] ![5,2,3,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3796,valid3797⟩
def node3799 : Tree := .branch 0 2 node3795 node3798
theorem valid3799 : node3799.valid ![1,2,3,3,0,0,0,0] ![5,2,3,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3795,valid3798⟩
def node3800 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r2715))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r400)) (.bad r731)) (.bad r936))) (.bad r331)) (.bad r730)) (.bad r2714)))
theorem valid3800 : node3800.valid ![1,2,3,4,0,0,0,0] ![1,2,3,4,3,2,2,2]=true := by decide +kernel
def node3801 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r734)))) (.branch 4 1 (.branch 5 1 .skip (.bad r939)) (.bad r2717))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r733)) (.bad r2716))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r737))) (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r2659))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r916)) (.bad r410)) (.bad r736)) (.bad r2658))) (.bad r735)) (.bad r940))) (.bad r2657)) (.bad r401)) (.bad r938))
theorem valid3801 : node3801.valid ![1,2,3,5,0,0,0,0] ![1,2,3,8,3,2,2,2]=true := by decide +kernel
def node3802 : Tree := .branch 3 5 node3800 node3801
theorem valid3802 : node3802.valid ![1,2,3,4,0,0,0,0] ![1,2,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3800,valid3801⟩
def node3803 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r2715))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r400)) (.bad r731)) (.bad r936))) (.bad r730)) (.bad r2714))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330)) (.bad r5301))) (.bad r396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r937))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r2715))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r400)) (.bad r5302))) (.bad r731)) (.bad r936))) (.bad r730)) (.bad r2714))))
theorem valid3803 : node3803.valid ![2,2,3,4,0,0,0,0] ![5,2,3,4,3,2,2,1]=true := by decide +kernel
def node3804 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r734)))) (.branch 4 1 (.branch 5 1 .skip (.bad r939)) (.bad r2717))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r733)) (.bad r2716))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r737))) (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r2659))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r916)) (.bad r410)) (.bad r736)) (.bad r2658))) (.bad r735)) (.bad r940)))
theorem valid3804 : node3804.valid ![2,2,3,5,0,0,0,0] ![2,2,3,8,2,2,1,1]=true := by decide +kernel
def node3805 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r404)) (.bad r5304))) (.bad r734))) (.branch 4 1 (.branch 5 1 .skip (.bad r939)) (.bad r2717))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r406)) (.bad r5305))) (.bad r733)) (.bad r2716))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 8 .skip (.bad r6482))) (.branch 0 4 (.branch 3 7 .skip (.bad r737)) (.bad r5307))) (.branch 0 4 (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r2659)) (.bad r5308))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r916)) (.bad r5198))) (.bad r410)) (.bad r736)) (.bad r2658))) (.bad r735)) (.bad r940)))
theorem valid3805 : node3805.valid ![3,2,3,5,0,0,0,0] ![5,2,3,8,2,2,1,1]=true := by decide +kernel
def node3806 : Tree := .branch 0 3 node3804 node3805
theorem valid3806 : node3806.valid ![2,2,3,5,0,0,0,0] ![5,2,3,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3804,valid3805⟩
def node3807 : Tree := (.bad r2657)
theorem valid3807 : node3807.valid ![2,2,3,5,3,0,0,0] ![5,2,3,8,3,2,1,1]=true := by decide +kernel
def node3808 : Tree := .branch 4 3 node3806 node3807
theorem valid3808 : node3808.valid ![2,2,3,5,0,0,0,0] ![5,2,3,8,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3806,valid3807⟩
def node3809 : Tree := (.bad r938)
theorem valid3809 : node3809.valid ![2,2,3,5,0,0,2,0] ![5,2,3,8,3,2,2,1]=true := by decide +kernel
def node3810 : Tree := .branch 6 2 node3808 node3809
theorem valid3810 : node3810.valid ![2,2,3,5,0,0,0,0] ![5,2,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3808,valid3809⟩
def node3811 : Tree := .branch 3 5 node3803 node3810
theorem valid3811 : node3811.valid ![2,2,3,4,0,0,0,0] ![5,2,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3803,valid3810⟩
def node3812 : Tree := (.bad r3730)
theorem valid3812 : node3812.valid ![2,2,3,4,0,0,0,2] ![5,2,3,8,3,2,2,2]=true := by decide +kernel
def node3813 : Tree := .branch 7 2 node3811 node3812
theorem valid3813 : node3813.valid ![2,2,3,4,0,0,0,0] ![5,2,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3811,valid3812⟩
def node3814 : Tree := .branch 0 2 node3802 node3813
theorem valid3814 : node3814.valid ![1,2,3,4,0,0,0,0] ![5,2,3,8,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3802,valid3813⟩
def node3815 : Tree := (.bad r732)
theorem valid3815 : node3815.valid ![1,2,3,4,4,0,0,0] ![5,2,3,8,4,2,2,2]=true := by decide +kernel
def node3816 : Tree := .branch 4 4 node3814 node3815
theorem valid3816 : node3816.valid ![1,2,3,4,0,0,0,0] ![5,2,3,8,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3814,valid3815⟩
def node3817 : Tree := (.bad r935)
theorem valid3817 : node3817.valid ![1,2,3,4,0,3,0,0] ![5,2,3,8,4,3,2,2]=true := by decide +kernel
def node3818 : Tree := .branch 5 3 node3816 node3817
theorem valid3818 : node3818.valid ![1,2,3,4,0,0,0,0] ![5,2,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3816,valid3817⟩
def node3819 : Tree := .branch 3 4 node3799 node3818
theorem valid3819 : node3819.valid ![1,2,3,3,0,0,0,0] ![5,2,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3799,valid3818⟩
def node3820 : Tree := .branch 0 1 node3794 node3819
theorem valid3820 : node3820.valid ![0,2,3,3,0,0,0,0] ![5,2,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3794,valid3819⟩
def node3821 : Tree := (.bad r394)
theorem valid3821 : node3821.valid ![0,2,3,3,5,0,0,0] ![5,2,3,8,5,3,2,2]=true := by decide +kernel
def node3822 : Tree := .branch 4 5 node3820 node3821
theorem valid3822 : node3822.valid ![0,2,3,3,0,0,0,0] ![5,2,3,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3820,valid3821⟩
def node3823 : Tree := (.bad r389)
theorem valid3823 : node3823.valid ![0,2,3,3,0,4,0,0] ![5,2,3,8,5,4,2,2]=true := by decide +kernel
def node3824 : Tree := .branch 5 4 node3822 node3823
theorem valid3824 : node3824.valid ![0,2,3,3,0,0,0,0] ![5,2,3,8,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3822,valid3823⟩
def node3825 : Tree := (.bad r930)
theorem valid3825 : node3825.valid ![0,2,3,3,0,0,3,0] ![5,2,3,8,5,4,3,2]=true := by decide +kernel
def node3826 : Tree := .branch 6 3 node3824 node3825
theorem valid3826 : node3826.valid ![0,2,3,3,0,0,0,0] ![5,2,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3824,valid3825⟩
def node3827 : Tree := .branch 3 3 node3785 node3826
theorem valid3827 : node3827.valid ![0,2,3,2,0,0,0,0] ![5,2,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3785,valid3826⟩
def node3828 : Tree := (.bad r377)
theorem valid3828 : node3828.valid ![0,2,3,2,0,0,0,3] ![5,2,3,8,5,4,3,3]=true := by decide +kernel
def node3829 : Tree := .branch 7 3 node3827 node3828
theorem valid3829 : node3829.valid ![0,2,3,2,0,0,0,0] ![5,2,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3827,valid3828⟩
def node3830 : Tree := .branch 3 2 node3768 node3829
theorem valid3830 : node3830.valid ![0,2,3,1,0,0,0,0] ![5,2,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3768,valid3829⟩
def node3831 : Tree := (.bad r924)
theorem valid3831 : node3831.valid ![0,2,3,1,6,0,0,0] ![5,2,3,8,6,4,3,3]=true := by decide +kernel
def node3832 : Tree := .branch 4 6 node3830 node3831
theorem valid3832 : node3832.valid ![0,2,3,1,0,0,0,0] ![5,2,3,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3830,valid3831⟩
def node3833 : Tree := (.bad r369)
theorem valid3833 : node3833.valid ![0,2,3,1,0,5,0,0] ![5,2,3,8,6,5,3,3]=true := by decide +kernel
def node3834 : Tree := .branch 5 5 node3832 node3833
theorem valid3834 : node3834.valid ![0,2,3,1,0,0,0,0] ![5,2,3,8,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3832,valid3833⟩
def node3835 : Tree := (.bad r366)
theorem valid3835 : node3835.valid ![0,2,3,1,0,0,4,0] ![5,2,3,8,6,5,4,3]=true := by decide +kernel
def node3836 : Tree := .branch 6 4 node3834 node3835
theorem valid3836 : node3836.valid ![0,2,3,1,0,0,0,0] ![5,2,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3834,valid3835⟩
def node3837 : Tree := .branch 3 1 node3747 node3836
theorem valid3837 : node3837.valid ![0,2,3,0,0,0,0,0] ![5,2,3,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3747,valid3836⟩
def node3838 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r1124))) (.bad r209)) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3838 : node3838.valid ![0,3,3,0,0,0,0,0] ![0,3,3,0,0,5,4,3]=true := by decide +kernel
def node3839 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.bad r4)) (.bad r353))) (.bad r286))))
theorem valid3839 : node3839.valid ![1,3,3,0,0,0,0,0] ![5,3,3,0,0,0,4,3]=true := by decide +kernel
def node3840 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r1124))) (.bad r209)) (.bad r355))) (.bad r287)))
theorem valid3840 : node3840.valid ![1,3,3,0,0,1,0,0] ![1,3,3,0,0,5,3,2]=true := by decide +kernel
def node3841 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287)))
theorem valid3841 : node3841.valid ![2,3,3,0,0,1,0,0] ![2,3,3,0,0,4,3,2]=true := by decide +kernel
def node3842 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r288))) (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r1124))) (.bad r209)) (.bad r355))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r1124)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r6758)))) (.bad r287)))
theorem valid3842 : node3842.valid ![3,3,3,0,0,1,0,0] ![5,3,3,0,0,4,3,2]=true := by decide +kernel
def node3843 : Tree := .branch 0 3 node3841 node3842
theorem valid3843 : node3843.valid ![2,3,3,0,0,1,0,0] ![5,3,3,0,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3841,valid3842⟩
def node3844 : Tree := (.bad r3816)
theorem valid3844 : node3844.valid ![2,3,3,0,0,5,0,0] ![5,3,3,0,0,5,3,2]=true := by decide +kernel
def node3845 : Tree := .branch 5 5 node3843 node3844
theorem valid3845 : node3845.valid ![2,3,3,0,0,1,0,0] ![5,3,3,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3843,valid3844⟩
def node3846 : Tree := .branch 0 2 node3840 node3845
theorem valid3846 : node3846.valid ![1,3,3,0,0,1,0,0] ![5,3,3,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3840,valid3845⟩
def node3847 : Tree := (.bad r207)
theorem valid3847 : node3847.valid ![1,3,3,0,0,1,4,0] ![5,3,3,0,0,5,4,2]=true := by decide +kernel
def node3848 : Tree := .branch 6 4 node3846 node3847
theorem valid3848 : node3848.valid ![1,3,3,0,0,1,0,0] ![5,3,3,0,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3846,valid3847⟩
def node3849 : Tree := (.bad r354)
theorem valid3849 : node3849.valid ![1,3,3,0,0,1,0,3] ![5,3,3,0,0,5,4,3]=true := by decide +kernel
def node3850 : Tree := .branch 7 3 node3848 node3849
theorem valid3850 : node3850.valid ![1,3,3,0,0,1,0,0] ![5,3,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3848,valid3849⟩
def node3851 : Tree := .branch 5 1 node3839 node3850
theorem valid3851 : node3851.valid ![1,3,3,0,0,0,0,0] ![5,3,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3839,valid3850⟩
def node3852 : Tree := .branch 0 1 node3838 node3851
theorem valid3852 : node3852.valid ![0,3,3,0,0,0,0,0] ![5,3,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3838,valid3851⟩
def node3853 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r1126))) (.bad r291)) (.bad r1125))) (.bad r24)) (.bad r357))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r1128))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r295))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r1131))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r918))) (.bad r363)) (.bad r1130))) (.bad r917)) (.bad r1129))) (.bad r361)) (.bad r214)) (.bad r1127)))
theorem valid3853 : node3853.valid ![0,3,3,0,1,0,0,0] ![0,3,3,0,6,4,3,3]=true := by decide +kernel
def node3854 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r1126))) (.bad r291)) (.bad r1125))) (.bad r24)) (.bad r357))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r211)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1126)) (.bad r3817))) (.bad r291)) (.bad r1125))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1126))) (.branch 5 3 (.branch 7 1 .skip (.bad r358)) (.bad r3817))) (.bad r291)) (.bad r1125)))) (.bad r24)) (.bad r357))))
theorem valid3854 : node3854.valid ![1,3,3,0,1,0,0,0] ![5,3,3,0,1,4,3,3]=true := by decide +kernel
def node3855 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r1128))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r1131))) (.branch 4 5 (.branch 7 1 .skip (.bad r364)) (.bad r2783))) (.bad r363)) (.bad r1130))) (.bad r917)) (.bad r1129)))
theorem valid3855 : node3855.valid ![1,3,3,0,2,0,0,0] ![1,3,3,0,6,3,2,2]=true := by decide +kernel
def node3856 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r3819))) (.bad r360)) (.bad r3818))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3819))) (.branch 7 1 (.branch 5 3 .skip (.bad r294)) (.bad r1128))) (.bad r360)) (.bad r3818))))
theorem valid3856 : node3856.valid ![2,3,3,0,2,0,0,0] ![5,3,3,0,2,3,2,2]=true := by decide +kernel
def node3857 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r3820))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r919))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r1131))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r364)) (.bad r918)) (.bad r2783))) (.bad r363)) (.bad r1130))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r3820))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 6 .skip (.bad r5458))) (.bad r919))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r1131))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r364)) (.bad r918)) (.bad r2783))) (.bad r363)) (.bad r1130)))) (.bad r917)) (.bad r1129))
theorem valid3857 : node3857.valid ![2,3,3,0,3,0,0,0] ![5,3,3,0,6,3,2,2]=true := by decide +kernel
def node3858 : Tree := .branch 4 3 node3856 node3857
theorem valid3858 : node3858.valid ![2,3,3,0,2,0,0,0] ![5,3,3,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3856,valid3857⟩
def node3859 : Tree := .branch 0 2 node3855 node3858
theorem valid3859 : node3859.valid ![1,3,3,0,2,0,0,0] ![5,3,3,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3855,valid3858⟩
def node3860 : Tree := (.bad r361)
theorem valid3860 : node3860.valid ![1,3,3,0,2,4,0,0] ![5,3,3,0,6,4,2,2]=true := by decide +kernel
def node3861 : Tree := .branch 5 4 node3859 node3860
theorem valid3861 : node3861.valid ![1,3,3,0,2,0,0,0] ![5,3,3,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3859,valid3860⟩
def node3862 : Tree := (.bad r214)
theorem valid3862 : node3862.valid ![1,3,3,0,2,0,0,3] ![5,3,3,0,6,4,2,3]=true := by decide +kernel
def node3863 : Tree := .branch 7 3 node3861 node3862
theorem valid3863 : node3863.valid ![1,3,3,0,2,0,0,0] ![5,3,3,0,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3861,valid3862⟩
def node3864 : Tree := (.bad r1127)
theorem valid3864 : node3864.valid ![1,3,3,0,2,0,3,0] ![5,3,3,0,6,4,3,3]=true := by decide +kernel
def node3865 : Tree := .branch 6 3 node3863 node3864
theorem valid3865 : node3865.valid ![1,3,3,0,2,0,0,0] ![5,3,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3863,valid3864⟩
def node3866 : Tree := .branch 4 2 node3854 node3865
theorem valid3866 : node3866.valid ![1,3,3,0,1,0,0,0] ![5,3,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3854,valid3865⟩
def node3867 : Tree := .branch 0 1 node3853 node3866
theorem valid3867 : node3867.valid ![0,3,3,0,1,0,0,0] ![5,3,3,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3853,valid3866⟩
def node3868 : Tree := (.bad r292)
theorem valid3868 : node3868.valid ![0,3,3,0,1,5,0,0] ![5,3,3,0,6,5,3,3]=true := by decide +kernel
def node3869 : Tree := .branch 5 5 node3867 node3868
theorem valid3869 : node3869.valid ![0,3,3,0,1,0,0,0] ![5,3,3,0,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3867,valid3868⟩

end
end Profile61

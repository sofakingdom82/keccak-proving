import Profile61Boxes8
import Profile61Rows0
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows24
import Profile61Rows25
import Profile61Rows26
import Profile61Rows29
import Profile61Rows30
import Profile61Rows31
import Profile61Rows34
import Profile61Rows35
import Profile61Rows38
import Profile61Rows6
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node810 : Tree := .branch 4 3 node808 node809
theorem valid810 : node810.valid ![2,2,0,2,2,0,0,0] ![5,2,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid808,valid809⟩
def node811 : Tree := .branch 0 2 node807 node810
theorem valid811 : node811.valid ![1,2,0,2,2,0,0,0] ![5,2,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid807,valid810⟩
def node812 : Tree := (.bad r114)
theorem valid812 : node812.valid ![1,2,0,2,2,4,0,0] ![5,2,0,2,6,4,2,2]=true := by decide +kernel
def node813 : Tree := .branch 5 4 node811 node812
theorem valid813 : node813.valid ![1,2,0,2,2,0,0,0] ![5,2,0,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid811,valid812⟩
def node814 : Tree := (.bad r111)
theorem valid814 : node814.valid ![1,2,0,2,2,0,3,0] ![5,2,0,2,6,4,3,2]=true := by decide +kernel
def node815 : Tree := .branch 6 3 node813 node814
theorem valid815 : node815.valid ![1,2,0,2,2,0,0,0] ![5,2,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid813,valid814⟩
def node816 : Tree := .branch 4 2 node806 node815
theorem valid816 : node816.valid ![1,2,0,2,1,0,0,0] ![5,2,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid806,valid815⟩
def node817 : Tree := .branch 0 1 node805 node816
theorem valid817 : node817.valid ![0,2,0,2,1,0,0,0] ![5,2,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid805,valid816⟩
def node818 : Tree := (.bad r80)
theorem valid818 : node818.valid ![0,2,0,2,1,5,0,0] ![5,2,0,2,6,5,3,2]=true := by decide +kernel
def node819 : Tree := .branch 5 5 node817 node818
theorem valid819 : node819.valid ![0,2,0,2,1,0,0,0] ![5,2,0,2,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid817,valid818⟩
def node820 : Tree := (.bad r75)
theorem valid820 : node820.valid ![0,2,0,2,1,0,4,0] ![5,2,0,2,6,5,4,2]=true := by decide +kernel
def node821 : Tree := .branch 6 4 node819 node820
theorem valid821 : node821.valid ![0,2,0,2,1,0,0,0] ![5,2,0,2,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid819,valid820⟩
def node822 : Tree := (.bad r105)
theorem valid822 : node822.valid ![0,2,0,2,1,0,0,3] ![5,2,0,2,6,5,4,3]=true := by decide +kernel
def node823 : Tree := .branch 7 3 node821 node822
theorem valid823 : node823.valid ![0,2,0,2,1,0,0,0] ![5,2,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid821,valid822⟩
def node824 : Tree := .branch 4 1 node804 node823
theorem valid824 : node824.valid ![0,2,0,2,0,0,0,0] ![5,2,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid804,valid823⟩
def node825 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100)))
theorem valid825 : node825.valid ![0,3,0,2,0,0,0,0] ![0,3,0,2,0,5,4,3]=true := by decide +kernel
def node826 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r67)) (.bad r99))))
theorem valid826 : node826.valid ![1,3,0,2,0,0,0,0] ![5,3,0,2,0,0,4,3]=true := by decide +kernel
def node827 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))) (.bad r70)))
theorem valid827 : node827.valid ![1,3,0,2,0,1,0,0] ![1,3,0,2,0,5,3,2]=true := by decide +kernel
def node828 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))) (.branch 5 5 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r103))) (.bad r102))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r103))) (.bad r102))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r72))) (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))))) (.bad r4599))) (.bad r70)))
theorem valid828 : node828.valid ![2,3,0,2,0,1,0,0] ![5,3,0,2,0,5,3,2]=true := by decide +kernel
def node829 : Tree := .branch 0 2 node827 node828
theorem valid829 : node829.valid ![1,3,0,2,0,1,0,0] ![5,3,0,2,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid827,valid828⟩
def node830 : Tree := (.bad r68)
theorem valid830 : node830.valid ![1,3,0,2,0,1,4,0] ![5,3,0,2,0,5,4,2]=true := by decide +kernel
def node831 : Tree := .branch 6 4 node829 node830
theorem valid831 : node831.valid ![1,3,0,2,0,1,0,0] ![5,3,0,2,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid829,valid830⟩
def node832 : Tree := (.bad r100)
theorem valid832 : node832.valid ![1,3,0,2,0,1,0,3] ![5,3,0,2,0,5,4,3]=true := by decide +kernel
def node833 : Tree := .branch 7 3 node831 node832
theorem valid833 : node833.valid ![1,3,0,2,0,1,0,0] ![5,3,0,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid831,valid832⟩
def node834 : Tree := .branch 5 1 node826 node833
theorem valid834 : node834.valid ![1,3,0,2,0,0,0,0] ![5,3,0,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid826,valid833⟩
def node835 : Tree := .branch 0 1 node825 node834
theorem valid835 : node835.valid ![0,3,0,2,0,0,0,0] ![5,3,0,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid825,valid834⟩
def node836 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r116))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r1048))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r1047))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid836 : node836.valid ![0,3,0,2,1,0,0,0] ![0,3,0,2,6,4,3,2]=true := by decide +kernel
def node837 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r109))) (.branch 5 3 (.branch 7 1 .skip (.bad r107)) (.bad r4600))) (.bad r78)) (.bad r108)))) (.bad r106))))
theorem valid837 : node837.valid ![1,3,0,2,1,0,0,0] ![5,3,0,2,1,4,3,2]=true := by decide +kernel
def node838 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1048))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r1047))) (.bad r117)) (.bad r115)))
theorem valid838 : node838.valid ![1,3,0,2,2,0,0,0] ![1,3,0,2,6,3,2,2]=true := by decide +kernel
def node839 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r113))) (.bad r112)) (.bad r4601))))
theorem valid839 : node839.valid ![2,3,0,2,2,0,0,0] ![5,3,0,2,2,3,2,2]=true := by decide +kernel
def node840 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1048))) (.branch 4 5 (.branch 7 1 .skip (.bad r119)) (.bad r3777))) (.bad r118)) (.bad r1047))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r4603))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1048))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120)) (.bad r3777))) (.bad r118)) (.bad r1047)))) (.bad r117)) (.bad r115))
theorem valid840 : node840.valid ![2,3,0,2,3,0,0,0] ![5,3,0,2,6,3,2,2]=true := by decide +kernel
def node841 : Tree := .branch 4 3 node839 node840
theorem valid841 : node841.valid ![2,3,0,2,2,0,0,0] ![5,3,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid839,valid840⟩
def node842 : Tree := .branch 0 2 node838 node841
theorem valid842 : node842.valid ![1,3,0,2,2,0,0,0] ![5,3,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid838,valid841⟩
def node843 : Tree := (.bad r114)
theorem valid843 : node843.valid ![1,3,0,2,2,4,0,0] ![5,3,0,2,6,4,2,2]=true := by decide +kernel
def node844 : Tree := .branch 5 4 node842 node843
theorem valid844 : node844.valid ![1,3,0,2,2,0,0,0] ![5,3,0,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid842,valid843⟩
def node845 : Tree := (.bad r111)
theorem valid845 : node845.valid ![1,3,0,2,2,0,3,0] ![5,3,0,2,6,4,3,2]=true := by decide +kernel
def node846 : Tree := .branch 6 3 node844 node845
theorem valid846 : node846.valid ![1,3,0,2,2,0,0,0] ![5,3,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid844,valid845⟩
def node847 : Tree := .branch 4 2 node837 node846
theorem valid847 : node847.valid ![1,3,0,2,1,0,0,0] ![5,3,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid837,valid846⟩
def node848 : Tree := .branch 0 1 node836 node847
theorem valid848 : node848.valid ![0,3,0,2,1,0,0,0] ![5,3,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid836,valid847⟩
def node849 : Tree := (.bad r80)
theorem valid849 : node849.valid ![0,3,0,2,1,5,0,0] ![5,3,0,2,6,5,3,2]=true := by decide +kernel
def node850 : Tree := .branch 5 5 node848 node849
theorem valid850 : node850.valid ![0,3,0,2,1,0,0,0] ![5,3,0,2,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid848,valid849⟩
def node851 : Tree := (.bad r75)
theorem valid851 : node851.valid ![0,3,0,2,1,0,4,0] ![5,3,0,2,6,5,4,2]=true := by decide +kernel
def node852 : Tree := .branch 6 4 node850 node851
theorem valid852 : node852.valid ![0,3,0,2,1,0,0,0] ![5,3,0,2,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid850,valid851⟩
def node853 : Tree := (.bad r105)
theorem valid853 : node853.valid ![0,3,0,2,1,0,0,3] ![5,3,0,2,6,5,4,3]=true := by decide +kernel
def node854 : Tree := .branch 7 3 node852 node853
theorem valid854 : node854.valid ![0,3,0,2,1,0,0,0] ![5,3,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid852,valid853⟩
def node855 : Tree := .branch 4 1 node835 node854
theorem valid855 : node855.valid ![0,3,0,2,0,0,0,0] ![5,3,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid835,valid854⟩
def node856 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 7 2 .skip (.bad r71)) (.bad r103))) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100)))
theorem valid856 : node856.valid ![0,4,0,2,0,0,0,0] ![0,4,0,2,0,4,4,3]=true := by decide +kernel
def node857 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100)))
theorem valid857 : node857.valid ![1,4,0,2,0,0,0,0] ![1,4,0,2,0,4,4,3]=true := by decide +kernel
def node858 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 7 3 (.branch 6 4 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r101)))) (.bad r4695))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r4696)))) (.bad r68)) (.bad r100)))
theorem valid858 : node858.valid ![2,4,0,2,0,0,0,0] ![5,4,0,2,0,4,4,3]=true := by decide +kernel
def node859 : Tree := .branch 0 2 node857 node858
theorem valid859 : node859.valid ![1,4,0,2,0,0,0,0] ![5,4,0,2,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid857,valid858⟩
def node860 : Tree := .branch 0 1 node856 node859
theorem valid860 : node860.valid ![0,4,0,2,0,0,0,0] ![5,4,0,2,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid856,valid859⟩
def node861 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r1252))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r1254))) (.bad r112)) (.bad r1253))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r1255))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1048))) (.branch 4 5 (.branch 7 1 .skip (.bad r119)) (.bad r1256))) (.bad r118)) (.bad r1047))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid861 : node861.valid ![0,4,0,2,1,0,0,0] ![0,4,0,2,6,4,3,2]=true := by decide +kernel
def node862 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r1252))) (.bad r78)) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r1254))) (.bad r112)) (.bad r1253))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r118)) (.bad r120)) (.bad r1048))) (.bad r1047))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r89)) (.bad r119))) (.bad r121)) (.bad r1255))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid862 : node862.valid ![1,4,0,2,1,0,0,0] ![1,4,0,2,5,4,3,2]=true := by decide +kernel
def node863 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106)))
theorem valid863 : node863.valid ![2,4,0,2,1,0,0,0] ![2,4,0,2,1,3,3,2]=true := by decide +kernel
def node864 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r107))) (.branch 6 1 (.branch 7 1 .skip (.bad r109)) (.bad r1252))) (.bad r78)) (.bad r108))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r6834)))) (.bad r106)))
theorem valid864 : node864.valid ![3,4,0,2,1,0,0,0] ![5,4,0,2,1,3,3,2]=true := by decide +kernel
def node865 : Tree := .branch 0 3 node863 node864
theorem valid865 : node865.valid ![2,4,0,2,1,0,0,0] ![5,4,0,2,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid863,valid864⟩
def node866 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1254)) (.bad r3893))) (.bad r112)) (.bad r1253))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r1047))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r3895))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r1048)) (.bad r1255))) (.bad r117)) (.bad r115)) (.bad r3894)))
theorem valid866 : node866.valid ![2,4,0,2,2,0,0,0] ![2,4,0,2,5,3,2,2]=true := by decide +kernel
def node867 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1254))) (.branch 5 2 (.branch 7 1 .skip (.bad r113)) (.bad r3893))) (.bad r112)) (.bad r1253))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1047)) (.bad r1256)))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r3895))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120)) (.bad r5575))) (.bad r1048)) (.bad r1255))) (.bad r117)) (.bad r115)) (.bad r3894)))
theorem valid867 : node867.valid ![3,4,0,2,2,0,0,0] ![5,4,0,2,5,3,2,2]=true := by decide +kernel
def node868 : Tree := .branch 0 3 node866 node867
theorem valid868 : node868.valid ![2,4,0,2,2,0,0,0] ![5,4,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid866,valid867⟩
def node869 : Tree := (.bad r111)
theorem valid869 : node869.valid ![2,4,0,2,2,0,3,0] ![5,4,0,2,5,3,3,2]=true := by decide +kernel
def node870 : Tree := .branch 6 3 node868 node869
theorem valid870 : node870.valid ![2,4,0,2,2,0,0,0] ![5,4,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid868,valid869⟩
def node871 : Tree := .branch 4 2 node865 node870
theorem valid871 : node871.valid ![2,4,0,2,1,0,0,0] ![5,4,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid865,valid870⟩
def node872 : Tree := (.bad r3892)
theorem valid872 : node872.valid ![2,4,0,2,1,4,0,0] ![5,4,0,2,5,4,3,2]=true := by decide +kernel
def node873 : Tree := .branch 5 4 node871 node872
theorem valid873 : node873.valid ![2,4,0,2,1,0,0,0] ![5,4,0,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid871,valid872⟩
def node874 : Tree := .branch 0 2 node862 node873
theorem valid874 : node874.valid ![1,4,0,2,1,0,0,0] ![5,4,0,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid862,valid873⟩
def node875 : Tree := (.bad r2832)
theorem valid875 : node875.valid ![1,4,0,2,6,0,0,0] ![5,4,0,2,6,4,3,2]=true := by decide +kernel
def node876 : Tree := .branch 4 6 node874 node875
theorem valid876 : node876.valid ![1,4,0,2,1,0,0,0] ![5,4,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid874,valid875⟩
def node877 : Tree := .branch 0 1 node861 node876
theorem valid877 : node877.valid ![0,4,0,2,1,0,0,0] ![5,4,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid861,valid876⟩
def node878 : Tree := (.bad r75)
theorem valid878 : node878.valid ![0,4,0,2,1,0,4,0] ![5,4,0,2,6,4,4,2]=true := by decide +kernel
def node879 : Tree := .branch 6 4 node877 node878
theorem valid879 : node879.valid ![0,4,0,2,1,0,0,0] ![5,4,0,2,6,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid877,valid878⟩
def node880 : Tree := (.bad r105)
theorem valid880 : node880.valid ![0,4,0,2,1,0,0,3] ![5,4,0,2,6,4,4,3]=true := by decide +kernel
def node881 : Tree := .branch 7 3 node879 node880
theorem valid881 : node881.valid ![0,4,0,2,1,0,0,0] ![5,4,0,2,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid879,valid880⟩
def node882 : Tree := .branch 4 1 node860 node881
theorem valid882 : node882.valid ![0,4,0,2,0,0,0,0] ![5,4,0,2,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid860,valid881⟩
def node883 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1467))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r1468))) (.bad r100)))
theorem valid883 : node883.valid ![0,5,0,2,0,0,0,0] ![0,5,0,2,0,4,3,3]=true := by decide +kernel
def node884 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1467))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r1671))) (.bad r1468))) (.bad r100)) (.bad r1670)))
theorem valid884 : node884.valid ![0,6,0,2,0,0,0,0] ![0,6,0,2,0,4,3,3]=true := by decide +kernel
def node885 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98)))) (.branch 1 9 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r2076))) (.branch 7 3 (.branch 6 1 .skip (.branch 7 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2473))) (.bad r2076))) (.bad r2293)))) (.bad r99))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r1467)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1888))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r1671))) (.bad r1468))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2475)) (.bad r101))) (.bad r1467))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 9 .skip (.bad r2294))) (.bad r2078))) (.branch 5 3 (.branch 7 1 .skip (.bad r1671)) (.bad r1888))) (.bad r1468)) (.bad r2077)))) (.bad r100)) (.bad r1670)))
theorem valid885 : node885.valid ![0,7,0,2,0,0,0,0] ![0,10,0,2,0,4,3,3]=true := by decide +kernel
def node886 : Tree := .branch 1 7 node884 node885
theorem valid886 : node886.valid ![0,6,0,2,0,0,0,0] ![0,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid884,valid885⟩
def node887 : Tree := .branch 1 6 node883 node886
theorem valid887 : node887.valid ![0,5,0,2,0,0,0,0] ![0,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid883,valid886⟩
def node888 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1467))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r1468))) (.bad r100)))
theorem valid888 : node888.valid ![1,5,0,2,0,0,0,0] ![1,5,0,2,0,4,3,3]=true := by decide +kernel
def node889 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1467))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r4019))) (.bad r1468))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r1467)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r4019))) (.bad r1468)))) (.bad r100)) (.bad r4018)))
theorem valid889 : node889.valid ![2,5,0,2,0,0,0,0] ![5,5,0,2,0,4,3,3]=true := by decide +kernel
def node890 : Tree := .branch 0 2 node888 node889
theorem valid890 : node890.valid ![1,5,0,2,0,0,0,0] ![5,5,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid888,valid889⟩
def node891 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r3065))) (.bad r1468)) (.bad r3064))) (.bad r100)) (.bad r1670)))
theorem valid891 : node891.valid ![1,6,0,2,0,0,0,0] ![1,6,0,2,0,4,3,3]=true := by decide +kernel
def node892 : Tree := (.branch 6 1 .skip (.branch 1 8 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 1 10 .skip (.branch 7 1 .skip (.bad r2473))) (.branch 7 1 (.branch 1 10 .skip (.bad r2474)) (.bad r99)))) (.bad r2076))))
theorem valid892 : node892.valid ![1,7,0,2,0,0,0,0] ![1,10,0,2,0,0,3,2]=true := by decide +kernel
def node893 : Tree := (.branch 6 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r1467)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 5 3 (.branch 7 1 .skip (.bad r1671)) (.bad r1888))) (.bad r1468)) (.bad r3064))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r1467)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1671))) (.branch 6 1 (.branch 7 1 .skip (.bad r2078)) (.bad r1888))) (.bad r1468)) (.bad r2077))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2077)) (.bad r1888)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1467)) (.bad r1671))) (.bad r2078))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r2078))) (.branch 7 1 (.branch 5 3 .skip (.bad r1888)) (.bad r2476))) (.bad r3484))) (.bad r3404))) (.bad r3307))) (.bad r1670))
theorem valid893 : node893.valid ![1,7,0,2,0,1,0,0] ![1,10,0,2,0,4,3,2]=true := by decide +kernel
def node894 : Tree := .branch 5 1 node892 node893
theorem valid894 : node894.valid ![1,7,0,2,0,0,0,0] ![1,10,0,2,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid892,valid893⟩
def node895 : Tree := (.bad r3190)
theorem valid895 : node895.valid ![1,7,0,2,0,0,0,3] ![1,10,0,2,0,4,3,3]=true := by decide +kernel
def node896 : Tree := .branch 7 3 node894 node895
theorem valid896 : node896.valid ![1,7,0,2,0,0,0,0] ![1,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid894,valid895⟩
def node897 : Tree := .branch 1 7 node891 node896
theorem valid897 : node897.valid ![1,6,0,2,0,0,0,0] ![1,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid891,valid896⟩
def node898 : Tree := (.branch 0 3 (.branch 7 1 .skip (.branch 6 3 (.branch 1 7 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98)))) (.branch 7 3 (.branch 6 1 .skip (.branch 6 2 (.branch 1 9 .skip (.branch 7 2 .skip (.bad r2076))) (.branch 7 2 (.branch 1 9 .skip (.bad r3403)) (.bad r98)))) (.bad r3190))) (.bad r99))) (.branch 1 9 (.branch 6 1 (.branch 7 3 .skip (.branch 1 7 .skip (.bad r3190))) (.branch 7 3 (.branch 0 4 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 8 .skip (.bad r2076)) (.bad r98))) (.bad r99))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 0 5 (.branch 6 2 .skip (.bad r98)) (.bad r7067))) (.bad r99))) .skip)) (.bad r67))) .skip))
theorem valid898 : node898.valid ![2,6,0,2,0,0,0,0] ![5,9,0,2,0,0,3,3]=true := by decide +kernel
def node899 : Tree := (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r1467)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r3065))) (.bad r1468)) (.bad r3064))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3404)) (.bad r101))) (.bad r1467))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 8 .skip (.bad r3307))) (.bad r3065))) (.branch 5 3 (.branch 7 1 .skip (.bad r1671)) (.bad r1888))) (.bad r1468)) (.bad r3064)))) (.branch 1 9 (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r101))) (.bad r1467))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 7 .skip (.bad r4932))) (.bad r3065))) (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 (.branch 5 4 .skip (.bad r104)) (.bad r1888)) (.bad r5993))) (.bad r1671))) (.bad r1468)) (.bad r3064))) .skip)) (.bad r100)) (.bad r1670))
theorem valid899 : node899.valid ![2,6,0,2,0,1,0,0] ![5,9,0,2,0,4,3,3]=true := by decide +kernel

end
end Profile61

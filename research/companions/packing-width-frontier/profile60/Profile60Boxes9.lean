import Profile60Boxes8
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
import Profile60Rows20
import Profile60Rows21
import Profile60Rows3
import Profile60Rows4
import Profile60Rows5
import Profile60Rows6
import Profile60Rows7
import Profile60Rows8
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node810 : Tree := .branch 4 4 node808 node809
theorem valid810 : node810.valid ![0,2,1,5,0,0,0] ![5,2,1,10,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid808,valid809⟩
def node811 : Tree := (.bad r473)
theorem valid811 : node811.valid ![0,2,1,5,0,3,0] ![5,2,1,10,4,3,2]=true := by decide +kernel
def node812 : Tree := .branch 5 3 node810 node811
theorem valid812 : node812.valid ![0,2,1,5,0,0,0] ![5,2,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid810,valid811⟩
def node813 : Tree := .branch 3 5 node799 node812
theorem valid813 : node813.valid ![0,2,1,4,0,0,0] ![5,2,1,10,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid799,valid812⟩
def node814 : Tree := (.bad r120)
theorem valid814 : node814.valid ![0,2,1,4,5,0,0] ![5,2,1,10,5,3,2]=true := by decide +kernel
def node815 : Tree := .branch 4 5 node813 node814
theorem valid815 : node815.valid ![0,2,1,4,0,0,0] ![5,2,1,10,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid813,valid814⟩
def node816 : Tree := (.bad r61)
theorem valid816 : node816.valid ![0,2,1,4,0,4,0] ![5,2,1,10,5,4,2]=true := by decide +kernel
def node817 : Tree := .branch 5 4 node815 node816
theorem valid817 : node817.valid ![0,2,1,4,0,0,0] ![5,2,1,10,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid815,valid816⟩
def node818 : Tree := (.bad r117)
theorem valid818 : node818.valid ![0,2,1,4,0,0,3] ![5,2,1,10,5,4,3]=true := by decide +kernel
def node819 : Tree := .branch 6 3 node817 node818
theorem valid819 : node819.valid ![0,2,1,4,0,0,0] ![5,2,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid817,valid818⟩
def node820 : Tree := .branch 3 4 node796 node819
theorem valid820 : node820.valid ![0,2,1,3,0,0,0] ![5,2,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid796,valid819⟩
def node821 : Tree := .branch 3 3 node791 node820
theorem valid821 : node821.valid ![0,2,1,2,0,0,0] ![5,2,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid791,valid820⟩
def node822 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r41))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r584))) (.bad r111))) (.bad r43)) (.bad r583))) (.bad r109)))
theorem valid822 : node822.valid ![0,3,1,2,0,0,0] ![0,3,1,2,5,4,3]=true := by decide +kernel
def node823 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r39))) (.bad r108))))
theorem valid823 : node823.valid ![1,3,1,2,0,0,0] ![5,3,1,2,0,4,3]=true := by decide +kernel
def node824 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r41))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r584))) (.bad r111))) (.bad r43)) (.bad r583))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r41))) (.bad r42)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r2158))) (.bad r111)) (.bad r2157))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r2158))) (.branch 6 1 (.branch 4 5 .skip (.bad r112)) (.bad r584))) (.bad r111)) (.bad r2157)))) (.bad r43)) (.bad r583)))) (.bad r109))
theorem valid824 : node824.valid ![1,3,1,2,1,0,0] ![5,3,1,2,5,4,3]=true := by decide +kernel
def node825 : Tree := .branch 4 1 node823 node824
theorem valid825 : node825.valid ![1,3,1,2,0,0,0] ![5,3,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid823,valid824⟩
def node826 : Tree := .branch 0 1 node822 node825
theorem valid826 : node826.valid ![0,3,1,2,0,0,0] ![5,3,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid822,valid825⟩
def node827 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r586))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r55)) (.bad r470))) (.bad r587))) (.bad r52)))
theorem valid827 : node827.valid ![0,3,1,3,0,0,0] ![0,3,1,3,4,3,3]=true := by decide +kernel
def node828 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r586))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r115))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r116))) (.bad r55)) (.bad r587))) (.bad r52))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r113)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r586))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r470)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r2160))) (.bad r587))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r470)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r2160))) (.bad r587)))) (.bad r52)) (.bad r2159))))
theorem valid828 : node828.valid ![1,3,1,3,0,0,0] ![5,3,1,3,4,3,3]=true := by decide +kernel
def node829 : Tree := .branch 0 1 node827 node828
theorem valid829 : node829.valid ![0,3,1,3,0,0,0] ![5,3,1,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid827,valid828⟩
def node830 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r472)) (.bad r590))) (.bad r64)) (.bad r471))) (.bad r118))) (.branch 5 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r123))) (.bad r592))) (.bad r122)) (.bad r591))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r366)))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r593))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 4 1 .skip (.bad r594))) (.branch 3 8 (.branch 4 1 .skip (.bad r368)) (.bad r478))) (.branch 4 1 (.branch 6 1 (.branch 3 9 .skip (.bad r131)) (.bad r126)) (.bad r477))) (.bad r367))) (.bad r476)) (.bad r475))) (.bad r365)) (.bad r473)))
theorem valid830 : node830.valid ![0,3,1,4,0,0,0] ![0,3,1,9,4,3,2]=true := by decide +kernel
def node831 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r64)) (.bad r119)) (.bad r472))) (.bad r471))) (.bad r118))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2161))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r471))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r472))) (.bad r118)) (.bad r2162))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r589))) (.bad r2161))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r471)) (.bad r590)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119)) (.bad r3095))) (.bad r472))) (.bad r118)) (.bad r2162)))))
theorem valid831 : node831.valid ![1,3,1,4,0,0,0] ![5,3,1,4,3,3,2]=true := by decide +kernel
def node832 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r592)) (.bad r1554))) (.bad r122)) (.bad r591))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r366))) (.bad r1556))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r478))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r1517))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r368)) (.bad r477)) (.bad r594))) (.bad r1516))) (.bad r476)) (.bad r475)) (.bad r1555)))
theorem valid832 : node832.valid ![1,3,1,5,0,0,0] ![1,3,1,9,3,2,2]=true := by decide +kernel
def node833 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r73))) (.branch 4 2 (.branch 6 1 .skip (.bad r474)) (.bad r1554))) (.bad r122)) (.bad r591))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3097))) (.bad r592))) (.branch 4 2 (.branch 6 1 .skip (.bad r474)) (.bad r1554))) (.bad r122)) (.bad r591))))
theorem valid833 : node833.valid ![2,3,1,5,0,0,0] ![5,3,1,5,3,2,2]=true := by decide +kernel
def node834 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r366))) (.bad r1556))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r478))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r1517))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r368)) (.bad r477)) (.bad r594))) (.bad r1516))) (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1516)) (.bad r594)))) (.branch 4 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r478)) (.bad r3100))) (.bad r1556))) (.branch 6 1 (.branch 3 8 (.branch 4 1 .skip (.branch 0 4 (.branch 3 7 (.branch 4 2 .skip (.bad r366)) (.bad r477)) (.bad r3098))) (.bad r1517)) (.bad r593))) (.bad r2633))) (.bad r476)) (.bad r475)) (.bad r1555))
theorem valid834 : node834.valid ![2,3,1,6,0,0,0] ![5,3,1,9,3,2,2]=true := by decide +kernel
def node835 : Tree := .branch 3 6 node833 node834
theorem valid835 : node835.valid ![2,3,1,5,0,0,0] ![5,3,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid833,valid834⟩
def node836 : Tree := .branch 0 2 node832 node835
theorem valid836 : node836.valid ![1,3,1,5,0,0,0] ![5,3,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid832,valid835⟩
def node837 : Tree := (.bad r473)
theorem valid837 : node837.valid ![1,3,1,5,0,3,0] ![5,3,1,9,3,3,2]=true := by decide +kernel
def node838 : Tree := .branch 5 3 node836 node837
theorem valid838 : node838.valid ![1,3,1,5,0,0,0] ![5,3,1,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid836,valid837⟩
def node839 : Tree := .branch 3 5 node831 node838
theorem valid839 : node839.valid ![1,3,1,4,0,0,0] ![5,3,1,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid831,valid838⟩
def node840 : Tree := (.bad r1553)
theorem valid840 : node840.valid ![1,3,1,4,4,0,0] ![5,3,1,9,4,3,2]=true := by decide +kernel
def node841 : Tree := .branch 4 4 node839 node840
theorem valid841 : node841.valid ![1,3,1,4,0,0,0] ![5,3,1,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid839,valid840⟩
def node842 : Tree := .branch 0 1 node830 node841
theorem valid842 : node842.valid ![0,3,1,4,0,0,0] ![5,3,1,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid830,valid841⟩
def node843 : Tree := (.bad r117)
theorem valid843 : node843.valid ![0,3,1,4,0,0,3] ![5,3,1,9,4,3,3]=true := by decide +kernel
def node844 : Tree := .branch 6 3 node842 node843
theorem valid844 : node844.valid ![0,3,1,4,0,0,0] ![5,3,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid842,valid843⟩
def node845 : Tree := .branch 3 4 node829 node844
theorem valid845 : node845.valid ![0,3,1,3,0,0,0] ![5,3,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid829,valid844⟩
def node846 : Tree := (.bad r588)
theorem valid846 : node846.valid ![0,3,1,3,5,0,0] ![5,3,1,9,5,3,3]=true := by decide +kernel
def node847 : Tree := .branch 4 5 node845 node846
theorem valid847 : node847.valid ![0,3,1,3,0,0,0] ![5,3,1,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid845,valid846⟩
def node848 : Tree := (.bad r585)
theorem valid848 : node848.valid ![0,3,1,3,0,4,0] ![5,3,1,9,5,4,3]=true := by decide +kernel
def node849 : Tree := .branch 5 4 node847 node848
theorem valid849 : node849.valid ![0,3,1,3,0,0,0] ![5,3,1,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid847,valid848⟩
def node850 : Tree := .branch 3 3 node826 node849
theorem valid850 : node850.valid ![0,3,1,2,0,0,0] ![5,3,1,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid826,valid849⟩
def node851 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r706))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r709))) (.bad r111)) (.bad r708))) (.bad r583))) (.bad r109)) (.bad r707)))
theorem valid851 : node851.valid ![0,4,1,2,0,0,0] ![0,4,1,2,5,4,3]=true := by decide +kernel
def node852 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 2 (.branch 5 4 .skip (.bad r39)) (.bad r2227))) (.bad r706))) (.bad r108))))
theorem valid852 : node852.valid ![1,4,1,2,0,0,0] ![5,4,1,2,0,4,3]=true := by decide +kernel
def node853 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r709)) (.bad r1600))) (.bad r111)) (.bad r708))) (.bad r583))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r42)) (.bad r2228)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.branch 4 4 (.branch 6 1 .skip (.bad r584)) (.bad r1600))) (.bad r111)) (.bad r708))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r3210))) (.bad r709))) (.branch 4 4 (.branch 6 1 .skip (.bad r584)) (.bad r1600))) (.bad r111)) (.bad r708)))) (.bad r583)))) (.bad r109)) (.bad r707))
theorem valid853 : node853.valid ![1,4,1,2,1,0,0] ![5,4,1,2,5,4,3]=true := by decide +kernel
def node854 : Tree := .branch 4 1 node852 node853
theorem valid854 : node854.valid ![1,4,1,2,0,0,0] ![5,4,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid852,valid853⟩
def node855 : Tree := .branch 0 1 node851 node854
theorem valid855 : node855.valid ![0,4,1,2,0,0,0] ![5,4,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid851,valid854⟩
def node856 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r706))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r111)) (.bad r584)) (.bad r709))) (.bad r708))) (.bad r583))) (.bad r109)) (.bad r707)))
theorem valid856 : node856.valid ![0,5,1,2,0,0,0] ![0,5,1,2,4,4,3]=true := by decide +kernel
def node857 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r706))) (.bad r825)))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r937))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r584))) (.branch 5 1 (.branch 6 1 .skip (.bad r709)) (.bad r916))) (.bad r111)) (.bad r708)))) (.bad r936)) (.bad r109)) (.bad r707)))
theorem valid857 : node857.valid ![0,6,1,2,0,0,0] ![0,6,1,2,4,4,3]=true := by decide +kernel
def node858 : Tree := (.branch 6 3 (.branch 5 4 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r706)) (.bad r825)))) (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r706)) (.bad r825)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r1399))) (.bad r1296))) (.bad r1295))))) (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r826)) (.bad r1038)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r708)) (.bad r916)))) (.branch 5 1 (.branch 4 4 .skip (.bad r709)) (.bad r937))) (.bad r1039))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1297))) (.branch 6 2 (.branch 1 10 .skip (.bad r1400)) (.bad r826))) (.bad r1038))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 1 9 .skip (.bad r1298))) (.bad r1164))) (.branch 4 3 (.branch 6 1 .skip (.bad r937)) (.bad r1165))) (.bad r1039)) (.bad r1163)))) (.bad r936))) (.bad r1037)) (.bad r1057))
theorem valid858 : node858.valid ![0,7,1,2,0,0,0] ![0,10,1,2,4,4,3]=true := by decide +kernel
def node859 : Tree := .branch 1 7 node857 node858
theorem valid859 : node859.valid ![0,6,1,2,0,0,0] ![0,10,1,2,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid857,valid858⟩
def node860 : Tree := .branch 1 6 node856 node859
theorem valid860 : node860.valid ![0,5,1,2,0,0,0] ![0,10,1,2,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid856,valid859⟩
def node861 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r706))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1654))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r708))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r584))) (.bad r709))) (.bad r583)) (.bad r1655))) (.bad r707)))
theorem valid861 : node861.valid ![1,5,1,2,0,0,0] ![1,5,1,2,4,3,3]=true := by decide +kernel
def node862 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r706))) (.bad r825)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1654))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r708)) (.bad r1600)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r584))) (.bad r709))) (.bad r583)) (.bad r1655))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3333))) (.bad r1654))) (.bad r826))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r708)) (.bad r1600)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r584)) (.bad r3334))) (.bad r709))) (.bad r583)) (.bad r1655)))) (.bad r707)))
theorem valid862 : node862.valid ![2,5,1,2,0,0,0] ![5,5,1,2,4,3,3]=true := by decide +kernel
def node863 : Tree := .branch 0 2 node861 node862
theorem valid863 : node863.valid ![1,5,1,2,0,0,0] ![5,5,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid861,valid862⟩
def node864 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r706))) (.bad r825)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r826))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r708)) (.bad r916)))) (.branch 5 1 (.branch 4 4 .skip (.bad r709)) (.bad r937))) (.bad r1655))) (.bad r707)) (.bad r936)))
theorem valid864 : node864.valid ![1,6,1,2,0,0,0] ![1,6,1,2,4,3,3]=true := by decide +kernel
def node865 : Tree := (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r706)) (.bad r825)))) (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1296))) (.branch 1 9 (.branch 6 1 .skip (.bad r825)) (.bad r1936)))) (.bad r1882))))
theorem valid865 : node865.valid ![1,7,1,2,0,0,0] ![1,10,1,2,0,3,2]=true := by decide +kernel
def node866 : Tree := (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r826)) (.bad r1038)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r709))) (.branch 6 1 (.branch 4 4 .skip (.bad r916)) (.bad r937))) (.bad r1039)) (.bad r1809))) (.branch 4 4 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r826)) (.bad r1038)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r937))) (.branch 5 1 (.branch 6 1 .skip (.bad r1164)) (.bad r1165))) (.bad r1039)) (.bad r1163))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1163)) (.bad r1165)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1164)) (.bad r1937))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1402))) (.branch 4 2 (.branch 6 1 .skip (.bad r1400)) (.bad r1980))) (.bad r1401))) (.bad r1297))) (.bad r1883))) (.bad r936))
theorem valid866 : node866.valid ![1,7,1,2,1,0,0] ![1,10,1,2,4,3,2]=true := by decide +kernel
def node867 : Tree := .branch 4 1 node865 node866
theorem valid867 : node867.valid ![1,7,1,2,0,0,0] ![1,10,1,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid865,valid866⟩
def node868 : Tree := (.bad r1057)
theorem valid868 : node868.valid ![1,7,1,2,0,0,3] ![1,10,1,2,4,3,3]=true := by decide +kernel
def node869 : Tree := .branch 6 3 node867 node868
theorem valid869 : node869.valid ![1,7,1,2,0,0,0] ![1,10,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid867,valid868⟩
def node870 : Tree := .branch 1 7 node864 node869
theorem valid870 : node870.valid ![1,6,1,2,0,0,0] ![1,10,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid864,valid869⟩
def node871 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r706))) (.bad r825)))) (.branch 6 3 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r706)) (.bad r825)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r1936))) (.bad r2412))) (.bad r1882)))) (.bad r1057))) (.branch 1 9 (.branch 5 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1057)) (.bad r3456))) (.branch 6 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1882))) (.branch 6 2 (.branch 1 8 .skip (.bad r2412)) (.bad r706))) (.bad r825))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r825)) (.bad r4052))) (.bad r3457))) .skip)) (.bad r108))) .skip))
theorem valid871 : node871.valid ![2,6,1,2,0,0,0] ![5,9,1,2,0,3,3]=true := by decide +kernel
def node872 : Tree := (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r826)) (.bad r1654)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r708)) (.bad r916)))) (.branch 5 1 (.branch 4 4 .skip (.bad r709)) (.bad r937))) (.bad r1655))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1297))) (.branch 6 2 (.branch 1 9 .skip (.bad r1937)) (.bad r826))) (.bad r1038))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 1 8 .skip (.bad r1883))) (.bad r1810))) (.branch 4 3 (.branch 6 1 .skip (.bad r937)) (.bad r2366))) (.bad r1039)) (.bad r1809))))
theorem valid872 : node872.valid ![2,6,1,2,1,0,0] ![2,9,1,2,4,2,2]=true := by decide +kernel
def node873 : Tree := (.branch 1 9 (.branch 4 2 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 8 .skip (.bad r2413)) (.bad r826))) (.bad r1654))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 5 (.branch 5 1 .skip (.bad r826)) (.bad r4053))) (.bad r1654))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 1 7 .skip (.bad r2817))) (.branch 4 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2755))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r916)) (.bad r2366)) (.bad r3458))) (.bad r937))) (.bad r1655)) (.bad r2754))) .skip)
theorem valid873 : node873.valid ![3,6,1,2,1,0,0] ![5,9,1,2,4,2,2]=true := by decide +kernel
def node874 : Tree := .branch 0 3 node872 node873
theorem valid874 : node874.valid ![2,6,1,2,1,0,0] ![5,9,1,2,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid872,valid873⟩
def node875 : Tree := (.bad r707)
theorem valid875 : node875.valid ![2,6,1,2,1,0,3] ![5,9,1,2,4,2,3]=true := by decide +kernel
def node876 : Tree := .branch 6 3 node874 node875
theorem valid876 : node876.valid ![2,6,1,2,1,0,0] ![5,9,1,2,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid874,valid875⟩
def node877 : Tree := (.bad r936)
theorem valid877 : node877.valid ![2,6,1,2,1,3,0] ![5,9,1,2,4,3,3]=true := by decide +kernel
def node878 : Tree := .branch 5 3 node876 node877
theorem valid878 : node878.valid ![2,6,1,2,1,0,0] ![5,9,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid876,valid877⟩
def node879 : Tree := .branch 4 1 node871 node878
theorem valid879 : node879.valid ![2,6,1,2,0,0,0] ![5,9,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid871,valid878⟩
def node880 : Tree := .skip
theorem valid880 : node880.valid ![2,10,1,2,0,0,0] ![5,10,1,2,4,3,3]=true := by decide +kernel
def node881 : Tree := .branch 1 10 node879 node880
theorem valid881 : node881.valid ![2,6,1,2,0,0,0] ![5,10,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid879,valid880⟩
def node882 : Tree := .branch 0 2 node870 node881
theorem valid882 : node882.valid ![1,6,1,2,0,0,0] ![5,10,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid870,valid881⟩
def node883 : Tree := .branch 1 6 node863 node882
theorem valid883 : node883.valid ![1,5,1,2,0,0,0] ![5,10,1,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid863,valid882⟩
def node884 : Tree := (.bad r1653)
theorem valid884 : node884.valid ![1,5,1,2,0,4,0] ![5,10,1,2,4,4,3]=true := by decide +kernel
def node885 : Tree := .branch 5 4 node883 node884
theorem valid885 : node885.valid ![1,5,1,2,0,0,0] ![5,10,1,2,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid883,valid884⟩
def node886 : Tree := .branch 0 1 node860 node885
theorem valid886 : node886.valid ![0,5,1,2,0,0,0] ![5,10,1,2,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid860,valid885⟩
def node887 : Tree := (.bad r827)
theorem valid887 : node887.valid ![0,5,1,2,5,0,0] ![5,10,1,2,5,4,3]=true := by decide +kernel
def node888 : Tree := .branch 4 5 node886 node887
theorem valid888 : node888.valid ![0,5,1,2,0,0,0] ![5,10,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid886,valid887⟩
def node889 : Tree := .branch 1 5 node855 node888
theorem valid889 : node889.valid ![0,4,1,2,0,0,0] ![5,10,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid855,valid888⟩
def node890 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r586))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r470)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r711))) (.bad r587))) (.bad r52)) (.bad r710)))
theorem valid890 : node890.valid ![0,4,1,3,0,0,0] ![0,4,1,3,4,3,3]=true := by decide +kernel
def node891 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r113)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r470))) (.bad r1602))) (.bad r587)) (.bad r1601))) (.bad r52)) (.bad r710))) (.branch 6 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r470))) (.bad r1602))) (.bad r587)) (.bad r1601))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1602))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r470)) (.bad r3212))) (.bad r711))) (.bad r587)) (.bad r1601)))) (.bad r710))) (.bad r2229)))
theorem valid891 : node891.valid ![1,4,1,3,0,0,0] ![5,4,1,3,4,3,3]=true := by decide +kernel
def node892 : Tree := .branch 0 1 node890 node891
theorem valid892 : node892.valid ![0,4,1,3,0,0,0] ![5,4,1,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid890,valid891⟩
def node893 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r712))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r472))) (.branch 4 3 (.branch 6 1 .skip (.bad r119)) (.bad r590))) (.bad r471))) (.bad r118)) (.bad r713))) (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r122)) (.bad r474)) (.bad r592))) (.bad r591))) (.branch 6 2 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r715))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r593))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 8 .skip (.bad r696))) (.branch 3 8 (.branch 5 1 .skip (.bad r477)) (.bad r594))) (.bad r367)) (.bad r695)) (.bad r716))) (.bad r475))) (.bad r714)) (.bad r365)) (.bad r473)))
theorem valid893 : node893.valid ![0,4,1,4,0,0,0] ![0,4,1,9,4,3,2]=true := by decide +kernel
def node894 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r712))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r471)) (.bad r590)))) (.branch 5 1 (.branch 4 3 .skip (.bad r472)) (.bad r1604))) (.bad r713))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r589))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r471)) (.bad r590)))) (.branch 5 1 (.branch 4 3 .skip (.bad r472)) (.bad r1604))) (.bad r713))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r471)) (.bad r3214))) (.bad r590))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r472)) (.bad r3215))) (.bad r1604))) (.bad r713)))))
theorem valid894 : node894.valid ![1,4,1,4,0,0,0] ![5,4,1,4,3,2,2]=true := by decide +kernel
def node895 : Tree := (.branch 3 6 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r591))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r474))) (.bad r592))) (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r125))) (.branch 4 1 (.branch 6 1 .skip (.bad r593)) (.bad r715))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 8 .skip (.bad r696))) (.branch 3 8 (.branch 5 1 .skip (.bad r477)) (.bad r594))) (.bad r695)) (.bad r716))) (.bad r1555)))
theorem valid895 : node895.valid ![1,4,1,5,0,0,0] ![1,4,1,9,2,2,1]=true := by decide +kernel
def node896 : Tree := (.branch 3 9 (.branch 0 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r591)) (.bad r1554)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r474))) (.bad r592))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r695)) (.bad r594)))) (.branch 3 7 (.branch 4 1 .skip (.bad r1556)) (.bad r716))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r696)) (.bad r593)) (.bad r715))) (.bad r1555))) (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r591)) (.bad r1554)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r474)) (.bad r3217))) (.bad r592))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r593)) (.bad r2674))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r594)) (.bad r3220))) (.bad r1556)) (.bad r715))) (.bad r1555)) (.bad r2673)))) (.bad r2230))
theorem valid896 : node896.valid ![2,4,1,5,0,0,0] ![5,4,1,9,2,2,1]=true := by decide +kernel
def node897 : Tree := .branch 0 2 node895 node896
theorem valid897 : node897.valid ![1,4,1,5,0,0,0] ![5,4,1,9,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid895,valid896⟩
def node898 : Tree := (.bad r714)
theorem valid898 : node898.valid ![1,4,1,5,3,0,0] ![5,4,1,9,3,2,1]=true := by decide +kernel
def node899 : Tree := .branch 4 3 node897 node898
theorem valid899 : node899.valid ![1,4,1,5,0,0,0] ![5,4,1,9,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid897,valid898⟩

end
end Profile60

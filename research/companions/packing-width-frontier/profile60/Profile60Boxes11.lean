import Profile60Boxes10
import Profile60Boxes6
import Profile60Boxes7
import Profile60Boxes8
import Profile60Rows0
import Profile60Rows1
import Profile60Rows13
import Profile60Rows16
import Profile60Rows2
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node990 : Tree := (.bad r38)
theorem valid990 : node990.valid ![0,2,1,2,0,0,4] ![5,10,1,10,6,5,4]=true := by decide +kernel
def node991 : Tree := .branch 6 4 node989 node990
theorem valid991 : node991.valid ![0,2,1,2,0,0,0] ![5,10,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid989,valid990⟩
def node992 : Tree := .branch 3 2 node786 node991
theorem valid992 : node992.valid ![0,2,1,1,0,0,0] ![5,10,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid786,valid991⟩
def node993 : Tree := .branch 1 2 node713 node992
theorem valid993 : node993.valid ![0,1,1,1,0,0,0] ![5,10,1,10,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid713,valid992⟩
def node994 : Tree := (.bad r107)
theorem valid994 : node994.valid ![0,1,1,1,7,0,0] ![5,10,1,10,7,5,4]=true := by decide +kernel
def node995 : Tree := .branch 4 7 node993 node994
theorem valid995 : node995.valid ![0,1,1,1,0,0,0] ![5,10,1,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid993,valid994⟩
def node996 : Tree := .branch 3 1 node664 node995
theorem valid996 : node996.valid ![0,1,1,0,0,0,0] ![5,10,1,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid664,valid995⟩
def node997 : Tree := .branch 1 1 node563 node996
theorem valid997 : node997.valid ![0,0,1,0,0,0,0] ![5,10,1,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid563,valid996⟩
def node998 : Tree := (.branch 6 2 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r95))) (.bad r133)))
theorem valid998 : node998.valid ![0,0,2,0,0,0,0] ![5,0,2,0,0,5,4]=true := by decide +kernel
def node999 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7)))) (.branch 5 4 (.branch 0 1 (.branch 4 3 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r10))) (.branch 6 3 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.branch 4 5 (.branch 5 3 .skip (.bad r18)) (.bad r100))) (.bad r138))) (.bad r137))) (.bad r13))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 .skip (.bad r101))) (.bad r100))) (.bad r18)) (.bad r137))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r138))) (.bad r100))) (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 5 1 (.branch 4 7 .skip (.branch 6 1 .skip (.bad r22))) (.branch 4 6 (.branch 6 1 .skip (.bad r20)) (.bad r138))) (.bad r100)))) (.bad r18)) (.bad r137)))) (.bad r13)))) (.bad r135)))
theorem valid999 : node999.valid ![0,0,2,0,1,0,0] ![5,0,2,0,7,4,3]=true := by decide +kernel
def node1000 : Tree := (.bad r97)
theorem valid1000 : node1000.valid ![0,0,2,0,1,5,0] ![5,0,2,0,7,5,3]=true := by decide +kernel
def node1001 : Tree := .branch 5 5 node999 node1000
theorem valid1001 : node1001.valid ![0,0,2,0,1,0,0] ![5,0,2,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid999,valid1000⟩
def node1002 : Tree := (.bad r96)
theorem valid1002 : node1002.valid ![0,0,2,0,1,0,4] ![5,0,2,0,7,5,4]=true := by decide +kernel
def node1003 : Tree := .branch 6 4 node1001 node1002
theorem valid1003 : node1003.valid ![0,0,2,0,1,0,0] ![5,0,2,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1001,valid1002⟩
def node1004 : Tree := .branch 4 1 node998 node1003
theorem valid1004 : node1004.valid ![0,0,2,0,0,0,0] ![5,0,2,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid998,valid1003⟩
def node1005 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r26))))
theorem valid1005 : node1005.valid ![0,0,2,1,0,0,0] ![5,0,2,1,0,4,3]=true := by decide +kernel
def node1006 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r106)) (.bad r144))) (.bad r143))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid1006 : node1006.valid ![0,0,2,1,1,0,0] ![0,0,2,1,6,4,3]=true := by decide +kernel
def node1007 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r106)) (.bad r144))) (.bad r143))) (.bad r105))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r106)) (.bad r144))) (.bad r143))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r144))) (.bad r34)) (.bad r143)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid1007 : node1007.valid ![1,0,2,1,1,0,0] ![5,0,2,1,6,4,3]=true := by decide +kernel
def node1008 : Tree := .branch 0 1 node1006 node1007
theorem valid1008 : node1008.valid ![0,0,2,1,1,0,0] ![5,0,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1006,valid1007⟩
def node1009 : Tree := .branch 4 1 node1005 node1008
theorem valid1009 : node1009.valid ![0,0,2,1,0,0,0] ![5,0,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1005,valid1008⟩
def node1010 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.bad r111))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1010 : node1010.valid ![0,0,2,2,0,0,0] ![0,0,2,2,5,4,3]=true := by decide +kernel
def node1011 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r112)) (.bad r148))) (.bad r111))) (.bad r147))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r112)) (.bad r148))) (.bad r111))) (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r148))) (.bad r111)))) (.bad r147)))) (.bad r109)) (.bad r146)))
theorem valid1011 : node1011.valid ![1,0,2,2,0,0,0] ![5,0,2,2,5,4,3]=true := by decide +kernel
def node1012 : Tree := .branch 0 1 node1010 node1011
theorem valid1012 : node1012.valid ![0,0,2,2,0,0,0] ![5,0,2,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1010,valid1011⟩
def node1013 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 6 2 (.branch 5 3 (.branch 4 3 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r116)) (.bad r153))) (.bad r115))) (.bad r55)) (.bad r152))) (.bad r52)))
theorem valid1013 : node1013.valid ![0,0,2,3,0,0,0] ![0,0,2,3,5,3,3]=true := by decide +kernel
def node1014 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 6 3 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 3 (.branch 4 3 .skip (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r116)) (.bad r153))) (.bad r115))) (.bad r55)) (.bad r152))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r116)) (.bad r153))) (.bad r115))) (.branch 4 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r153)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r116))) (.bad r2493))) (.bad r55)) (.bad r152)))) (.bad r52)))
theorem valid1014 : node1014.valid ![1,0,2,3,0,0,0] ![5,0,2,3,5,3,3]=true := by decide +kernel
def node1015 : Tree := .branch 0 1 node1013 node1014
theorem valid1015 : node1015.valid ![0,0,2,3,0,0,0] ![5,0,2,3,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1013,valid1014⟩
def node1016 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 .skip (.bad r119)) (.bad r156))) (.bad r155))) (.bad r118))) (.branch 5 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 3 .skip (.bad r123)) (.bad r158))) (.bad r122))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.bad r161))) (.branch 5 2 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 3 9 .skip (.bad r167)) (.bad r164))) (.branch 4 1 (.branch 6 1 .skip (.bad r126)) (.bad r165))) (.bad r163))) (.bad r162)) (.bad r160))) (.bad r159)) (.bad r157)))
theorem valid1016 : node1016.valid ![0,0,2,4,0,0,0] ![0,0,2,9,4,3,2]=true := by decide +kernel
def node1017 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r154))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r156))) (.bad r64)) (.bad r155))) (.bad r118))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r156))) (.bad r64)) (.bad r155))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r156))) (.branch 4 3 (.branch 6 1 .skip (.bad r119)) (.bad r2494))) (.bad r64)) (.bad r155)))) (.bad r118))))
theorem valid1017 : node1017.valid ![1,0,2,4,0,0,0] ![5,0,2,4,4,3,2]=true := by decide +kernel
def node1018 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r72))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r158))) (.bad r122))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 .skip (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r161))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 8 .skip (.bad r129))) (.branch 3 8 (.branch 4 1 .skip (.bad r164)) (.bad r166))) (.branch 4 1 (.branch 6 1 .skip (.bad r126)) (.bad r165))) (.bad r163))) (.bad r162)) (.bad r160)))
theorem valid1018 : node1018.valid ![1,0,2,5,0,0,0] ![1,0,2,9,3,2,2]=true := by decide +kernel
def node1019 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r123)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r158))) (.bad r122))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r73))) (.branch 6 1 (.branch 4 3 .skip (.bad r123)) (.bad r158))) (.bad r122)) (.bad r2495))))
theorem valid1019 : node1019.valid ![2,0,2,5,0,0,0] ![5,0,2,5,3,2,2]=true := by decide +kernel
def node1020 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r124))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r125))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r2006))) (.branch 5 1 (.branch 6 1 .skip (.bad r164)) (.bad r165))) (.bad r163)) (.bad r2005))) (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r161)))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r2497))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r166))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r2006))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r167)) (.bad r164)) (.bad r165))) (.bad r163)) (.bad r2005)))) (.bad r162)) (.bad r160))
theorem valid1020 : node1020.valid ![2,0,2,6,0,0,0] ![5,0,2,9,3,2,2]=true := by decide +kernel
def node1021 : Tree := .branch 3 6 node1019 node1020
theorem valid1021 : node1021.valid ![2,0,2,5,0,0,0] ![5,0,2,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1019,valid1020⟩
def node1022 : Tree := .branch 0 2 node1018 node1021
theorem valid1022 : node1022.valid ![1,0,2,5,0,0,0] ![5,0,2,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1018,valid1021⟩
def node1023 : Tree := (.bad r159)
theorem valid1023 : node1023.valid ![1,0,2,5,4,0,0] ![5,0,2,9,4,2,2]=true := by decide +kernel
def node1024 : Tree := .branch 4 4 node1022 node1023
theorem valid1024 : node1024.valid ![1,0,2,5,0,0,0] ![5,0,2,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1022,valid1023⟩
def node1025 : Tree := (.bad r157)
theorem valid1025 : node1025.valid ![1,0,2,5,0,3,0] ![5,0,2,9,4,3,2]=true := by decide +kernel
def node1026 : Tree := .branch 5 3 node1024 node1025
theorem valid1026 : node1026.valid ![1,0,2,5,0,0,0] ![5,0,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1024,valid1025⟩
def node1027 : Tree := .branch 3 5 node1017 node1026
theorem valid1027 : node1027.valid ![1,0,2,4,0,0,0] ![5,0,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1017,valid1026⟩
def node1028 : Tree := .branch 0 1 node1016 node1027
theorem valid1028 : node1028.valid ![0,0,2,4,0,0,0] ![5,0,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1016,valid1027⟩
def node1029 : Tree := (.bad r120)
theorem valid1029 : node1029.valid ![0,0,2,4,5,0,0] ![5,0,2,9,5,3,2]=true := by decide +kernel
def node1030 : Tree := .branch 4 5 node1028 node1029
theorem valid1030 : node1030.valid ![0,0,2,4,0,0,0] ![5,0,2,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1028,valid1029⟩
def node1031 : Tree := (.bad r117)
theorem valid1031 : node1031.valid ![0,0,2,4,0,0,3] ![5,0,2,9,5,3,3]=true := by decide +kernel
def node1032 : Tree := .branch 6 3 node1030 node1031
theorem valid1032 : node1032.valid ![0,0,2,4,0,0,0] ![5,0,2,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1030,valid1031⟩
def node1033 : Tree := .branch 3 4 node1015 node1032
theorem valid1033 : node1033.valid ![0,0,2,3,0,0,0] ![5,0,2,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1015,valid1032⟩
def node1034 : Tree := (.bad r150)
theorem valid1034 : node1034.valid ![0,0,2,3,0,4,0] ![5,0,2,9,5,4,3]=true := by decide +kernel
def node1035 : Tree := .branch 5 4 node1033 node1034
theorem valid1035 : node1035.valid ![0,0,2,3,0,0,0] ![5,0,2,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1033,valid1034⟩
def node1036 : Tree := .branch 3 3 node1012 node1035
theorem valid1036 : node1036.valid ![0,0,2,2,0,0,0] ![5,0,2,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1012,valid1035⟩
def node1037 : Tree := (.bad r149)
theorem valid1037 : node1037.valid ![0,0,2,2,6,0,0] ![5,0,2,9,6,4,3]=true := by decide +kernel
def node1038 : Tree := .branch 4 6 node1036 node1037
theorem valid1038 : node1038.valid ![0,0,2,2,0,0,0] ![5,0,2,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1036,valid1037⟩
def node1039 : Tree := .branch 3 2 node1009 node1038
theorem valid1039 : node1039.valid ![0,0,2,1,0,0,0] ![5,0,2,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1009,valid1038⟩
def node1040 : Tree := (.bad r107)
theorem valid1040 : node1040.valid ![0,0,2,1,7,0,0] ![5,0,2,9,7,4,3]=true := by decide +kernel
def node1041 : Tree := .branch 4 7 node1039 node1040
theorem valid1041 : node1041.valid ![0,0,2,1,0,0,0] ![5,0,2,9,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1039,valid1040⟩
def node1042 : Tree := (.bad r140)
theorem valid1042 : node1042.valid ![0,0,2,1,0,5,0] ![5,0,2,9,7,5,3]=true := by decide +kernel
def node1043 : Tree := .branch 5 5 node1041 node1042
theorem valid1043 : node1043.valid ![0,0,2,1,0,0,0] ![5,0,2,9,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1041,valid1042⟩
def node1044 : Tree := (.bad r139)
theorem valid1044 : node1044.valid ![0,0,2,1,0,0,4] ![5,0,2,9,7,5,4]=true := by decide +kernel
def node1045 : Tree := .branch 6 4 node1043 node1044
theorem valid1045 : node1045.valid ![0,0,2,1,0,0,0] ![5,0,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1043,valid1044⟩
def node1046 : Tree := .branch 3 1 node1004 node1045
theorem valid1046 : node1046.valid ![0,0,2,0,0,0,0] ![5,0,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1004,valid1045⟩
def node1047 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r133))) (.bad r1))))
theorem valid1047 : node1047.valid ![0,1,2,0,0,0,0] ![5,1,2,0,0,5,4]=true := by decide +kernel
def node1048 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid1048 : node1048.valid ![0,1,2,0,1,0,0] ![5,1,2,0,1,4,3]=true := by decide +kernel
def node1049 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r138))) (.bad r100))) (.bad r18)) (.bad r137))) (.bad r13)))
theorem valid1049 : node1049.valid ![0,1,2,0,2,0,0] ![0,1,2,0,7,3,3]=true := by decide +kernel
def node1050 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 6 3 (.branch 0 2 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 3 (.branch 4 5 .skip (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r138))) (.bad r100))) (.bad r18)) (.bad r137))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 4 6 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r101)) (.bad r138))) (.bad r100))) (.branch 4 7 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r101))) (.bad r2539))) (.bad r18)) (.bad r137)))) (.bad r13)))
theorem valid1050 : node1050.valid ![1,1,2,0,2,0,0] ![5,1,2,0,7,3,3]=true := by decide +kernel
def node1051 : Tree := .branch 0 1 node1049 node1050
theorem valid1051 : node1051.valid ![0,1,2,0,2,0,0] ![5,1,2,0,7,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1049,valid1050⟩
def node1052 : Tree := (.bad r135)
theorem valid1052 : node1052.valid ![0,1,2,0,2,4,0] ![5,1,2,0,7,4,3]=true := by decide +kernel
def node1053 : Tree := .branch 5 4 node1051 node1052
theorem valid1053 : node1053.valid ![0,1,2,0,2,0,0] ![5,1,2,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1051,valid1052⟩
def node1054 : Tree := .branch 4 2 node1048 node1053
theorem valid1054 : node1054.valid ![0,1,2,0,1,0,0] ![5,1,2,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1048,valid1053⟩
def node1055 : Tree := (.bad r97)
theorem valid1055 : node1055.valid ![0,1,2,0,1,5,0] ![5,1,2,0,7,5,3]=true := by decide +kernel
def node1056 : Tree := .branch 5 5 node1054 node1055
theorem valid1056 : node1056.valid ![0,1,2,0,1,0,0] ![5,1,2,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1054,valid1055⟩
def node1057 : Tree := (.bad r96)
theorem valid1057 : node1057.valid ![0,1,2,0,1,0,4] ![5,1,2,0,7,5,4]=true := by decide +kernel
def node1058 : Tree := .branch 6 4 node1056 node1057
theorem valid1058 : node1058.valid ![0,1,2,0,1,0,0] ![5,1,2,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1056,valid1057⟩
def node1059 : Tree := .branch 4 1 node1047 node1058
theorem valid1059 : node1059.valid ![0,1,2,0,0,0,0] ![5,1,2,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1047,valid1058⟩
def node1060 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))))
theorem valid1060 : node1060.valid ![0,1,2,1,0,0,0] ![5,1,2,1,0,4,3]=true := by decide +kernel
def node1061 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 .skip (.bad r106)) (.bad r144))) (.bad r143))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid1061 : node1061.valid ![0,1,2,1,1,0,0] ![0,1,2,1,6,4,3]=true := by decide +kernel
def node1062 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r28)) (.bad r141)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r144))) (.bad r34)) (.bad r143))) (.bad r105))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r144))) (.bad r34)) (.bad r143))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r144))) (.branch 4 5 (.branch 6 1 .skip (.bad r106)) (.bad r2540))) (.bad r34)) (.bad r143)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid1062 : node1062.valid ![1,1,2,1,1,0,0] ![5,1,2,1,6,4,3]=true := by decide +kernel
def node1063 : Tree := .branch 0 1 node1061 node1062
theorem valid1063 : node1063.valid ![0,1,2,1,1,0,0] ![5,1,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1061,valid1062⟩
def node1064 : Tree := .branch 4 1 node1060 node1063
theorem valid1064 : node1064.valid ![0,1,2,1,0,0,0] ![5,1,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1060,valid1063⟩
def node1065 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 5 .skip (.bad r112)) (.bad r148))) (.bad r111))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1065 : node1065.valid ![0,1,2,2,0,0,0] ![0,1,2,2,5,4,3]=true := by decide +kernel
def node1066 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r148))) (.bad r111))) (.bad r147))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r148))) (.bad r111))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r48))) (.branch 6 1 (.branch 4 5 .skip (.bad r112)) (.bad r148))) (.bad r111)) (.bad r2541)))) (.bad r147)))) (.bad r109)) (.bad r146)))
theorem valid1066 : node1066.valid ![1,1,2,2,0,0,0] ![5,1,2,2,5,4,3]=true := by decide +kernel
def node1067 : Tree := .branch 0 1 node1065 node1066
theorem valid1067 : node1067.valid ![0,1,2,2,0,0,0] ![5,1,2,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1065,valid1066⟩
def node1068 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r54)) (.bad r115))) (.bad r153))) (.bad r152))) (.bad r52)))
theorem valid1068 : node1068.valid ![0,1,2,3,0,0,0] ![0,1,2,3,4,3,3]=true := by decide +kernel
def node1069 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r51))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r55)) (.bad r153))) (.bad r152))) (.bad r52))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r113)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r115))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r116))) (.bad r55)) (.bad r152))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r153)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r2544))) (.bad r152))) (.bad r2543))) (.bad r52))))
theorem valid1069 : node1069.valid ![1,1,2,3,0,0,0] ![5,1,2,3,4,3,3]=true := by decide +kernel
def node1070 : Tree := .branch 0 1 node1068 node1069
theorem valid1070 : node1070.valid ![0,1,2,3,0,0,0] ![5,1,2,3,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1068,valid1069⟩
def node1071 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r156)) (.bad r371))) (.bad r64)) (.bad r155))) (.bad r118))) (.branch 5 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r123))) (.bad r373))) (.bad r122)) (.bad r372))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r124))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r374))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r376))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r167)) (.bad r164)) (.bad r165))) (.bad r163)) (.bad r375))) (.bad r162)) (.bad r160))) (.bad r159)) (.bad r157)))
theorem valid1071 : node1071.valid ![0,1,2,4,0,0,0] ![0,1,2,9,4,3,2]=true := by decide +kernel
def node1072 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r156)) (.bad r371))) (.bad r64)) (.bad r155))) (.bad r118))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r64)) (.bad r119)) (.bad r156))) (.bad r155))) (.bad r118))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r154)))) (.bad r2545))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r371)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r156))) (.bad r118)) (.bad r2546)))) (.bad r2059)))
theorem valid1072 : node1072.valid ![1,1,2,4,0,0,0] ![5,1,2,4,4,3,2]=true := by decide +kernel
def node1073 : Tree := (.branch 3 6 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r123))) (.bad r373))) (.bad r122)) (.bad r372))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r161)))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r374))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r376))) (.branch 3 8 (.branch 6 1 .skip (.bad r164)) (.bad r1486))) (.bad r163)) (.bad r375))) (.bad r162)) (.bad r160)))
theorem valid1073 : node1073.valid ![1,1,2,5,0,0,0] ![1,1,2,9,3,2,2]=true := by decide +kernel
def node1074 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r373)) (.bad r2060))) (.bad r122)) (.bad r372))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r373))) (.branch 4 2 (.branch 6 1 .skip (.bad r158)) (.bad r2060))) (.bad r122)) (.bad r372))))
theorem valid1074 : node1074.valid ![2,1,2,5,0,0,0] ![5,1,2,5,3,2,2]=true := by decide +kernel
def node1075 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r161))) (.bad r2062))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r166))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r376))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r164)) (.bad r165)) (.bad r1486))) (.bad r375))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2062))) (.branch 6 1 (.branch 4 2 .skip (.bad r161)) (.bad r374))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r166))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r376))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r164)) (.bad r165)) (.bad r1486))) (.bad r375)))) (.bad r162)) (.bad r160)) (.bad r2061))
theorem valid1075 : node1075.valid ![2,1,2,6,0,0,0] ![5,1,2,9,3,2,2]=true := by decide +kernel
def node1076 : Tree := .branch 3 6 node1074 node1075
theorem valid1076 : node1076.valid ![2,1,2,5,0,0,0] ![5,1,2,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1074,valid1075⟩
def node1077 : Tree := .branch 0 2 node1073 node1076
theorem valid1077 : node1077.valid ![1,1,2,5,0,0,0] ![5,1,2,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1073,valid1076⟩
def node1078 : Tree := (.bad r159)
theorem valid1078 : node1078.valid ![1,1,2,5,4,0,0] ![5,1,2,9,4,2,2]=true := by decide +kernel
def node1079 : Tree := .branch 4 4 node1077 node1078
theorem valid1079 : node1079.valid ![1,1,2,5,0,0,0] ![5,1,2,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1077,valid1078⟩

end
end Profile60

import Profile60Boxes11
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows14
import Profile60Rows16
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
import Profile60Rows3
import Profile60Rows4
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1080 : Tree := (.bad r157)
theorem valid1080 : node1080.valid ![1,1,2,5,0,3,0] ![5,1,2,9,4,3,2]=true := by decide +kernel
def node1081 : Tree := .branch 5 3 node1079 node1080
theorem valid1081 : node1081.valid ![1,1,2,5,0,0,0] ![5,1,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1079,valid1080⟩
def node1082 : Tree := .branch 3 5 node1072 node1081
theorem valid1082 : node1082.valid ![1,1,2,4,0,0,0] ![5,1,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1072,valid1081⟩
def node1083 : Tree := .branch 0 1 node1071 node1082
theorem valid1083 : node1083.valid ![0,1,2,4,0,0,0] ![5,1,2,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1071,valid1082⟩
def node1084 : Tree := (.bad r117)
theorem valid1084 : node1084.valid ![0,1,2,4,0,0,3] ![5,1,2,9,4,3,3]=true := by decide +kernel
def node1085 : Tree := .branch 6 3 node1083 node1084
theorem valid1085 : node1085.valid ![0,1,2,4,0,0,0] ![5,1,2,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1083,valid1084⟩
def node1086 : Tree := .branch 3 4 node1070 node1085
theorem valid1086 : node1086.valid ![0,1,2,3,0,0,0] ![5,1,2,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1070,valid1085⟩
def node1087 : Tree := (.bad r370)
theorem valid1087 : node1087.valid ![0,1,2,3,5,0,0] ![5,1,2,9,5,3,3]=true := by decide +kernel
def node1088 : Tree := .branch 4 5 node1086 node1087
theorem valid1088 : node1088.valid ![0,1,2,3,0,0,0] ![5,1,2,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1086,valid1087⟩
def node1089 : Tree := (.bad r150)
theorem valid1089 : node1089.valid ![0,1,2,3,0,4,0] ![5,1,2,9,5,4,3]=true := by decide +kernel
def node1090 : Tree := .branch 5 4 node1088 node1089
theorem valid1090 : node1090.valid ![0,1,2,3,0,0,0] ![5,1,2,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1088,valid1089⟩
def node1091 : Tree := .branch 3 3 node1067 node1090
theorem valid1091 : node1091.valid ![0,1,2,2,0,0,0] ![5,1,2,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1067,valid1090⟩
def node1092 : Tree := (.bad r149)
theorem valid1092 : node1092.valid ![0,1,2,2,6,0,0] ![5,1,2,9,6,4,3]=true := by decide +kernel
def node1093 : Tree := .branch 4 6 node1091 node1092
theorem valid1093 : node1093.valid ![0,1,2,2,0,0,0] ![5,1,2,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1091,valid1092⟩
def node1094 : Tree := .branch 3 2 node1064 node1093
theorem valid1094 : node1094.valid ![0,1,2,1,0,0,0] ![5,1,2,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1064,valid1093⟩
def node1095 : Tree := (.bad r107)
theorem valid1095 : node1095.valid ![0,1,2,1,7,0,0] ![5,1,2,9,7,4,3]=true := by decide +kernel
def node1096 : Tree := .branch 4 7 node1094 node1095
theorem valid1096 : node1096.valid ![0,1,2,1,0,0,0] ![5,1,2,9,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1094,valid1095⟩
def node1097 : Tree := (.bad r140)
theorem valid1097 : node1097.valid ![0,1,2,1,0,5,0] ![5,1,2,9,7,5,3]=true := by decide +kernel
def node1098 : Tree := .branch 5 5 node1096 node1097
theorem valid1098 : node1098.valid ![0,1,2,1,0,0,0] ![5,1,2,9,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1096,valid1097⟩
def node1099 : Tree := (.bad r139)
theorem valid1099 : node1099.valid ![0,1,2,1,0,0,4] ![5,1,2,9,7,5,4]=true := by decide +kernel
def node1100 : Tree := .branch 6 4 node1098 node1099
theorem valid1100 : node1100.valid ![0,1,2,1,0,0,0] ![5,1,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1098,valid1099⟩
def node1101 : Tree := .branch 3 1 node1059 node1100
theorem valid1101 : node1101.valid ![0,1,2,0,0,0,0] ![5,1,2,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1059,valid1100⟩
def node1102 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r133))) (.bad r1))))
theorem valid1102 : node1102.valid ![0,2,2,0,0,0,0] ![5,2,2,0,0,5,4]=true := by decide +kernel
def node1103 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r7)))) (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.branch 4 5 (.branch 6 1 .skip (.bad r17)) (.bad r100))) (.bad r138))) (.bad r137))) (.bad r13))) (.bad r135)))
theorem valid1103 : node1103.valid ![0,2,2,0,1,0,0] ![0,2,2,0,6,4,3]=true := by decide +kernel
def node1104 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7))) (.bad r8))))
theorem valid1104 : node1104.valid ![1,2,2,0,1,0,0] ![5,2,2,0,1,4,3]=true := by decide +kernel
def node1105 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 6 (.branch 5 3 (.branch 6 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r18)) (.bad r138))) (.bad r137))) (.bad r13))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r98)))) (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r100))) (.branch 4 6 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r17)) (.bad r20))) (.bad r101))) (.bad r18)) (.bad r137))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r2589))) (.bad r137))) (.bad r2588))) (.bad r13)))) (.bad r135))
theorem valid1105 : node1105.valid ![1,2,2,0,2,0,0] ![5,2,2,0,6,4,3]=true := by decide +kernel
def node1106 : Tree := .branch 4 2 node1104 node1105
theorem valid1106 : node1106.valid ![1,2,2,0,1,0,0] ![5,2,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1104,valid1105⟩
def node1107 : Tree := .branch 0 1 node1103 node1106
theorem valid1107 : node1107.valid ![0,2,2,0,1,0,0] ![5,2,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1103,valid1106⟩
def node1108 : Tree := (.bad r97)
theorem valid1108 : node1108.valid ![0,2,2,0,1,5,0] ![5,2,2,0,6,5,3]=true := by decide +kernel
def node1109 : Tree := .branch 5 5 node1107 node1108
theorem valid1109 : node1109.valid ![0,2,2,0,1,0,0] ![5,2,2,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1107,valid1108⟩
def node1110 : Tree := (.bad r96)
theorem valid1110 : node1110.valid ![0,2,2,0,1,0,4] ![5,2,2,0,6,5,4]=true := by decide +kernel
def node1111 : Tree := .branch 6 4 node1109 node1110
theorem valid1111 : node1111.valid ![0,2,2,0,1,0,0] ![5,2,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1109,valid1110⟩
def node1112 : Tree := .branch 4 1 node1102 node1111
theorem valid1112 : node1112.valid ![0,2,2,0,0,0,0] ![5,2,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1102,valid1111⟩
def node1113 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102))))
theorem valid1113 : node1113.valid ![0,2,2,1,0,0,0] ![5,2,2,1,0,4,3]=true := by decide +kernel
def node1114 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r144)) (.bad r480))) (.bad r34)) (.bad r143))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid1114 : node1114.valid ![0,2,2,1,1,0,0] ![0,2,2,1,6,4,3]=true := by decide +kernel
def node1115 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r141))))
theorem valid1115 : node1115.valid ![1,2,2,1,1,0,0] ![5,2,2,1,1,4,3]=true := by decide +kernel
def node1116 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r144)) (.bad r480))) (.bad r34)) (.bad r143))) (.bad r105))) (.branch 4 6 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r34)) (.bad r106)) (.bad r144))) (.bad r143))) (.bad r105))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r142)))) (.bad r2591))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r480)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r144))) (.bad r105)) (.bad r2592)))) (.bad r2108))) (.bad r31)) (.bad r104))
theorem valid1116 : node1116.valid ![1,2,2,1,2,0,0] ![5,2,2,1,6,4,3]=true := by decide +kernel
def node1117 : Tree := .branch 4 2 node1115 node1116
theorem valid1117 : node1117.valid ![1,2,2,1,1,0,0] ![5,2,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1115,valid1116⟩
def node1118 : Tree := .branch 0 1 node1114 node1117
theorem valid1118 : node1118.valid ![0,2,2,1,1,0,0] ![5,2,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1114,valid1117⟩
def node1119 : Tree := .branch 4 1 node1113 node1118
theorem valid1119 : node1119.valid ![0,2,2,1,0,0,0] ![5,2,2,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1113,valid1118⟩
def node1120 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r41))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r482))) (.bad r111)) (.bad r481))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1120 : node1120.valid ![0,2,2,2,0,0,0] ![0,2,2,2,5,4,3]=true := by decide +kernel
def node1121 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r39)) (.bad r145))) (.bad r108)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r112))) (.bad r482))) (.bad r111)) (.bad r481))) (.bad r147))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r482)) (.bad r2109))) (.bad r111)) (.bad r481))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r482))) (.branch 4 4 (.branch 6 1 .skip (.bad r148)) (.bad r2109))) (.bad r111)) (.bad r481)))) (.bad r147)))) (.bad r109)) (.bad r146)))
theorem valid1121 : node1121.valid ![1,2,2,2,0,0,0] ![5,2,2,2,5,4,3]=true := by decide +kernel
def node1122 : Tree := .branch 0 1 node1120 node1121
theorem valid1122 : node1122.valid ![0,2,2,2,0,0,0] ![5,2,2,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1120,valid1121⟩
def node1123 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r115))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r484))) (.bad r152))) (.bad r52)) (.bad r483)))
theorem valid1123 : node1123.valid ![0,2,2,3,0,0,0] ![0,2,2,3,4,3,3]=true := by decide +kernel
def node1124 : Tree := (.branch 6 3 (.branch 4 4 (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r485))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r118)) (.bad r371))) (.bad r486))) (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r373)) (.bad r488))) (.bad r122)) (.bad r372))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 4 2 .skip (.bad r129))) (.branch 4 1 (.branch 3 8 .skip (.bad r166)) (.bad r490))) (.branch 6 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r161)) (.bad r165))) (.bad r376)) (.bad r374))) (.bad r162)) (.bad r160)) (.bad r489))) (.bad r157))) (.bad r487)) (.bad r117))
theorem valid1124 : node1124.valid ![0,2,2,4,0,0,0] ![0,2,2,8,4,3,3]=true := by decide +kernel
def node1125 : Tree := .branch 3 4 node1123 node1124
theorem valid1125 : node1125.valid ![0,2,2,3,0,0,0] ![0,2,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1123,valid1124⟩
def node1126 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r50))) (.bad r51))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r151))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r153)))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r484))) (.bad r152))) (.bad r52)) (.bad r483))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r113)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r153))) (.bad r2111))) (.bad r152)) (.bad r2110))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2111))) (.branch 6 1 (.branch 4 4 .skip (.bad r153)) (.bad r484))) (.bad r152)) (.bad r2110)))) (.bad r52)) (.bad r483))))
theorem valid1126 : node1126.valid ![1,2,2,3,0,0,0] ![5,2,2,3,4,3,3]=true := by decide +kernel
def node1127 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r485))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r155))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r119))) (.bad r156))) (.bad r118)) (.bad r486))) (.branch 4 3 (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r122)) (.bad r158)) (.bad r373))) (.bad r372))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 7 .skip (.bad r375))) (.branch 3 7 (.branch 4 1 .skip (.bad r490)) (.bad r1520))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r376)) (.bad r374)) (.bad r1519))) (.bad r160)) (.bad r489))) (.bad r157)) (.bad r1518)))
theorem valid1127 : node1127.valid ![1,2,2,4,0,0,0] ![1,2,2,8,3,3,2]=true := by decide +kernel
def node1128 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r485))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r371)))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r2113))) (.bad r486))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r371)))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r2113))) (.bad r486))))
theorem valid1128 : node1128.valid ![2,2,2,4,0,0,0] ![5,2,2,4,3,2,2]=true := by decide +kernel
def node1129 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r372))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r158))) (.bad r373))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r375)) (.bad r1486)))) (.branch 3 7 (.branch 4 1 .skip (.bad r490)) (.bad r1520))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r376)) (.bad r374)) (.bad r1519))) (.bad r489))) (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r372)) (.bad r488)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r121)) (.bad r158)) (.bad r3014))) (.bad r373))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r375)) (.bad r3015))) (.bad r1486))) (.branch 3 7 (.branch 4 1 .skip (.bad r490)) (.bad r1520))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r376)) (.bad r3016))) (.bad r374)) (.bad r1519))) (.bad r489)))) (.bad r1518)) (.bad r2114))
theorem valid1129 : node1129.valid ![2,2,2,5,0,0,0] ![5,2,2,8,3,2,2]=true := by decide +kernel
def node1130 : Tree := .branch 3 5 node1128 node1129
theorem valid1130 : node1130.valid ![2,2,2,4,0,0,0] ![5,2,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1128,valid1129⟩
def node1131 : Tree := (.bad r2112)
theorem valid1131 : node1131.valid ![2,2,2,4,0,3,0] ![5,2,2,8,3,3,2]=true := by decide +kernel
def node1132 : Tree := .branch 5 3 node1130 node1131
theorem valid1132 : node1132.valid ![2,2,2,4,0,0,0] ![5,2,2,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1130,valid1131⟩
def node1133 : Tree := .branch 0 2 node1127 node1132
theorem valid1133 : node1133.valid ![1,2,2,4,0,0,0] ![5,2,2,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1127,valid1132⟩
def node1134 : Tree := (.bad r487)
theorem valid1134 : node1134.valid ![1,2,2,4,4,0,0] ![5,2,2,8,4,3,2]=true := by decide +kernel
def node1135 : Tree := .branch 4 4 node1133 node1134
theorem valid1135 : node1135.valid ![1,2,2,4,0,0,0] ![5,2,2,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1133,valid1134⟩
def node1136 : Tree := (.bad r117)
theorem valid1136 : node1136.valid ![1,2,2,4,0,0,3] ![5,2,2,8,4,3,3]=true := by decide +kernel
def node1137 : Tree := .branch 6 3 node1135 node1136
theorem valid1137 : node1137.valid ![1,2,2,4,0,0,0] ![5,2,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1135,valid1136⟩
def node1138 : Tree := .branch 3 4 node1126 node1137
theorem valid1138 : node1138.valid ![1,2,2,3,0,0,0] ![5,2,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1126,valid1137⟩
def node1139 : Tree := .branch 0 1 node1125 node1138
theorem valid1139 : node1139.valid ![0,2,2,3,0,0,0] ![5,2,2,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1125,valid1138⟩
def node1140 : Tree := (.bad r370)
theorem valid1140 : node1140.valid ![0,2,2,3,5,0,0] ![5,2,2,8,5,3,3]=true := by decide +kernel
def node1141 : Tree := .branch 4 5 node1139 node1140
theorem valid1141 : node1141.valid ![0,2,2,3,0,0,0] ![5,2,2,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1139,valid1140⟩
def node1142 : Tree := (.bad r150)
theorem valid1142 : node1142.valid ![0,2,2,3,0,4,0] ![5,2,2,8,5,4,3]=true := by decide +kernel
def node1143 : Tree := .branch 5 4 node1141 node1142
theorem valid1143 : node1143.valid ![0,2,2,3,0,0,0] ![5,2,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1141,valid1142⟩
def node1144 : Tree := .branch 3 3 node1122 node1143
theorem valid1144 : node1144.valid ![0,2,2,2,0,0,0] ![5,2,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1122,valid1143⟩
def node1145 : Tree := (.bad r149)
theorem valid1145 : node1145.valid ![0,2,2,2,6,0,0] ![5,2,2,8,6,4,3]=true := by decide +kernel
def node1146 : Tree := .branch 4 6 node1144 node1145
theorem valid1146 : node1146.valid ![0,2,2,2,0,0,0] ![5,2,2,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1144,valid1145⟩
def node1147 : Tree := .branch 3 2 node1119 node1146
theorem valid1147 : node1147.valid ![0,2,2,1,0,0,0] ![5,2,2,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1119,valid1146⟩
def node1148 : Tree := (.bad r140)
theorem valid1148 : node1148.valid ![0,2,2,1,0,5,0] ![5,2,2,8,6,5,3]=true := by decide +kernel
def node1149 : Tree := .branch 5 5 node1147 node1148
theorem valid1149 : node1149.valid ![0,2,2,1,0,0,0] ![5,2,2,8,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1147,valid1148⟩
def node1150 : Tree := (.bad r139)
theorem valid1150 : node1150.valid ![0,2,2,1,0,0,4] ![5,2,2,8,6,5,4]=true := by decide +kernel
def node1151 : Tree := .branch 6 4 node1149 node1150
theorem valid1151 : node1151.valid ![0,2,2,1,0,0,0] ![5,2,2,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1149,valid1150⟩
def node1152 : Tree := .branch 3 1 node1112 node1151
theorem valid1152 : node1152.valid ![0,2,2,0,0,0,0] ![5,2,2,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1112,valid1151⟩
def node1153 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 5 .skip (.bad r4)) (.bad r133))) (.bad r95))) (.bad r1))))
theorem valid1153 : node1153.valid ![0,3,2,0,0,0,0] ![5,3,2,0,0,5,4]=true := by decide +kernel
def node1154 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r6)) (.bad r7)))) (.branch 5 4 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r100))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r596))) (.bad r137))) (.bad r13)) (.bad r595))) (.bad r135)))
theorem valid1154 : node1154.valid ![0,3,2,0,1,0,0] ![0,3,2,0,6,4,3]=true := by decide +kernel
def node1155 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r7)) (.bad r8))) (.bad r134))))
theorem valid1155 : node1155.valid ![1,3,2,0,1,0,0] ![5,3,2,0,1,4,3]=true := by decide +kernel
def node1156 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r10))) (.bad r11))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r100)) (.bad r138)))) (.branch 5 1 (.branch 4 6 .skip (.bad r101)) (.bad r596))) (.bad r137))) (.bad r13)) (.bad r595))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r10)) (.bad r11))) (.bad r98)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r2164))) (.bad r137)) (.bad r2163))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r2164))) (.branch 6 1 (.branch 4 6 .skip (.bad r138)) (.bad r596))) (.bad r137)) (.bad r2163)))) (.bad r13)) (.bad r595)))) (.bad r135))
theorem valid1156 : node1156.valid ![1,3,2,0,2,0,0] ![5,3,2,0,6,4,3]=true := by decide +kernel
def node1157 : Tree := .branch 4 2 node1155 node1156
theorem valid1157 : node1157.valid ![1,3,2,0,1,0,0] ![5,3,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1155,valid1156⟩
def node1158 : Tree := .branch 0 1 node1154 node1157
theorem valid1158 : node1158.valid ![0,3,2,0,1,0,0] ![5,3,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1154,valid1157⟩
def node1159 : Tree := (.bad r97)
theorem valid1159 : node1159.valid ![0,3,2,0,1,5,0] ![5,3,2,0,6,5,3]=true := by decide +kernel
def node1160 : Tree := .branch 5 5 node1158 node1159
theorem valid1160 : node1160.valid ![0,3,2,0,1,0,0] ![5,3,2,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1158,valid1159⟩
def node1161 : Tree := (.bad r96)
theorem valid1161 : node1161.valid ![0,3,2,0,1,0,4] ![5,3,2,0,6,5,4]=true := by decide +kernel
def node1162 : Tree := .branch 6 4 node1160 node1161
theorem valid1162 : node1162.valid ![0,3,2,0,1,0,0] ![5,3,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1160,valid1161⟩
def node1163 : Tree := .branch 4 1 node1153 node1162
theorem valid1163 : node1163.valid ![0,3,2,0,0,0,0] ![5,3,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1153,valid1162⟩
def node1164 : Tree := (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 5 .skip (.bad r2231))) (.bad r717))) (.bad r133))) (.bad r95))) (.bad r1)))
theorem valid1164 : node1164.valid ![0,4,2,0,0,0,0] ![5,4,2,0,0,5,4]=true := by decide +kernel
def node1165 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r718))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r138))) (.bad r721))) (.bad r137)) (.bad r720))) (.bad r595))) (.bad r135)) (.bad r719)))
theorem valid1165 : node1165.valid ![0,4,2,0,1,0,0] ![0,4,2,0,6,4,3]=true := by decide +kernel
def node1166 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 2 (.branch 5 4 .skip (.bad r8)) (.bad r2232))) (.bad r718))) (.bad r134))))
theorem valid1166 : node1166.valid ![1,4,2,0,1,0,0] ![5,4,2,0,1,4,3]=true := by decide +kernel
def node1167 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r721)) (.bad r1606))) (.bad r137)) (.bad r720))) (.bad r595))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r98)) (.bad r2233)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r101))) (.branch 4 5 (.branch 6 1 .skip (.bad r596)) (.bad r1606))) (.bad r137)) (.bad r720))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 6 .skip (.bad r3225))) (.bad r721))) (.branch 4 5 (.branch 6 1 .skip (.bad r596)) (.bad r1606))) (.bad r137)) (.bad r720)))) (.bad r595)))) (.bad r135)) (.bad r719))
theorem valid1167 : node1167.valid ![1,4,2,0,2,0,0] ![5,4,2,0,6,4,3]=true := by decide +kernel
def node1168 : Tree := .branch 4 2 node1166 node1167
theorem valid1168 : node1168.valid ![1,4,2,0,1,0,0] ![5,4,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1166,valid1167⟩
def node1169 : Tree := .branch 0 1 node1165 node1168
theorem valid1169 : node1169.valid ![0,4,2,0,1,0,0] ![5,4,2,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1165,valid1168⟩

end
end Profile60

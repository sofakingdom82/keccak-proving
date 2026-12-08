import Profile61Boxes11
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows24
import Profile61Rows26
import Profile61Rows27
import Profile61Rows29
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1080 : Tree := (.bad r1898)
theorem valid1080 : node1080.valid ![0,7,0,3,1,0,0,2] ![0,10,0,3,4,3,2,2]=true := by decide +kernel
def node1081 : Tree := .branch 7 2 node1079 node1080
theorem valid1081 : node1081.valid ![0,7,0,3,1,0,0,0] ![0,10,0,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1079,valid1080⟩
def node1082 : Tree := .branch 4 1 node1078 node1081
theorem valid1082 : node1082.valid ![0,7,0,3,0,0,0,0] ![0,10,0,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1078,valid1081⟩
def node1083 : Tree := (.bad r1897)
theorem valid1083 : node1083.valid ![0,7,0,3,0,4,0,0] ![0,10,0,3,4,4,2,2]=true := by decide +kernel
def node1084 : Tree := .branch 5 4 node1082 node1083
theorem valid1084 : node1084.valid ![0,7,0,3,0,0,0,0] ![0,10,0,3,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1082,valid1083⟩
def node1085 : Tree := (.bad r1895)
theorem valid1085 : node1085.valid ![0,7,0,3,0,0,3,0] ![0,10,0,3,4,4,3,2]=true := by decide +kernel
def node1086 : Tree := .branch 6 3 node1084 node1085
theorem valid1086 : node1086.valid ![0,7,0,3,0,0,0,0] ![0,10,0,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1084,valid1085⟩
def node1087 : Tree := .branch 1 7 node1077 node1086
theorem valid1087 : node1087.valid ![0,6,0,3,0,0,0,0] ![0,10,0,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1077,valid1086⟩
def node1088 : Tree := .branch 1 6 node1076 node1087
theorem valid1088 : node1088.valid ![0,5,0,3,0,0,0,0] ![0,10,0,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1076,valid1087⟩
def node1089 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r1258))) (.bad r1257))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1477)) (.bad r2919))) (.bad r132)) (.bad r1476))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r1262))) (.branch 5 1 (.branch 4 4 .skip (.bad r1051)) (.bad r2921))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r1050))) (.bad r1263)) (.bad r1478))) (.bad r1049)) (.bad r1261)) (.bad r2920))) (.bad r1259)))
theorem valid1089 : node1089.valid ![1,5,0,3,0,0,0,0] ![1,5,0,3,4,3,3,2]=true := by decide +kernel
def node1090 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r1258))) (.bad r1257))) (.bad r126))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r99)) (.bad r4022)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r128))) (.branch 6 1 (.branch 7 1 .skip (.bad r1258)) (.bad r1475))) (.bad r127)) (.bad r1257))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r1258))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1258)) (.bad r6975)))) (.bad r5784))) (.bad r126))))
theorem valid1090 : node1090.valid ![2,5,0,3,0,0,0,0] ![5,5,0,3,0,3,3,2]=true := by decide +kernel
def node1091 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 5 2 (.branch 7 1 .skip (.bad r1260)) (.bad r2919))) (.bad r132)) (.bad r1476))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1262)) (.bad r2833)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1051)) (.bad r2921))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r1050))) (.bad r1263)) (.bad r1478))) (.bad r1049)) (.bad r1261)) (.bad r2920)))
theorem valid1091 : node1091.valid ![2,5,0,3,1,0,0,0] ![2,5,0,3,4,3,2,2]=true := by decide +kernel
def node1092 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5785))) (.bad r1477))) (.branch 5 2 (.branch 7 1 .skip (.bad r1260)) (.bad r2919))) (.bad r132)) (.bad r1476))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1262)) (.bad r2833)))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1051)) (.bad r5788))) (.bad r2921))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r1050)) (.bad r5786))) (.bad r1263)) (.bad r1478))) (.bad r1049)) (.bad r1261)) (.bad r2920)))
theorem valid1092 : node1092.valid ![3,5,0,3,1,0,0,0] ![5,5,0,3,4,3,2,2]=true := by decide +kernel
def node1093 : Tree := .branch 0 3 node1091 node1092
theorem valid1093 : node1093.valid ![2,5,0,3,1,0,0,0] ![5,5,0,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1091,valid1092⟩
def node1094 : Tree := (.bad r1259)
theorem valid1094 : node1094.valid ![2,5,0,3,1,0,3,0] ![5,5,0,3,4,3,3,2]=true := by decide +kernel
def node1095 : Tree := .branch 6 3 node1093 node1094
theorem valid1095 : node1095.valid ![2,5,0,3,1,0,0,0] ![5,5,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1093,valid1094⟩
def node1096 : Tree := .branch 4 1 node1090 node1095
theorem valid1096 : node1096.valid ![2,5,0,3,0,0,0,0] ![5,5,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1090,valid1095⟩
def node1097 : Tree := .branch 0 2 node1089 node1096
theorem valid1097 : node1097.valid ![1,5,0,3,0,0,0,0] ![5,5,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1089,valid1096⟩
def node1098 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3069))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r1258))) (.bad r126)) (.bad r3070))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r1260)) (.bad r1477))) (.bad r1476))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1262)) (.bad r1681)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2921)) (.bad r1680))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1263)) (.bad r1478)) (.bad r1679))) (.bad r1261)) (.bad r2920))) (.bad r1259)) (.bad r1678)))
theorem valid1098 : node1098.valid ![1,6,0,3,0,0,0,0] ![1,6,0,3,4,3,3,2]=true := by decide +kernel
def node1099 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1677))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1258)) (.bad r1896))) (.bad r3070))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1677)) (.bad r2084)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2481))) (.bad r3312))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1475)) (.bad r2303))) (.bad r1896))) (.bad r2085)) (.bad r3311))))
theorem valid1099 : node1099.valid ![1,7,0,3,0,0,0,0] ![1,10,0,3,0,3,2,2]=true := by decide +kernel
def node1100 : Tree := (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1476)) (.bad r1899)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r1260))) (.bad r1477))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1680))) (.branch 4 3 (.branch 7 1 .skip (.bad r1478)) (.bad r3193))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1681)) (.bad r1901)) (.bad r1679))) (.bad r1900)) (.bad r3192)))
theorem valid1100 : node1100.valid ![1,7,0,3,1,0,0,0] ![1,7,0,3,4,2,2,1]=true := by decide +kernel
def node1101 : Tree := (.branch 4 4 (.branch 7 1 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1476)) (.bad r1899)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1679))) (.branch 5 1 (.branch 6 1 .skip (.bad r2087)) (.bad r2088))) (.bad r1900)) (.bad r2086))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2086)) (.bad r2088)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2087)) (.bad r3408))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2485))) (.branch 4 2 (.branch 6 1 .skip (.bad r2482)) (.bad r3489))) (.bad r2483))) (.bad r2305))) (.branch 6 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2306))) (.branch 1 9 (.branch 5 1 .skip (.bad r1901)) (.bad r3409))) (.bad r1477)) (.bad r1680)) (.bad r3313))) (.bad r3314))
theorem valid1101 : node1101.valid ![1,8,0,3,1,0,0,0] ![1,10,0,3,4,2,2,1]=true := by decide +kernel
def node1102 : Tree := .branch 1 8 node1100 node1101
theorem valid1102 : node1102.valid ![1,7,0,3,1,0,0,0] ![1,10,0,3,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1100,valid1101⟩
def node1103 : Tree := (.bad r1678)
theorem valid1103 : node1103.valid ![1,7,0,3,1,3,0,0] ![1,10,0,3,4,3,2,1]=true := by decide +kernel
def node1104 : Tree := .branch 5 3 node1102 node1103
theorem valid1104 : node1104.valid ![1,7,0,3,1,0,0,0] ![1,10,0,3,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1102,valid1103⟩
def node1105 : Tree := (.bad r1898)
theorem valid1105 : node1105.valid ![1,7,0,3,1,0,0,2] ![1,10,0,3,4,3,2,2]=true := by decide +kernel
def node1106 : Tree := .branch 7 2 node1104 node1105
theorem valid1106 : node1106.valid ![1,7,0,3,1,0,0,0] ![1,10,0,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1104,valid1105⟩
def node1107 : Tree := .branch 4 1 node1099 node1106
theorem valid1107 : node1107.valid ![1,7,0,3,0,0,0,0] ![1,10,0,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1099,valid1106⟩
def node1108 : Tree := (.bad r1895)
theorem valid1108 : node1108.valid ![1,7,0,3,0,0,3,0] ![1,10,0,3,4,3,3,2]=true := by decide +kernel
def node1109 : Tree := .branch 6 3 node1107 node1108
theorem valid1109 : node1109.valid ![1,7,0,3,0,0,0,0] ![1,10,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1107,valid1108⟩
def node1110 : Tree := .branch 1 7 node1098 node1109
theorem valid1110 : node1110.valid ![1,6,0,3,0,0,0,0] ![1,10,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1098,valid1109⟩
def node1111 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3069))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r1258))) (.bad r126)) (.bad r3070))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1677)) (.bad r3069)))) (.branch 7 2 (.branch 7 1 (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r3407))) (.bad r4217))) (.bad r3311))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1258)) (.bad r3312))) (.bad r1896))) (.bad r3070))) (.bad r1895)))
theorem valid1111 : node1111.valid ![2,6,0,3,0,0,0,0] ![2,9,0,3,0,3,3,2]=true := by decide +kernel
def node1112 : Tree := (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1895)) (.bad r6002))) (.bad r3069))) (.bad r1677))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3311))) (.branch 6 2 (.branch 1 8 .skip (.bad r4217)) (.bad r1257))) (.bad r1475))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r1475)) (.bad r7071))) (.bad r6004))) .skip)) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1896)) (.bad r6003))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r128)) (.bad r4937)) (.bad r6005))) (.bad r125)) (.bad r1258))) (.bad r126)) (.bad r3070))) .skip)
theorem valid1112 : node1112.valid ![3,6,0,3,0,0,0,0] ![5,9,0,3,0,3,3,2]=true := by decide +kernel
def node1113 : Tree := .branch 0 3 node1111 node1112
theorem valid1113 : node1113.valid ![2,6,0,3,0,0,0,0] ![5,9,0,3,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1111,valid1112⟩
def node1114 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1260))) (.branch 6 1 (.branch 7 1 .skip (.bad r1477)) (.bad r2919))) (.bad r132)) (.bad r1476))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1262)) (.bad r1681)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2921)) (.bad r1680))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1263)) (.bad r1478)) (.bad r1679))) (.bad r1261)) (.bad r2920)))
theorem valid1114 : node1114.valid ![2,6,0,3,1,0,0,0] ![2,6,0,3,4,2,2,2]=true := by decide +kernel
def node1115 : Tree := (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2305))) (.branch 6 2 (.branch 1 9 .skip (.bad r3408)) (.bad r1476))) (.bad r1899))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3313))) (.branch 1 8 (.branch 6 1 .skip (.bad r1260)) (.bad r4219))) (.bad r131)) (.bad r1477))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 8 .skip (.bad r3314))) (.branch 4 3 (.branch 1 9 .skip (.bad r3409)) (.bad r1680))) (.branch 4 3 (.branch 7 1 .skip (.bad r1478)) (.bad r3193))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1901)) (.bad r1679)) (.bad r4149))) (.bad r1900)) (.bad r3192))) (.bad r1898))
theorem valid1115 : node1115.valid ![2,7,0,3,1,0,0,0] ![2,9,0,3,4,2,2,2]=true := by decide +kernel
def node1116 : Tree := .branch 1 7 node1114 node1115
theorem valid1116 : node1116.valid ![2,6,0,3,1,0,0,0] ![2,9,0,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1114,valid1115⟩
def node1117 : Tree := (.branch 0 4 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1260))) (.branch 6 1 (.branch 7 1 .skip (.bad r1477)) (.bad r2919))) (.bad r132)) (.bad r1476))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1476)) (.bad r1899)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1477)) (.bad r4938))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r4219))) (.branch 5 1 (.branch 7 1 .skip (.bad r3313)) (.bad r5038))) (.bad r4218))) (.bad r1898))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1476)) (.bad r2919)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1477)) (.bad r6007))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1477))) (.branch 5 1 (.branch 7 1 .skip (.bad r4938)) (.bad r6190))) (.bad r6188))) (.branch 1 7 (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2919))) (.bad r7073))) (.bad r7072)) .skip)) (.bad r6006)) .skip))
theorem valid1117 : node1117.valid ![3,6,0,3,1,0,0,0] ![5,8,0,3,1,2,2,2]=true := by decide +kernel
def node1118 : Tree := (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 7 .skip (.bad r4939))) (.branch 4 3 (.branch 1 8 .skip (.bad r5039)) (.bad r1680))) (.branch 4 3 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1478)) (.bad r4841))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r1681)) (.bad r4149)) (.bad r6008))) (.bad r2921)) (.bad r1679))) (.bad r1261)) (.bad r2920)) (.bad r4840))
theorem valid1118 : node1118.valid ![3,6,0,3,2,0,0,0] ![5,8,0,3,4,2,2,2]=true := by decide +kernel
def node1119 : Tree := .branch 4 2 node1117 node1118
theorem valid1119 : node1119.valid ![3,6,0,3,1,0,0,0] ![5,8,0,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1117,valid1118⟩
def node1120 : Tree := .skip
theorem valid1120 : node1120.valid ![3,9,0,3,1,0,0,0] ![5,9,0,3,4,2,2,2]=true := by decide +kernel
def node1121 : Tree := .branch 1 9 node1119 node1120
theorem valid1121 : node1121.valid ![3,6,0,3,1,0,0,0] ![5,9,0,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1119,valid1120⟩
def node1122 : Tree := .branch 0 3 node1116 node1121
theorem valid1122 : node1122.valid ![2,6,0,3,1,0,0,0] ![5,9,0,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1116,valid1121⟩
def node1123 : Tree := (.bad r1259)
theorem valid1123 : node1123.valid ![2,6,0,3,1,0,3,0] ![5,9,0,3,4,2,3,2]=true := by decide +kernel
def node1124 : Tree := .branch 6 3 node1122 node1123
theorem valid1124 : node1124.valid ![2,6,0,3,1,0,0,0] ![5,9,0,3,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1122,valid1123⟩
def node1125 : Tree := (.bad r1678)
theorem valid1125 : node1125.valid ![2,6,0,3,1,3,0,0] ![5,9,0,3,4,3,3,2]=true := by decide +kernel
def node1126 : Tree := .branch 5 3 node1124 node1125
theorem valid1126 : node1126.valid ![2,6,0,3,1,0,0,0] ![5,9,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1124,valid1125⟩
def node1127 : Tree := .branch 4 1 node1113 node1126
theorem valid1127 : node1127.valid ![2,6,0,3,0,0,0,0] ![5,9,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1113,valid1126⟩
def node1128 : Tree := .skip
theorem valid1128 : node1128.valid ![2,10,0,3,0,0,0,0] ![5,10,0,3,4,3,3,2]=true := by decide +kernel
def node1129 : Tree := .branch 1 10 node1127 node1128
theorem valid1129 : node1129.valid ![2,6,0,3,0,0,0,0] ![5,10,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1127,valid1128⟩
def node1130 : Tree := .branch 0 2 node1110 node1129
theorem valid1130 : node1130.valid ![1,6,0,3,0,0,0,0] ![5,10,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1110,valid1129⟩
def node1131 : Tree := .branch 1 6 node1097 node1130
theorem valid1131 : node1131.valid ![1,5,0,3,0,0,0,0] ![5,10,0,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1097,valid1130⟩
def node1132 : Tree := (.bad r2918)
theorem valid1132 : node1132.valid ![1,5,0,3,0,4,0,0] ![5,10,0,3,4,4,3,2]=true := by decide +kernel
def node1133 : Tree := .branch 5 4 node1131 node1132
theorem valid1133 : node1133.valid ![1,5,0,3,0,0,0,0] ![5,10,0,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1131,valid1132⟩
def node1134 : Tree := .branch 0 1 node1088 node1133
theorem valid1134 : node1134.valid ![0,5,0,3,0,0,0,0] ![5,10,0,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1088,valid1133⟩
def node1135 : Tree := (.bad r1479)
theorem valid1135 : node1135.valid ![0,5,0,3,5,0,0,0] ![5,10,0,3,5,4,3,2]=true := by decide +kernel
def node1136 : Tree := .branch 4 5 node1134 node1135
theorem valid1136 : node1136.valid ![0,5,0,3,0,0,0,0] ![5,10,0,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1134,valid1135⟩
def node1137 : Tree := (.bad r1474)
theorem valid1137 : node1137.valid ![0,5,0,3,0,0,0,3] ![5,10,0,3,5,4,3,3]=true := by decide +kernel
def node1138 : Tree := .branch 7 3 node1136 node1137
theorem valid1138 : node1138.valid ![0,5,0,3,0,0,0,0] ![5,10,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1136,valid1137⟩
def node1139 : Tree := .branch 1 5 node1075 node1138
theorem valid1139 : node1139.valid ![0,4,0,3,0,0,0,0] ![5,10,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1075,valid1138⟩
def node1140 : Tree := .branch 1 4 node1060 node1139
theorem valid1140 : node1140.valid ![0,3,0,3,0,0,0,0] ![5,10,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1060,valid1139⟩
def node1141 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r127)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r1053))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r868))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r1055))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r1054))) (.bad r149)))
theorem valid1141 : node1141.valid ![0,3,0,4,0,0,0,0] ![0,3,0,4,4,3,3,2]=true := by decide +kernel
def node1142 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r1053))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r157))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r1055))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r1054))) (.bad r149)))
theorem valid1142 : node1142.valid ![1,3,0,4,0,0,0,0] ![1,3,0,4,4,3,3,2]=true := by decide +kernel
def node1143 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r145)))) (.bad r4609))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r4610))))
theorem valid1143 : node1143.valid ![2,3,0,4,0,0,0,0] ![5,3,0,4,0,3,3,2]=true := by decide +kernel
def node1144 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r868)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1055)) (.bad r3782))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r3781))) (.bad r153)) (.bad r1054)))
theorem valid1144 : node1144.valid ![2,3,0,4,1,0,0,0] ![2,3,0,4,4,2,2,2]=true := by decide +kernel
def node1145 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r150))) (.branch 6 1 (.branch 7 1 .skip (.bad r152)) (.bad r1053))) (.bad r132)) (.bad r151))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.bad r6698)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r868)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1055)) (.bad r3782))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r3781))) (.bad r153)) (.bad r1054)))
theorem valid1145 : node1145.valid ![3,3,0,4,1,0,0,0] ![5,3,0,4,4,2,2,2]=true := by decide +kernel
def node1146 : Tree := .branch 0 3 node1144 node1145
theorem valid1146 : node1146.valid ![2,3,0,4,1,0,0,0] ![5,3,0,4,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1144,valid1145⟩
def node1147 : Tree := (.bad r149)
theorem valid1147 : node1147.valid ![2,3,0,4,1,0,3,0] ![5,3,0,4,4,2,3,2]=true := by decide +kernel
def node1148 : Tree := .branch 6 3 node1146 node1147
theorem valid1148 : node1148.valid ![2,3,0,4,1,0,0,0] ![5,3,0,4,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1146,valid1147⟩
def node1149 : Tree := (.bad r3780)
theorem valid1149 : node1149.valid ![2,3,0,4,1,3,0,0] ![5,3,0,4,4,3,3,2]=true := by decide +kernel
def node1150 : Tree := .branch 5 3 node1148 node1149
theorem valid1150 : node1150.valid ![2,3,0,4,1,0,0,0] ![5,3,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1148,valid1149⟩
def node1151 : Tree := .branch 4 1 node1143 node1150
theorem valid1151 : node1151.valid ![2,3,0,4,0,0,0,0] ![5,3,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1143,valid1150⟩
def node1152 : Tree := .branch 0 2 node1142 node1151
theorem valid1152 : node1152.valid ![1,3,0,4,0,0,0,0] ![5,3,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1142,valid1151⟩
def node1153 : Tree := .branch 0 1 node1141 node1152
theorem valid1153 : node1153.valid ![0,3,0,4,0,0,0,0] ![5,3,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1141,valid1152⟩
def node1154 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r1058))) (.bad r163)) (.bad r1057))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r1059))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r870))) (.branch 4 3 (.branch 7 1 .skip (.bad r170)) (.bad r1060))) (.bad r169)) (.bad r869))) (.bad r168)) (.bad r166)))
theorem valid1154 : node1154.valid ![0,3,0,5,0,0,0,0] ![0,3,0,5,4,3,2,2]=true := by decide +kernel
def node1155 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r1058))) (.bad r163)) (.bad r1057))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r169)) (.bad r171)) (.bad r870))) (.bad r869))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r170))) (.bad r172)) (.bad r1059))) (.bad r168)) (.bad r166)))
theorem valid1155 : node1155.valid ![1,3,0,5,0,0,0,0] ![1,3,0,5,3,3,2,2]=true := by decide +kernel
def node1156 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1058)) (.bad r3783))) (.bad r163)) (.bad r1057))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r869))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r3785))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r870)) (.bad r1059))) (.bad r168)) (.bad r166)) (.bad r3784)))
theorem valid1156 : node1156.valid ![2,3,0,5,0,0,0,0] ![2,3,0,5,3,3,2,2]=true := by decide +kernel
def node1157 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1058))) (.branch 5 2 (.branch 7 1 .skip (.bad r164)) (.bad r3783))) (.bad r163)) (.bad r1057))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r869)) (.bad r1060)))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r3785))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171)) (.bad r5399))) (.bad r870)) (.bad r1059))) (.bad r168)) (.bad r166)) (.bad r3784)))
theorem valid1157 : node1157.valid ![3,3,0,5,0,0,0,0] ![5,3,0,5,3,3,2,2]=true := by decide +kernel
def node1158 : Tree := .branch 0 3 node1156 node1157
theorem valid1158 : node1158.valid ![2,3,0,5,0,0,0,0] ![5,3,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1156,valid1157⟩
def node1159 : Tree := .branch 0 2 node1155 node1158
theorem valid1159 : node1159.valid ![1,3,0,5,0,0,0,0] ![5,3,0,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1155,valid1158⟩
def node1160 : Tree := (.bad r2763)
theorem valid1160 : node1160.valid ![1,3,0,5,4,0,0,0] ![5,3,0,5,4,3,2,2]=true := by decide +kernel
def node1161 : Tree := .branch 4 4 node1159 node1160
theorem valid1161 : node1161.valid ![1,3,0,5,0,0,0,0] ![5,3,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1159,valid1160⟩
def node1162 : Tree := .branch 0 1 node1154 node1161
theorem valid1162 : node1162.valid ![0,3,0,5,0,0,0,0] ![5,3,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1154,valid1161⟩
def node1163 : Tree := (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r175))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r1063))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r872))) (.bad r179)) (.bad r1062))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r697)))) (.branch 4 1 (.branch 5 1 .skip (.bad r875)) (.bad r1065))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r1064))) (.branch 5 2 (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r195))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r699))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r877))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.branch 5 1 (.branch 3 11 .skip (.row 5)) (.bad r204))) (.bad r700)) (.bad r878)) (.bad r1066))) (.bad r698))) (.bad r876)) (.bad r874)))
theorem valid1163 : node1163.valid ![0,3,0,6,0,0,0,0] ![0,3,0,11,3,2,2,1]=true := by decide +kernel
def node1164 : Tree := (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r1063))) (.branch 4 2 (.branch 7 1 .skip (.bad r180)) (.bad r2764))) (.bad r179)) (.bad r1062))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r189))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r2766))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r697)) (.bad r875)) (.bad r1064))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r878))) (.branch 3 9 (.branch 6 1 .skip (.bad r194)) (.bad r2703))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r699)) (.bad r877)) (.bad r1066))) (.bad r2702)) (.bad r2767))) (.bad r876)) (.bad r874)) (.bad r2765)))
theorem valid1164 : node1164.valid ![1,3,0,6,0,0,0,0] ![1,3,0,10,3,2,2,1]=true := by decide +kernel
def node1165 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r3786))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r873))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r1063))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r872)) (.bad r2764))) (.bad r179)) (.bad r1062))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r3786))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5403))) (.bad r873))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r1063))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r872)) (.bad r2764))) (.bad r179)) (.bad r1062))))
theorem valid1165 : node1165.valid ![2,3,0,6,0,0,0,0] ![5,3,0,6,3,2,2,1]=true := by decide +kernel
def node1166 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r189))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r2766))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r697)) (.bad r875)) (.bad r1064))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r878))) (.branch 3 9 (.branch 6 1 .skip (.bad r194)) (.bad r2703))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r699)) (.bad r877)) (.bad r1066))) (.bad r2702)) (.bad r2767))) (.branch 3 10 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r2702)) (.bad r1066)))) (.branch 3 8 (.branch 4 1 .skip (.bad r1065)) (.bad r2767))) (.branch 4 1 (.branch 7 1 (.branch 3 8 .skip (.branch 0 4 (.branch 3 9 .skip (.bad r878)) (.bad r5406))) (.bad r185)) (.bad r2766))) (.branch 6 1 (.branch 7 1 (.branch 3 9 (.branch 4 1 .skip (.branch 0 4 (.branch 3 8 (.branch 4 2 .skip (.bad r697)) (.bad r877)) (.bad r5404))) (.bad r2703)) (.bad r875)) (.bad r1064))) (.bad r4611))) (.bad r876)) (.bad r874)) (.bad r2765))
theorem valid1166 : node1166.valid ![2,3,0,7,0,0,0,0] ![5,3,0,10,3,2,2,1]=true := by decide +kernel
def node1167 : Tree := .branch 3 7 node1165 node1166
theorem valid1167 : node1167.valid ![2,3,0,6,0,0,0,0] ![5,3,0,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1165,valid1166⟩
def node1168 : Tree := .branch 0 2 node1164 node1167
theorem valid1168 : node1168.valid ![1,3,0,6,0,0,0,0] ![5,3,0,10,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1164,valid1167⟩
def node1169 : Tree := (.bad r2653)
theorem valid1169 : node1169.valid ![1,3,0,11,0,0,0,0] ![5,3,0,11,3,2,2,1]=true := by decide +kernel

end
end Profile61

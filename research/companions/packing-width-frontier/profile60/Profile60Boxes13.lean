import Profile60Boxes12
import Profile60Rows0
import Profile60Rows1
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
def node1170 : Tree := (.bad r97)
theorem valid1170 : node1170.valid ![0,4,2,0,1,5,0] ![5,4,2,0,6,5,3]=true := by decide +kernel
def node1171 : Tree := .branch 5 5 node1169 node1170
theorem valid1171 : node1171.valid ![0,4,2,0,1,0,0] ![5,4,2,0,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1169,valid1170⟩
def node1172 : Tree := (.bad r96)
theorem valid1172 : node1172.valid ![0,4,2,0,1,0,4] ![5,4,2,0,6,5,4]=true := by decide +kernel
def node1173 : Tree := .branch 6 4 node1171 node1172
theorem valid1173 : node1173.valid ![0,4,2,0,1,0,0] ![5,4,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1171,valid1172⟩
def node1174 : Tree := .branch 4 1 node1164 node1173
theorem valid1174 : node1174.valid ![0,4,2,0,0,0,0] ![5,4,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1164,valid1173⟩
def node1175 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.bad r1)) (.bad r95))) (.bad r133)))) (.branch 6 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r718))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r137)) (.bad r596)) (.bad r721))) (.bad r720))) (.bad r595))) (.bad r135)) (.bad r719))) (.bad r96)))
theorem valid1175 : node1175.valid ![0,5,2,0,0,0,0] ![0,5,2,0,5,4,4]=true := by decide +kernel
def node1176 : Tree := (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r717)))) (.branch 1 8 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r717))) (.bad r1066))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1306))) (.branch 1 9 (.branch 6 1 .skip (.bad r717)) (.bad r1307)))) (.bad r1066))) (.bad r1159)))))
theorem valid1176 : node1176.valid ![0,6,2,0,0,0,0] ![0,10,2,0,0,4,3]=true := by decide +kernel
def node1177 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r718))) (.bad r835)))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r11))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r945))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r596))) (.branch 5 1 (.branch 6 1 .skip (.bad r721)) (.bad r932))) (.bad r137)) (.bad r720)))) (.bad r944)) (.bad r135)) (.bad r719)))
theorem valid1177 : node1177.valid ![0,6,2,0,1,0,0] ![0,6,2,0,5,4,3]=true := by decide +kernel
def node1178 : Tree := (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r718)) (.bad r835)))) (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r718)) (.bad r835)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r1408))) (.bad r1309))) (.bad r1308))))) (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r836)) (.bad r1053)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r720)) (.bad r932)))) (.branch 5 1 (.branch 4 5 .skip (.bad r721)) (.bad r945))) (.bad r1054))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1310))) (.branch 6 2 (.branch 1 10 .skip (.bad r1409)) (.bad r836))) (.bad r1053))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 1 9 .skip (.bad r1311))) (.bad r1176))) (.branch 4 4 (.branch 6 1 .skip (.bad r945)) (.bad r1177))) (.bad r1054)) (.bad r1175)))) (.bad r944))) (.bad r1052)) (.bad r1067))
theorem valid1178 : node1178.valid ![0,7,2,0,1,0,0] ![0,10,2,0,5,4,3]=true := by decide +kernel
def node1179 : Tree := .branch 1 7 node1177 node1178
theorem valid1179 : node1179.valid ![0,6,2,0,1,0,0] ![0,10,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1177,valid1178⟩
def node1180 : Tree := .branch 4 1 node1176 node1179
theorem valid1180 : node1180.valid ![0,6,2,0,0,0,0] ![0,10,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1176,valid1179⟩
def node1181 : Tree := (.bad r943)
theorem valid1181 : node1181.valid ![0,6,2,0,0,0,4] ![0,10,2,0,5,4,4]=true := by decide +kernel
def node1182 : Tree := .branch 6 4 node1180 node1181
theorem valid1182 : node1182.valid ![0,6,2,0,0,0,0] ![0,10,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1180,valid1181⟩
def node1183 : Tree := .branch 1 6 node1175 node1182
theorem valid1183 : node1183.valid ![0,5,2,0,0,0,0] ![0,10,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1175,valid1182⟩
def node1184 : Tree := (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.branch 0 2 (.branch 5 1 .skip (.bad r1)) (.bad r2296))) (.bad r95))) (.bad r133))) (.bad r717)))
theorem valid1184 : node1184.valid ![1,5,2,0,0,0,0] ![5,5,2,0,0,4,4]=true := by decide +kernel
def node1185 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r718))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1660))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r720))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r596))) (.bad r721))) (.bad r595)) (.bad r1661))) (.bad r719)))
theorem valid1185 : node1185.valid ![1,5,2,0,1,0,0] ![1,5,2,0,5,3,3]=true := by decide +kernel
def node1186 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r718))) (.bad r835)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1660))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r720)) (.bad r1606)))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r596))) (.bad r721))) (.bad r595)) (.bad r1661))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3348))) (.bad r1660))) (.bad r836))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r720)) (.bad r1606)))) (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r596)) (.bad r3349))) (.bad r721))) (.bad r595)) (.bad r1661)))) (.bad r719)))
theorem valid1186 : node1186.valid ![2,5,2,0,1,0,0] ![5,5,2,0,5,3,3]=true := by decide +kernel
def node1187 : Tree := .branch 0 2 node1185 node1186
theorem valid1187 : node1187.valid ![1,5,2,0,1,0,0] ![5,5,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1185,valid1186⟩
def node1188 : Tree := (.bad r96)
theorem valid1188 : node1188.valid ![1,5,2,0,1,0,4] ![5,5,2,0,5,3,4]=true := by decide +kernel
def node1189 : Tree := .branch 6 4 node1187 node1188
theorem valid1189 : node1189.valid ![1,5,2,0,1,0,0] ![5,5,2,0,5,3,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1187,valid1188⟩
def node1190 : Tree := (.bad r1659)
theorem valid1190 : node1190.valid ![1,5,2,0,1,4,0] ![5,5,2,0,5,4,4]=true := by decide +kernel
def node1191 : Tree := .branch 5 4 node1189 node1190
theorem valid1191 : node1191.valid ![1,5,2,0,1,0,0] ![5,5,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1189,valid1190⟩
def node1192 : Tree := .branch 4 1 node1184 node1191
theorem valid1192 : node1192.valid ![1,5,2,0,0,0,0] ![5,5,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1184,valid1191⟩
def node1193 : Tree := (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r717)))) (.branch 6 2 (.branch 5 3 .skip (.branch 1 8 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r717))) (.branch 6 1 (.branch 5 4 .skip (.branch 1 9 .skip (.bad r1307))) (.bad r1888)))) (.bad r1066)))) (.bad r1746)))
theorem valid1193 : node1193.valid ![1,6,2,0,0,0,0] ![1,10,2,0,0,4,3]=true := by decide +kernel
def node1194 : Tree := (.branch 1 10 (.branch 5 1 (.branch 1 9 .skip (.branch 0 3 .skip .skip)) (.branch 6 3 (.branch 0 3 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r717)))) (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r1888))) (.branch 1 8 (.branch 6 1 .skip (.bad r717)) (.bad r2417)))) (.bad r1066)))) (.branch 1 9 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r717)))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 4 .skip (.bad r2417))) (.bad r2822))) (.bad r1066))) (.branch 1 8 (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3468))) (.bad r3467)) .skip))) .skip)) (.bad r1746))) .skip)
theorem valid1194 : node1194.valid ![2,6,2,0,0,0,0] ![5,10,2,0,0,4,3]=true := by decide +kernel
def node1195 : Tree := .branch 0 2 node1193 node1194
theorem valid1195 : node1195.valid ![1,6,2,0,0,0,0] ![5,10,2,0,0,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1193,valid1194⟩
def node1196 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r718))) (.bad r835)))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r836))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r720)) (.bad r932)))) (.branch 5 1 (.branch 4 5 .skip (.bad r721)) (.bad r945))) (.bad r1661))) (.bad r719)) (.bad r944)))
theorem valid1196 : node1196.valid ![1,6,2,0,1,0,0] ![1,6,2,0,5,3,3]=true := by decide +kernel
def node1197 : Tree := (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r718)) (.bad r835)))) (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1309))) (.branch 1 9 (.branch 6 1 .skip (.bad r835)) (.bad r1941)))) (.bad r1889))))
theorem valid1197 : node1197.valid ![1,7,2,0,1,0,0] ![1,10,2,0,1,3,2]=true := by decide +kernel
def node1198 : Tree := (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r836)) (.bad r1053)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r721))) (.branch 6 1 (.branch 4 5 .skip (.bad r932)) (.bad r945))) (.bad r1054)) (.bad r1816))) (.branch 4 5 (.branch 1 9 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r836)) (.bad r1053)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r945))) (.branch 5 1 (.branch 6 1 .skip (.bad r1176)) (.bad r1177))) (.bad r1054)) (.bad r1175))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1175)) (.bad r1177)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1176)) (.bad r1942))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1411))) (.branch 4 3 (.branch 6 1 .skip (.bad r1409)) (.bad r1985))) (.bad r1410))) (.bad r1310))) (.bad r1890))) (.bad r944))
theorem valid1198 : node1198.valid ![1,7,2,0,2,0,0] ![1,10,2,0,5,3,2]=true := by decide +kernel
def node1199 : Tree := .branch 4 2 node1197 node1198
theorem valid1199 : node1199.valid ![1,7,2,0,1,0,0] ![1,10,2,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1197,valid1198⟩
def node1200 : Tree := (.bad r1067)
theorem valid1200 : node1200.valid ![1,7,2,0,1,0,3] ![1,10,2,0,5,3,3]=true := by decide +kernel
def node1201 : Tree := .branch 6 3 node1199 node1200
theorem valid1201 : node1201.valid ![1,7,2,0,1,0,0] ![1,10,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1199,valid1200⟩
def node1202 : Tree := .branch 1 7 node1196 node1201
theorem valid1202 : node1202.valid ![1,6,2,0,1,0,0] ![1,10,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1196,valid1201⟩
def node1203 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r718))) (.bad r835)))) (.branch 6 3 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r718)) (.bad r835)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r1941))) (.bad r2418))) (.bad r1889)))) (.bad r1067))) (.branch 1 9 (.branch 5 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1067)) (.bad r3469))) (.branch 6 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1889))) (.branch 6 2 (.branch 1 8 .skip (.bad r2418)) (.bad r718))) (.bad r835))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r835)) (.bad r4056))) (.bad r3470))) .skip)) (.bad r134))) .skip))
theorem valid1203 : node1203.valid ![2,6,2,0,1,0,0] ![5,9,2,0,1,3,3]=true := by decide +kernel
def node1204 : Tree := (.branch 1 7 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r836)) (.bad r1660)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r720)) (.bad r932)))) (.branch 5 1 (.branch 4 5 .skip (.bad r721)) (.bad r945))) (.bad r1661))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1310))) (.branch 6 2 (.branch 1 9 .skip (.bad r1942)) (.bad r836))) (.bad r1053))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 1 8 .skip (.bad r1890))) (.bad r1817))) (.branch 4 4 (.branch 6 1 .skip (.bad r945)) (.bad r2371))) (.bad r1054)) (.bad r1816))))
theorem valid1204 : node1204.valid ![2,6,2,0,2,0,0] ![2,9,2,0,5,2,2]=true := by decide +kernel
def node1205 : Tree := (.branch 1 9 (.branch 4 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 8 .skip (.bad r2419)) (.bad r836))) (.bad r1660))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 5 (.branch 5 1 .skip (.bad r836)) (.bad r4057))) (.bad r1660))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 1 7 .skip (.bad r2824))) (.branch 4 4 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2762))) (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 (.branch 4 5 .skip (.bad r932)) (.bad r2371)) (.bad r3471))) (.bad r945))) (.bad r1661)) (.bad r2761))) .skip)
theorem valid1205 : node1205.valid ![3,6,2,0,2,0,0] ![5,9,2,0,5,2,2]=true := by decide +kernel
def node1206 : Tree := .branch 0 3 node1204 node1205
theorem valid1206 : node1206.valid ![2,6,2,0,2,0,0] ![5,9,2,0,5,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1204,valid1205⟩
def node1207 : Tree := (.bad r719)
theorem valid1207 : node1207.valid ![2,6,2,0,2,0,3] ![5,9,2,0,5,2,3]=true := by decide +kernel
def node1208 : Tree := .branch 6 3 node1206 node1207
theorem valid1208 : node1208.valid ![2,6,2,0,2,0,0] ![5,9,2,0,5,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1206,valid1207⟩
def node1209 : Tree := (.bad r944)
theorem valid1209 : node1209.valid ![2,6,2,0,2,3,0] ![5,9,2,0,5,3,3]=true := by decide +kernel
def node1210 : Tree := .branch 5 3 node1208 node1209
theorem valid1210 : node1210.valid ![2,6,2,0,2,0,0] ![5,9,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1208,valid1209⟩
def node1211 : Tree := .branch 4 2 node1203 node1210
theorem valid1211 : node1211.valid ![2,6,2,0,1,0,0] ![5,9,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1203,valid1210⟩
def node1212 : Tree := .skip
theorem valid1212 : node1212.valid ![2,10,2,0,1,0,0] ![5,10,2,0,5,3,3]=true := by decide +kernel
def node1213 : Tree := .branch 1 10 node1211 node1212
theorem valid1213 : node1213.valid ![2,6,2,0,1,0,0] ![5,10,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1211,valid1212⟩
def node1214 : Tree := .branch 0 2 node1202 node1213
theorem valid1214 : node1214.valid ![1,6,2,0,1,0,0] ![5,10,2,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1202,valid1213⟩
def node1215 : Tree := (.bad r1659)
theorem valid1215 : node1215.valid ![1,6,2,0,1,4,0] ![5,10,2,0,5,4,3]=true := by decide +kernel
def node1216 : Tree := .branch 5 4 node1214 node1215
theorem valid1216 : node1216.valid ![1,6,2,0,1,0,0] ![5,10,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1214,valid1215⟩
def node1217 : Tree := .branch 4 1 node1195 node1216
theorem valid1217 : node1217.valid ![1,6,2,0,0,0,0] ![5,10,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1195,valid1216⟩
def node1218 : Tree := (.bad r943)
theorem valid1218 : node1218.valid ![1,6,2,0,0,0,4] ![5,10,2,0,5,4,4]=true := by decide +kernel
def node1219 : Tree := .branch 6 4 node1217 node1218
theorem valid1219 : node1219.valid ![1,6,2,0,0,0,0] ![5,10,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1217,valid1218⟩
def node1220 : Tree := .branch 1 6 node1192 node1219
theorem valid1220 : node1220.valid ![1,5,2,0,0,0,0] ![5,10,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1192,valid1219⟩
def node1221 : Tree := .branch 0 1 node1183 node1220
theorem valid1221 : node1221.valid ![0,5,2,0,0,0,0] ![5,10,2,0,5,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1183,valid1220⟩
def node1222 : Tree := (.bad r837)
theorem valid1222 : node1222.valid ![0,5,2,0,6,0,0] ![5,10,2,0,6,4,4]=true := by decide +kernel
def node1223 : Tree := .branch 4 6 node1221 node1222
theorem valid1223 : node1223.valid ![0,5,2,0,0,0,0] ![5,10,2,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1221,valid1222⟩
def node1224 : Tree := (.bad r834)
theorem valid1224 : node1224.valid ![0,5,2,0,0,5,0] ![5,10,2,0,6,5,4]=true := by decide +kernel
def node1225 : Tree := .branch 5 5 node1223 node1224
theorem valid1225 : node1225.valid ![0,5,2,0,0,0,0] ![5,10,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1223,valid1224⟩
def node1226 : Tree := .branch 1 5 node1174 node1225
theorem valid1226 : node1226.valid ![0,4,2,0,0,0,0] ![5,10,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1174,valid1225⟩
def node1227 : Tree := .branch 1 4 node1163 node1226
theorem valid1227 : node1227.valid ![0,3,2,0,0,0,0] ![5,10,2,0,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1163,valid1226⟩
def node1228 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r598))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r105)) (.bad r480))) (.bad r599))) (.bad r104))) (.bad r597)))
theorem valid1228 : node1228.valid ![0,3,2,1,0,0,0] ![0,3,2,1,5,4,3]=true := by decide +kernel
def node1229 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102))))
theorem valid1229 : node1229.valid ![1,3,2,1,0,0,0] ![5,3,2,1,0,4,3]=true := by decide +kernel
def node1230 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r598))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r143))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r144))) (.bad r105)) (.bad r599))) (.bad r104))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r141)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r598))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r480)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r2166))) (.bad r599))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r598)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r480)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r2166))) (.bad r599)))) (.bad r104)) (.bad r2165)))) (.bad r597))
theorem valid1230 : node1230.valid ![1,3,2,1,1,0,0] ![5,3,2,1,5,4,3]=true := by decide +kernel
def node1231 : Tree := .branch 4 1 node1229 node1230
theorem valid1231 : node1231.valid ![1,3,2,1,0,0,0] ![5,3,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1229,valid1230⟩
def node1232 : Tree := .branch 0 1 node1228 node1231
theorem valid1232 : node1232.valid ![0,3,2,1,0,0,0] ![5,3,2,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1228,valid1231⟩
def node1233 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r482)) (.bad r603))) (.bad r111)) (.bad r481))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1233 : node1233.valid ![0,3,2,2,0,0,0] ![0,3,2,2,5,4,3]=true := by decide +kernel
def node1234 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r145))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r111)) (.bad r148)) (.bad r482))) (.bad r481))) (.bad r147))) (.bad r109)) (.bad r146)))
theorem valid1234 : node1234.valid ![1,3,2,2,0,0,0] ![1,3,2,2,4,4,3]=true := by decide +kernel
def node1235 : Tree := (.branch 5 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r601)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2168))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r481))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r482))) (.bad r147)) (.bad r2169))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r602))) (.bad r2168))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r481)) (.bad r603)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148)) (.bad r3106))) (.bad r482))) (.bad r147)) (.bad r2169)))) (.bad r146))) (.bad r2167))
theorem valid1235 : node1235.valid ![2,3,2,2,0,0,0] ![5,3,2,2,4,4,3]=true := by decide +kernel
def node1236 : Tree := .branch 0 2 node1234 node1235
theorem valid1236 : node1236.valid ![1,3,2,2,0,0,0] ![5,3,2,2,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1234,valid1235⟩
def node1237 : Tree := (.bad r1557)
theorem valid1237 : node1237.valid ![1,3,2,2,5,0,0] ![5,3,2,2,5,4,3]=true := by decide +kernel
def node1238 : Tree := .branch 4 5 node1236 node1237
theorem valid1238 : node1238.valid ![1,3,2,2,0,0,0] ![5,3,2,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1236,valid1237⟩
def node1239 : Tree := .branch 0 1 node1233 node1238
theorem valid1239 : node1239.valid ![0,3,2,2,0,0,0] ![5,3,2,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1233,valid1238⟩
def node1240 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r114))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r153))) (.bad r606))) (.bad r152)) (.bad r605))) (.bad r483))) (.branch 5 3 (.branch 4 4 (.branch 3 5 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r485))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r155)) (.bad r371)))) (.branch 5 1 (.branch 4 3 .skip (.bad r156)) (.bad r608))) (.bad r486))) (.branch 6 2 (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r373))) (.branch 4 2 (.branch 6 1 .skip (.bad r158)) (.bad r488))) (.bad r372))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 6 1 (.branch 3 7 .skip (.branch 3 8 (.branch 5 1 .skip (.bad r165)) (.bad r594))) (.bad r490))) (.bad r489)) (.bad r610))) (.bad r609))) (.bad r487)) (.bad r607)))
theorem valid1240 : node1240.valid ![0,3,2,3,0,0,0] ![0,3,2,8,4,3,2]=true := by decide +kernel
def node1241 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r606)) (.bad r1558))) (.bad r152)) (.bad r605))) (.bad r483))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r113)) (.bad r2170)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r116))) (.branch 4 3 (.branch 6 1 .skip (.bad r484)) (.bad r1558))) (.bad r152)) (.bad r605))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3109))) (.bad r606))) (.branch 4 3 (.branch 6 1 .skip (.bad r484)) (.bad r1558))) (.bad r152)) (.bad r605)))) (.bad r483))))
theorem valid1241 : node1241.valid ![1,3,2,3,0,0,0] ![5,3,2,3,4,3,2]=true := by decide +kernel
def node1242 : Tree := (.branch 3 5 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r371))) (.bad r1560))) (.bad r486)) (.bad r1559))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r372)) (.bad r488)))) (.branch 5 1 (.branch 4 2 .skip (.bad r373)) (.bad r1561))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 8 .skip (.branch 6 1 .skip (.bad r166))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r594)) (.bad r490)) (.bad r1519))) (.bad r489)) (.bad r610))) (.bad r1518)) (.bad r609)))
theorem valid1242 : node1242.valid ![1,3,2,4,0,0,0] ![1,3,2,8,3,2,2]=true := by decide +kernel
def node1243 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r371))) (.bad r1560))) (.bad r486)) (.bad r1559))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r485)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1560))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r371)) (.bad r3110))) (.bad r608))) (.bad r486)) (.bad r1559))))
theorem valid1243 : node1243.valid ![2,3,2,4,0,0,0] ![5,3,2,4,3,2,2]=true := by decide +kernel
def node1244 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r372)) (.bad r488)))) (.branch 5 1 (.branch 4 2 .skip (.bad r373)) (.bad r1561))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1520))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r594)) (.bad r490)) (.bad r1519))) (.bad r489)) (.bad r610))) (.branch 3 6 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r372)) (.bad r3112))) (.bad r488))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r373)) (.bad r3113))) (.bad r1561))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 7 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 8 .skip (.bad r3116))) (.bad r1520))) (.branch 3 7 (.branch 6 1 .skip (.bad r374)) (.bad r611))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r490)) (.bad r1519)) (.bad r2638))) (.bad r489)) (.bad r610)))) (.bad r1518)) (.bad r609))
theorem valid1244 : node1244.valid ![2,3,2,5,0,0,0] ![5,3,2,8,3,2,2]=true := by decide +kernel
def node1245 : Tree := .branch 3 5 node1243 node1244
theorem valid1245 : node1245.valid ![2,3,2,4,0,0,0] ![5,3,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1243,valid1244⟩
def node1246 : Tree := .branch 0 2 node1242 node1245
theorem valid1246 : node1246.valid ![1,3,2,4,0,0,0] ![5,3,2,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1242,valid1245⟩
def node1247 : Tree := (.bad r487)
theorem valid1247 : node1247.valid ![1,3,2,4,4,0,0] ![5,3,2,8,4,2,2]=true := by decide +kernel
def node1248 : Tree := .branch 4 4 node1246 node1247
theorem valid1248 : node1248.valid ![1,3,2,4,0,0,0] ![5,3,2,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1246,valid1247⟩
def node1249 : Tree := (.bad r607)
theorem valid1249 : node1249.valid ![1,3,2,4,0,3,0] ![5,3,2,8,4,3,2]=true := by decide +kernel
def node1250 : Tree := .branch 5 3 node1248 node1249
theorem valid1250 : node1250.valid ![1,3,2,4,0,0,0] ![5,3,2,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1248,valid1249⟩
def node1251 : Tree := .branch 3 4 node1241 node1250
theorem valid1251 : node1251.valid ![1,3,2,3,0,0,0] ![5,3,2,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1241,valid1250⟩
def node1252 : Tree := .branch 0 1 node1240 node1251
theorem valid1252 : node1252.valid ![0,3,2,3,0,0,0] ![5,3,2,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1240,valid1251⟩
def node1253 : Tree := (.bad r370)
theorem valid1253 : node1253.valid ![0,3,2,3,5,0,0] ![5,3,2,8,5,3,2]=true := by decide +kernel
def node1254 : Tree := .branch 4 5 node1252 node1253
theorem valid1254 : node1254.valid ![0,3,2,3,0,0,0] ![5,3,2,8,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1252,valid1253⟩
def node1255 : Tree := (.bad r150)
theorem valid1255 : node1255.valid ![0,3,2,3,0,4,0] ![5,3,2,8,5,4,2]=true := by decide +kernel
def node1256 : Tree := .branch 5 4 node1254 node1255
theorem valid1256 : node1256.valid ![0,3,2,3,0,0,0] ![5,3,2,8,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1254,valid1255⟩
def node1257 : Tree := (.bad r604)
theorem valid1257 : node1257.valid ![0,3,2,3,0,0,3] ![5,3,2,8,5,4,3]=true := by decide +kernel
def node1258 : Tree := .branch 6 3 node1256 node1257
theorem valid1258 : node1258.valid ![0,3,2,3,0,0,0] ![5,3,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1256,valid1257⟩
def node1259 : Tree := .branch 3 3 node1239 node1258
theorem valid1259 : node1259.valid ![0,3,2,2,0,0,0] ![5,3,2,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1239,valid1258⟩

end
end Profile60

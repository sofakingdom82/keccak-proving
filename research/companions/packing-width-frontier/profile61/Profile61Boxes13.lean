import Profile61Boxes12
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows25
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1170 : Tree := .branch 3 11 node1168 node1169
theorem valid1170 : node1170.valid ![1,3,0,6,0,0,0,0] ![5,3,0,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1168,valid1169⟩
def node1171 : Tree := .branch 0 1 node1163 node1170
theorem valid1171 : node1171.valid ![0,3,0,6,0,0,0,0] ![5,3,0,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1163,valid1170⟩
def node1172 : Tree := (.bad r696)
theorem valid1172 : node1172.valid ![0,3,0,6,4,0,0,0] ![5,3,0,11,4,2,2,1]=true := by decide +kernel
def node1173 : Tree := .branch 4 4 node1171 node1172
theorem valid1173 : node1173.valid ![0,3,0,6,0,0,0,0] ![5,3,0,11,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1171,valid1172⟩
def node1174 : Tree := (.bad r871)
theorem valid1174 : node1174.valid ![0,3,0,6,0,3,0,0] ![5,3,0,11,4,3,2,1]=true := by decide +kernel
def node1175 : Tree := .branch 5 3 node1173 node1174
theorem valid1175 : node1175.valid ![0,3,0,6,0,0,0,0] ![5,3,0,11,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1173,valid1174⟩
def node1176 : Tree := (.bad r1061)
theorem valid1176 : node1176.valid ![0,3,0,6,0,0,0,2] ![5,3,0,11,4,3,2,2]=true := by decide +kernel
def node1177 : Tree := .branch 7 2 node1175 node1176
theorem valid1177 : node1177.valid ![0,3,0,6,0,0,0,0] ![5,3,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1175,valid1176⟩
def node1178 : Tree := .branch 3 6 node1162 node1177
theorem valid1178 : node1178.valid ![0,3,0,5,0,0,0,0] ![5,3,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1162,valid1177⟩
def node1179 : Tree := (.bad r162)
theorem valid1179 : node1179.valid ![0,3,0,5,0,0,3,0] ![5,3,0,11,4,3,3,2]=true := by decide +kernel
def node1180 : Tree := .branch 6 3 node1178 node1179
theorem valid1180 : node1180.valid ![0,3,0,5,0,0,0,0] ![5,3,0,11,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1178,valid1179⟩
def node1181 : Tree := .branch 3 5 node1153 node1180
theorem valid1181 : node1181.valid ![0,3,0,4,0,0,0,0] ![5,3,0,11,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1153,valid1180⟩
def node1182 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1264))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r1265))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r868)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1055)) (.bad r1268))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r1267))) (.bad r153)) (.bad r1054))) (.bad r149)) (.bad r1266)))
theorem valid1182 : node1182.valid ![0,4,0,4,0,0,0,0] ![0,4,0,4,4,3,3,2]=true := by decide +kernel
def node1183 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1264))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r1265))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r2835))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r868)) (.bad r1055)) (.bad r1267))) (.bad r153)) (.bad r1054)) (.bad r2834))) (.bad r149)) (.bad r1266)))
theorem valid1183 : node1183.valid ![1,4,0,4,0,0,0,0] ![1,4,0,4,4,3,3,2]=true := by decide +kernel
def node1184 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1264))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r3901))) (.bad r1265))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r3901))) (.bad r1265))))
theorem valid1184 : node1184.valid ![2,4,0,4,0,0,0,0] ![5,4,0,4,0,3,2,2]=true := by decide +kernel
def node1185 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r2835))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r868)) (.bad r1055)) (.bad r1267))) (.bad r1054)) (.bad r2834))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150)) (.bad r5584))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1268))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r2835))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r868)) (.bad r5585))) (.bad r1055)) (.bad r1267))) (.bad r1054)) (.bad r2834)))) (.bad r1266)) (.bad r3902))
theorem valid1185 : node1185.valid ![2,4,0,4,1,0,0,0] ![5,4,0,4,4,3,2,2]=true := by decide +kernel
def node1186 : Tree := .branch 4 1 node1184 node1185
theorem valid1186 : node1186.valid ![2,4,0,4,0,0,0,0] ![5,4,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1184,valid1185⟩
def node1187 : Tree := (.bad r3900)
theorem valid1187 : node1187.valid ![2,4,0,4,0,0,3,0] ![5,4,0,4,4,3,3,2]=true := by decide +kernel
def node1188 : Tree := .branch 6 3 node1186 node1187
theorem valid1188 : node1188.valid ![2,4,0,4,0,0,0,0] ![5,4,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1186,valid1187⟩
def node1189 : Tree := .branch 0 2 node1183 node1188
theorem valid1189 : node1189.valid ![1,4,0,4,0,0,0,0] ![5,4,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1183,valid1188⟩
def node1190 : Tree := .branch 0 1 node1182 node1189
theorem valid1190 : node1190.valid ![0,4,0,4,0,0,0,0] ![5,4,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1182,valid1189⟩
def node1191 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1264))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r1481))) (.bad r1265))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1483))) (.branch 4 3 (.branch 5 1 .skip (.bad r1055)) (.bad r1268))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r1267))) (.bad r1054))) (.bad r1266)) (.bad r1482)))
theorem valid1191 : node1191.valid ![0,5,0,4,0,0,0,0] ![0,5,0,4,4,3,2,2]=true := by decide +kernel
def node1192 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1682))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r1481))) (.bad r1265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1053))) (.bad r1684))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1268))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r1686))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1055)) (.bad r1267)) (.bad r1483))) (.bad r1685))) (.bad r1266)) (.bad r1482)) (.bad r1683)))
theorem valid1192 : node1192.valid ![0,6,0,4,0,0,0,0] ![0,6,0,4,4,3,2,2]=true := by decide +kernel
def node1193 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1903))) (.branch 5 2 (.branch 7 1 .skip (.bad r1481)) (.bad r1682))) (.bad r1265)) (.bad r1902))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r1483)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1268)) (.bad r1684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1053)) (.bad r1267))) (.bad r1686)) (.bad r1904))) (.bad r1266)) (.bad r1482)) (.bad r1683)))
theorem valid1193 : node1193.valid ![0,7,0,4,0,0,0,0] ![0,7,0,4,3,3,2,2]=true := by decide +kernel
def node1194 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1481))) (.branch 6 1 (.branch 7 1 .skip (.bad r1903)) (.bad r1682))) (.bad r1265)) (.bad r1902))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1902)) (.bad r1682)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1903)) (.bad r2309))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2487))) (.branch 5 1 (.branch 7 1 .skip (.bad r2309)) (.bad r2488))) (.bad r2486))) (.bad r2308))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2311))) (.bad r2092))) (.branch 4 2 (.branch 7 1 .skip (.bad r1904)) (.bad r2093))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1483)) (.bad r2310))) (.bad r1684)) (.bad r2090))) (.bad r1482)) (.bad r1683)) (.bad r2091))) (.bad r2089))
theorem valid1194 : node1194.valid ![0,8,0,4,0,0,0,0] ![0,10,0,4,3,3,2,2]=true := by decide +kernel
def node1195 : Tree := .branch 1 8 node1193 node1194
theorem valid1195 : node1195.valid ![0,7,0,4,0,0,0,0] ![0,10,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1193,valid1194⟩
def node1196 : Tree := (.bad r1905)
theorem valid1196 : node1196.valid ![0,7,0,4,4,0,0,0] ![0,10,0,4,4,3,2,2]=true := by decide +kernel
def node1197 : Tree := .branch 4 4 node1195 node1196
theorem valid1197 : node1197.valid ![0,7,0,4,0,0,0,0] ![0,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1195,valid1196⟩
def node1198 : Tree := .branch 1 7 node1192 node1197
theorem valid1198 : node1198.valid ![0,6,0,4,0,0,0,0] ![0,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1192,valid1197⟩
def node1199 : Tree := .branch 1 6 node1191 node1198
theorem valid1199 : node1199.valid ![0,5,0,4,0,0,0,0] ![0,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1191,valid1198⟩
def node1200 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r2923))) (.bad r1265)) (.bad r2922))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r2924))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1268))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r2835))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1055)) (.bad r1267)) (.bad r1483))) (.bad r1054)) (.bad r2834))) (.bad r1266)) (.bad r1482)))
theorem valid1200 : node1200.valid ![1,5,0,4,0,0,0,0] ![1,5,0,4,4,3,2,2]=true := by decide +kernel
def node1201 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r2923))) (.bad r1265)) (.bad r2922))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2923))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r148)) (.bad r5790))) (.bad r1481))) (.bad r1265)) (.bad r2922))))
theorem valid1201 : node1201.valid ![2,5,0,4,0,0,0,0] ![5,5,0,4,0,3,2,2]=true := by decide +kernel
def node1202 : Tree := (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r2924))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1268))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r2835))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1055)) (.bad r1267)) (.bad r1483))) (.bad r1054)) (.bad r2834)))
theorem valid1202 : node1202.valid ![2,5,0,4,1,0,0,0] ![2,5,0,4,4,2,2,1]=true := by decide +kernel
def node1203 : Tree := (.branch 4 4 (.branch 7 1 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r1053)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1267))) (.branch 5 1 (.branch 6 1 .skip (.bad r2835)) (.bad r1483))) (.bad r1054)) (.bad r2834))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2834)) (.bad r1483)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2835)) (.bad r5794))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1483))) (.bad r6979))) (.bad r6978))) (.bad r5792))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r1055)) (.bad r5793))) (.bad r1268)) (.bad r2924))) (.bad r4767))
theorem valid1203 : node1203.valid ![3,5,0,4,1,0,0,0] ![5,5,0,4,4,2,2,1]=true := by decide +kernel
def node1204 : Tree := .branch 0 3 node1202 node1203
theorem valid1204 : node1204.valid ![2,5,0,4,1,0,0,0] ![5,5,0,4,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1202,valid1203⟩
def node1205 : Tree := (.bad r1266)
theorem valid1205 : node1205.valid ![2,5,0,4,1,3,0,0] ![5,5,0,4,4,3,2,1]=true := by decide +kernel
def node1206 : Tree := .branch 5 3 node1204 node1205
theorem valid1206 : node1206.valid ![2,5,0,4,1,0,0,0] ![5,5,0,4,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1204,valid1205⟩
def node1207 : Tree := (.bad r1482)
theorem valid1207 : node1207.valid ![2,5,0,4,1,0,0,2] ![5,5,0,4,4,3,2,2]=true := by decide +kernel
def node1208 : Tree := .branch 7 2 node1206 node1207
theorem valid1208 : node1208.valid ![2,5,0,4,1,0,0,0] ![5,5,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1206,valid1207⟩
def node1209 : Tree := .branch 4 1 node1201 node1208
theorem valid1209 : node1209.valid ![2,5,0,4,0,0,0,0] ![5,5,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1201,valid1208⟩
def node1210 : Tree := .branch 0 2 node1200 node1209
theorem valid1210 : node1210.valid ![1,5,0,4,0,0,0,0] ![5,5,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1200,valid1209⟩
def node1211 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r147))) (.branch 5 2 (.branch 7 1 .skip (.bad r1481)) (.bad r1682))) (.bad r1265)) (.bad r2922))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r1483)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1268)) (.bad r1684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1053)) (.bad r1267))) (.bad r1686)) (.bad r2924))) (.bad r1266)) (.bad r1482)) (.bad r1683)))
theorem valid1211 : node1211.valid ![1,6,0,4,0,0,0,0] ![1,6,0,4,3,3,2,2]=true := by decide +kernel
def node1212 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1481))) (.branch 6 1 (.branch 7 1 .skip (.bad r1903)) (.bad r1682))) (.bad r1265)) (.bad r1902))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r1483)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1684)) (.bad r3196))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1686)) (.bad r1904)) (.bad r3195))) (.bad r1482)) (.bad r1683)))
theorem valid1212 : node1212.valid ![1,7,0,4,0,0,0,0] ![1,7,0,4,3,2,2,2]=true := by decide +kernel
def node1213 : Tree := (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2486))) (.branch 6 2 (.branch 1 10 .skip (.bad r2488)) (.bad r1902))) (.bad r1682))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2309))) (.branch 1 9 (.branch 6 1 .skip (.bad r1481)) (.bad r3411))) (.bad r1264)) (.bad r1903))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r2311))) (.branch 4 2 (.branch 1 10 .skip (.bad r2489)) (.bad r2092))) (.branch 4 2 (.branch 7 1 .skip (.bad r1904)) (.bad r2093))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1684)) (.bad r2090)) (.bad r3316))) (.bad r1683)) (.bad r2091))) (.bad r3315))
theorem valid1213 : node1213.valid ![1,8,0,4,0,0,0,0] ![1,10,0,4,3,2,2,2]=true := by decide +kernel
def node1214 : Tree := .branch 1 8 node1212 node1213
theorem valid1214 : node1214.valid ![1,7,0,4,0,0,0,0] ![1,10,0,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1212,valid1213⟩
def node1215 : Tree := (.bad r3194)
theorem valid1215 : node1215.valid ![1,7,0,4,0,3,0,0] ![1,10,0,4,3,3,2,2]=true := by decide +kernel
def node1216 : Tree := .branch 5 3 node1214 node1215
theorem valid1216 : node1216.valid ![1,7,0,4,0,0,0,0] ![1,10,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1214,valid1215⟩
def node1217 : Tree := .branch 1 7 node1211 node1216
theorem valid1217 : node1217.valid ![1,6,0,4,0,0,0,0] ![1,10,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1211,valid1216⟩
def node1218 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2923))) (.branch 5 2 (.branch 7 1 .skip (.bad r1481)) (.bad r1682))) (.bad r1265)) (.bad r2922))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r1483)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1268)) (.bad r1684))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1053)) (.bad r1267))) (.bad r1686)) (.bad r2924))) (.bad r1266)) (.bad r1482)) (.bad r1683)))
theorem valid1218 : node1218.valid ![2,6,0,4,0,0,0,0] ![2,6,0,4,3,3,2,2]=true := by decide +kernel
def node1219 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1481))) (.branch 6 1 (.branch 7 1 .skip (.bad r1903)) (.bad r1682))) (.bad r1265)) (.bad r1902))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1902)) (.bad r1682)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1903)) (.bad r4220))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r3411))) (.branch 5 1 (.branch 7 1 .skip (.bad r2309)) (.bad r4300))) (.bad r3410))) (.bad r3315))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r2311))) (.bad r3196))) (.branch 4 2 (.branch 7 1 .skip (.bad r1904)) (.bad r4151))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r1483)) (.bad r3316))) (.bad r1684)) (.bad r3195))) (.bad r1482)) (.bad r1683)) (.bad r4150))) (.bad r3194))
theorem valid1219 : node1219.valid ![2,7,0,4,0,0,0,0] ![2,9,0,4,3,3,2,2]=true := by decide +kernel
def node1220 : Tree := .branch 1 7 node1218 node1219
theorem valid1220 : node1220.valid ![2,6,0,4,0,0,0,0] ![2,9,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1218,valid1219⟩
def node1221 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r1264)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1481))) (.branch 6 1 (.branch 7 1 .skip (.bad r2923)) (.bad r1682))) (.bad r1265)) (.bad r2922))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1902)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1264)) (.bad r1481))) (.bad r1903))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1903))) (.branch 7 1 (.branch 5 2 .skip (.bad r1682)) (.bad r4220))) (.bad r5040))) (.bad r4940)))
theorem valid1221 : node1221.valid ![3,6,0,4,0,0,0,0] ![3,8,0,4,0,2,2,2]=true := by decide +kernel
def node1222 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2922)) (.bad r1682)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1264)) (.bad r1481))) (.bad r2923))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1682))) (.bad r6194))) (.bad r6193))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2922)) (.bad r1682)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2923)) (.bad r7074))) .skip)) (.bad r6010)) .skip)
theorem valid1222 : node1222.valid ![4,6,0,4,0,0,0,0] ![5,8,0,4,0,2,2,2]=true := by decide +kernel
def node1223 : Tree := .branch 0 4 node1221 node1222
theorem valid1223 : node1223.valid ![3,6,0,4,0,0,0,0] ![5,8,0,4,0,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1221,valid1222⟩
def node1224 : Tree := (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r1483)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 3 .skip (.bad r4221))) (.bad r4941))) (.bad r4150))) (.branch 1 8 (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6013))) (.bad r6011)) .skip)) (.branch 4 2 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1684)) (.bad r4844))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r1686)) (.bad r4151)) (.bad r6012))) (.bad r2924)) (.bad r4843))) (.bad r1482)) (.bad r1683))
theorem valid1224 : node1224.valid ![3,6,0,4,1,0,0,0] ![5,8,0,4,3,2,2,2]=true := by decide +kernel
def node1225 : Tree := .branch 4 1 node1223 node1224
theorem valid1225 : node1225.valid ![3,6,0,4,0,0,0,0] ![5,8,0,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1223,valid1224⟩
def node1226 : Tree := (.bad r4842)
theorem valid1226 : node1226.valid ![3,6,0,4,0,3,0,0] ![5,8,0,4,3,3,2,2]=true := by decide +kernel
def node1227 : Tree := .branch 5 3 node1225 node1226
theorem valid1227 : node1227.valid ![3,6,0,4,0,0,0,0] ![5,8,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1225,valid1226⟩
def node1228 : Tree := .skip
theorem valid1228 : node1228.valid ![3,9,0,4,0,0,0,0] ![5,9,0,4,3,3,2,2]=true := by decide +kernel
def node1229 : Tree := .branch 1 9 node1227 node1228
theorem valid1229 : node1229.valid ![3,6,0,4,0,0,0,0] ![5,9,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1227,valid1228⟩
def node1230 : Tree := .branch 0 3 node1220 node1229
theorem valid1230 : node1230.valid ![2,6,0,4,0,0,0,0] ![5,9,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1220,valid1229⟩
def node1231 : Tree := .skip
theorem valid1231 : node1231.valid ![2,10,0,4,0,0,0,0] ![5,10,0,4,3,3,2,2]=true := by decide +kernel
def node1232 : Tree := .branch 1 10 node1230 node1231
theorem valid1232 : node1232.valid ![2,6,0,4,0,0,0,0] ![5,10,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1230,valid1231⟩
def node1233 : Tree := .branch 0 2 node1217 node1232
theorem valid1233 : node1233.valid ![1,6,0,4,0,0,0,0] ![5,10,0,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1217,valid1232⟩
def node1234 : Tree := (.bad r3071)
theorem valid1234 : node1234.valid ![1,6,0,4,4,0,0,0] ![5,10,0,4,4,3,2,2]=true := by decide +kernel
def node1235 : Tree := .branch 4 4 node1233 node1234
theorem valid1235 : node1235.valid ![1,6,0,4,0,0,0,0] ![5,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1233,valid1234⟩
def node1236 : Tree := .branch 1 6 node1210 node1235
theorem valid1236 : node1236.valid ![1,5,0,4,0,0,0,0] ![5,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1210,valid1235⟩
def node1237 : Tree := .branch 0 1 node1199 node1236
theorem valid1237 : node1237.valid ![0,5,0,4,0,0,0,0] ![5,10,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1199,valid1236⟩
def node1238 : Tree := (.bad r1480)
theorem valid1238 : node1238.valid ![0,5,0,4,0,0,3,0] ![5,10,0,4,4,3,3,2]=true := by decide +kernel
def node1239 : Tree := .branch 6 3 node1237 node1238
theorem valid1239 : node1239.valid ![0,5,0,4,0,0,0,0] ![5,10,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1237,valid1238⟩
def node1240 : Tree := .branch 1 5 node1190 node1239
theorem valid1240 : node1240.valid ![0,4,0,4,0,0,0,0] ![5,10,0,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1190,valid1239⟩
def node1241 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1058)) (.bad r1269))) (.bad r163)) (.bad r1057))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r167))) (.bad r1271))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r172))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r870))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r170)) (.bad r171)) (.bad r1060))) (.bad r869))) (.bad r168)) (.bad r166)) (.bad r1270)))
theorem valid1241 : node1241.valid ![0,4,0,5,0,0,0,0] ![0,4,0,5,4,3,2,2]=true := by decide +kernel
def node1242 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r1058))) (.bad r1057))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r869)) (.bad r1060)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1271)) (.bad r2838))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r870)) (.bad r1059)) (.bad r2837))) (.bad r166)) (.bad r1270)))
theorem valid1242 : node1242.valid ![1,4,0,5,0,0,0,0] ![1,4,0,5,3,2,2,2]=true := by decide +kernel
def node1243 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r1058))) (.bad r1057))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r869)) (.bad r1060)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1271)) (.bad r2838))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r870)) (.bad r1059)) (.bad r2837))) (.bad r166)) (.bad r1270)))
theorem valid1243 : node1243.valid ![2,4,0,5,0,0,0,0] ![2,4,0,5,3,2,2,2]=true := by decide +kernel
def node1244 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r164))) (.branch 6 1 (.branch 7 1 .skip (.bad r1058)) (.bad r1269))) (.bad r163)) (.bad r1057))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r1058))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1057)) (.bad r1269)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1058)) (.bad r6844)))) (.bad r5587))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r869)) (.bad r5588))) (.bad r1060))) (.branch 4 2 (.branch 5 1 .skip (.bad r1271)) (.bad r2838))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r870)) (.bad r5589))) (.bad r1059)) (.bad r2837))) (.bad r166)) (.bad r1270)))
theorem valid1244 : node1244.valid ![3,4,0,5,0,0,0,0] ![5,4,0,5,3,2,2,2]=true := by decide +kernel
def node1245 : Tree := .branch 0 3 node1243 node1244
theorem valid1245 : node1245.valid ![2,4,0,5,0,0,0,0] ![5,4,0,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1243,valid1244⟩
def node1246 : Tree := .branch 0 2 node1242 node1245
theorem valid1246 : node1246.valid ![1,4,0,5,0,0,0,0] ![5,4,0,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1242,valid1245⟩
def node1247 : Tree := (.bad r2763)
theorem valid1247 : node1247.valid ![1,4,0,5,4,0,0,0] ![5,4,0,5,4,2,2,2]=true := by decide +kernel
def node1248 : Tree := .branch 4 4 node1246 node1247
theorem valid1248 : node1248.valid ![1,4,0,5,0,0,0,0] ![5,4,0,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1246,valid1247⟩
def node1249 : Tree := (.bad r2836)
theorem valid1249 : node1249.valid ![1,4,0,5,0,3,0,0] ![5,4,0,5,4,3,2,2]=true := by decide +kernel
def node1250 : Tree := .branch 5 3 node1248 node1249
theorem valid1250 : node1250.valid ![1,4,0,5,0,0,0,0] ![5,4,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1248,valid1249⟩
def node1251 : Tree := .branch 0 1 node1241 node1250
theorem valid1251 : node1251.valid ![0,4,0,5,0,0,0,0] ![5,4,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1241,valid1250⟩
def node1252 : Tree := (.branch 3 7 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r179)) (.bad r872)) (.bad r1063))) (.bad r1062))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r176)) (.bad r180))) (.bad r873)) (.bad r1272))) (.branch 6 2 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r1274))) (.branch 4 1 (.branch 5 1 .skip (.bad r875)) (.bad r1065))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r1064))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 3 9 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 .skip (.bad r193))) (.branch 5 1 (.branch 7 1 .skip (.bad r195)) (.bad r877))) (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 3 11 .skip (.row 8)) (.bad r700)) (.bad r1277)) (.bad r1066))) (.bad r698)) (.bad r1276)) (.bad r1275))) (.bad r874)))
theorem valid1252 : node1252.valid ![0,4,0,6,0,0,0,0] ![0,4,0,11,2,2,2,1]=true := by decide +kernel
def node1253 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r1062))) (.branch 5 1 (.branch 4 2 .skip (.bad r873)) (.bad r2840))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r872))) (.bad r1063)) (.bad r1272))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1065))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r2766))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064)) (.bad r1274))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 9 .skip (.bad r1277))) (.branch 3 9 (.branch 5 1 .skip (.bad r877)) (.bad r1066))) (.bad r1276)) (.bad r2767)) (.bad r1275))) (.bad r2765)))
theorem valid1253 : node1253.valid ![1,4,0,6,0,0,0,0] ![1,4,0,10,2,2,1,1]=true := by decide +kernel
def node1254 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1062)) (.bad r2764)))) (.branch 5 1 (.branch 4 2 .skip (.bad r873)) (.bad r2840))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r872))) (.bad r1063)) (.bad r1272))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r1276)) (.bad r1066)))) (.branch 3 8 (.branch 4 1 .skip (.bad r1065)) (.bad r2767))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r2766)) (.bad r1275))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r1277)) (.bad r875)) (.bad r1064)) (.bad r1274))) (.bad r2765)))
theorem valid1254 : node1254.valid ![2,4,0,6,0,0,0,0] ![2,4,0,9,2,2,1,1]=true := by decide +kernel
def node1255 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1062)) (.bad r2764)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r873)) (.bad r5593))) (.bad r2840))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r872)) (.bad r5591))) (.bad r1063)) (.bad r1272))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r2767))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r1275))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r875)) (.bad r1064)) (.bad r4700))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 0 4 (.branch 3 9 .skip (.bad r1066)) (.bad r5596))) (.bad r1065)) (.bad r2766)) (.bad r1274))) (.bad r2765)) (.bad r4699)))
theorem valid1255 : node1255.valid ![3,4,0,6,0,0,0,0] ![5,4,0,9,2,2,1,1]=true := by decide +kernel
def node1256 : Tree := .branch 0 3 node1254 node1255
theorem valid1256 : node1256.valid ![2,4,0,6,0,0,0,0] ![5,4,0,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1254,valid1255⟩
def node1257 : Tree := (.bad r3903)
theorem valid1257 : node1257.valid ![2,4,0,10,0,0,0,0] ![5,4,0,10,2,2,1,1]=true := by decide +kernel
def node1258 : Tree := .branch 3 10 node1256 node1257
theorem valid1258 : node1258.valid ![2,4,0,6,0,0,0,0] ![5,4,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1256,valid1257⟩
def node1259 : Tree := .branch 0 2 node1253 node1258
theorem valid1259 : node1259.valid ![1,4,0,6,0,0,0,0] ![5,4,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1253,valid1258⟩

end
end Profile61

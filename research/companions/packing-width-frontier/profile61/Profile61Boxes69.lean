import Profile61Boxes68
import Profile61Rows17
import Profile61Rows18
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node6210 : Tree := (.bad r809)
theorem valid6210 : node6210.valid ![2,2,7,2,0,0,0,2] ![5,2,7,5,3,2,1,2]=true := by decide +kernel
def node6211 : Tree := .branch 7 2 node6209 node6210
theorem valid6211 : node6211.valid ![2,2,7,2,0,0,0,0] ![5,2,7,5,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6209,valid6210⟩
def node6212 : Tree := (.bad r1009)
theorem valid6212 : node6212.valid ![2,2,7,2,0,0,2,0] ![5,2,7,5,3,2,2,2]=true := by decide +kernel
def node6213 : Tree := .branch 6 2 node6211 node6212
theorem valid6213 : node6213.valid ![2,2,7,2,0,0,0,0] ![5,2,7,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6211,valid6212⟩
def node6214 : Tree := .branch 3 2 node6204 node6213
theorem valid6214 : node6214.valid ![2,2,7,1,0,0,0,0] ![5,2,7,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6204,valid6213⟩
def node6215 : Tree := .branch 0 2 node6201 node6214
theorem valid6215 : node6215.valid ![1,2,7,1,0,0,0,0] ![5,2,7,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6201,valid6214⟩
def node6216 : Tree := (.bad r2749)
theorem valid6216 : node6216.valid ![1,2,7,6,0,0,0,0] ![5,2,7,6,3,2,2,2]=true := by decide +kernel
def node6217 : Tree := .branch 3 6 node6215 node6216
theorem valid6217 : node6217.valid ![1,2,7,1,0,0,0,0] ![5,2,7,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6215,valid6216⟩
def node6218 : Tree := .branch 0 1 node6198 node6217
theorem valid6218 : node6218.valid ![0,2,7,1,0,0,0,0] ![5,2,7,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6198,valid6217⟩
def node6219 : Tree := (.bad r808)
theorem valid6219 : node6219.valid ![0,2,7,1,4,0,0,0] ![5,2,7,6,4,2,2,2]=true := by decide +kernel
def node6220 : Tree := .branch 4 4 node6218 node6219
theorem valid6220 : node6220.valid ![0,2,7,1,0,0,0,0] ![5,2,7,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6218,valid6219⟩
def node6221 : Tree := (.bad r582)
theorem valid6221 : node6221.valid ![0,2,7,1,0,0,3,0] ![5,2,7,6,4,2,3,2]=true := by decide +kernel
def node6222 : Tree := .branch 6 3 node6220 node6221
theorem valid6222 : node6222.valid ![0,2,7,1,0,0,0,0] ![5,2,7,6,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6220,valid6221⟩
def node6223 : Tree := (.bad r1006)
theorem valid6223 : node6223.valid ![0,2,7,1,0,3,0,0] ![5,2,7,6,4,3,3,2]=true := by decide +kernel
def node6224 : Tree := .branch 5 3 node6222 node6223
theorem valid6224 : node6224.valid ![0,2,7,1,0,0,0,0] ![5,2,7,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6222,valid6223⟩
def node6225 : Tree := .branch 3 1 node6195 node6224
theorem valid6225 : node6225.valid ![0,2,7,0,0,0,0,0] ![5,2,7,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6195,valid6224⟩
def node6226 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1011))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r816))) (.bad r605))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r607))) (.bad r1013))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611)) (.bad r818))) (.bad r1004))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6226 : node6226.valid ![0,2,8,0,0,0,0,0] ![0,2,8,0,4,3,2,2]=true := by decide +kernel
def node6227 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1014))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r584))) (.branch 6 1 (.branch 7 1 .skip (.bad r614)) (.bad r615))) (.bad r583)) (.bad r613))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r618)) (.bad r1007))) (.bad r585)) (.bad r617)) (.bad r820)))
theorem valid6227 : node6227.valid ![0,2,8,1,0,0,0,0] ![0,2,8,1,3,2,2,2]=true := by decide +kernel
def node6228 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r810)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1010)) (.bad r823))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r620)) (.bad r822))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r813))) (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r623))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r822)) (.bad r1016))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r824)) (.bad r823)) (.bad r812)) (.bad r622))) (.bad r811)) (.bad r1015))) (.bad r621)) (.bad r619)) (.bad r1009))
theorem valid6228 : node6228.valid ![0,2,8,2,0,0,0,0] ![0,2,8,5,3,2,2,2]=true := by decide +kernel
def node6229 : Tree := .branch 3 2 node6227 node6228
theorem valid6229 : node6229.valid ![0,2,8,1,0,0,0,0] ![0,2,8,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6227,valid6228⟩
def node6230 : Tree := (.bad r808)
theorem valid6230 : node6230.valid ![0,2,8,1,4,0,0,0] ![0,2,8,5,4,2,2,2]=true := by decide +kernel
def node6231 : Tree := .branch 4 4 node6229 node6230
theorem valid6231 : node6231.valid ![0,2,8,1,0,0,0,0] ![0,2,8,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6229,valid6230⟩
def node6232 : Tree := (.bad r1006)
theorem valid6232 : node6232.valid ![0,2,8,1,0,3,0,0] ![0,2,8,5,4,3,2,2]=true := by decide +kernel
def node6233 : Tree := .branch 5 3 node6231 node6232
theorem valid6233 : node6233.valid ![0,2,8,1,0,0,0,0] ![0,2,8,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6231,valid6232⟩
def node6234 : Tree := .branch 3 1 node6226 node6233
theorem valid6234 : node6234.valid ![0,2,8,0,0,0,0,0] ![0,2,8,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6226,valid6233⟩
def node6235 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r570))) (.branch 5 2 (.branch 7 1 .skip (.bad r816)) (.bad r1011))) (.bad r605)) (.bad r2686))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r607))) (.bad r1013))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r612))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r610)) (.bad r611)) (.bad r818))) (.bad r1004))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6235 : node6235.valid ![1,2,8,0,0,0,0,0] ![1,2,8,0,4,3,2,2]=true := by decide +kernel
def node6236 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2687))) (.branch 5 2 (.branch 7 1 .skip (.bad r816)) (.bad r1011))) (.bad r605)) (.bad r2686))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1004)) (.bad r818)))) (.branch 5 1 (.branch 4 3 .skip (.bad r612)) (.bad r1013))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r607)) (.bad r611))) (.bad r1005)) (.bad r2688))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6236 : node6236.valid ![2,2,8,0,0,0,0,0] ![2,2,8,0,3,3,2,2]=true := by decide +kernel
def node6237 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r603)) (.bad r604)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 .skip (.bad r5245))) (.bad r2687))) (.branch 5 2 (.branch 7 1 .skip (.bad r816)) (.bad r1011))) (.bad r605)) (.bad r2686))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6538)) (.bad r1004))) (.bad r818))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r612)) (.bad r5247))) (.bad r1013))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5246))) (.branch 5 1 (.branch 0 5 .skip (.bad r6539)) (.bad r611))) (.bad r607)) (.bad r1005)) (.bad r2688))) (.bad r608)) (.bad r817)) (.bad r1012)))
theorem valid6237 : node6237.valid ![3,2,8,0,0,0,0,0] ![5,2,8,0,3,3,2,2]=true := by decide +kernel
def node6238 : Tree := .branch 0 3 node6236 node6237
theorem valid6238 : node6238.valid ![2,2,8,0,0,0,0,0] ![5,2,8,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6236,valid6237⟩
def node6239 : Tree := (.bad r3757)
theorem valid6239 : node6239.valid ![2,2,8,0,4,0,0,0] ![5,2,8,0,4,3,2,2]=true := by decide +kernel
def node6240 : Tree := .branch 4 4 node6238 node6239
theorem valid6240 : node6240.valid ![2,2,8,0,0,0,0,0] ![5,2,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6238,valid6239⟩
def node6241 : Tree := .branch 0 2 node6235 node6240
theorem valid6241 : node6241.valid ![1,2,8,0,0,0,0,0] ![5,2,8,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6235,valid6240⟩
def node6242 : Tree := (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r1014))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r618)) (.bad r1007))) (.bad r617)) (.bad r820))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r810)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1010)) (.bad r823))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r620)) (.bad r822))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r813))) (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r623))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r822)) (.bad r1016))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r812)) (.bad r622)) (.bad r2750))) (.bad r811)) (.bad r1015))) (.bad r621)) (.bad r1009)))
theorem valid6242 : node6242.valid ![1,2,8,1,0,0,0,0] ![1,2,8,5,3,2,2,1]=true := by decide +kernel
def node6243 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 6 1 (.branch 5 2 .skip (.bad r614)) (.bad r1014))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1008))) (.branch 4 2 (.branch 7 1 .skip (.bad r616)) (.bad r821))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r618)) (.bad r1007)) (.bad r3758))) (.bad r617)) (.bad r820)))
theorem valid6243 : node6243.valid ![2,2,8,1,0,0,0,0] ![2,2,8,1,3,2,2,1]=true := by decide +kernel
def node6244 : Tree := (.branch 4 3 (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r613)) (.bad r615)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1007))) (.branch 5 1 (.branch 6 1 .skip (.bad r821)) (.bad r3758))) (.bad r617)) (.bad r820))) (.branch 5 2 (.branch 6 2 (.branch 0 5 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r3758))) (.bad r5386))) (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r821))) (.branch 6 1 (.branch 4 2 .skip (.bad r3758)) (.bad r6540)))) (.bad r5248)) (.bad r5385))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5249))) (.branch 5 1 (.branch 0 5 .skip (.bad r6541)) (.bad r618))) (.bad r614)) (.bad r1008)) (.bad r1014))) (.bad r4576))
theorem valid6244 : node6244.valid ![3,2,8,1,0,0,0,0] ![5,2,8,1,3,2,2,1]=true := by decide +kernel
def node6245 : Tree := .branch 0 3 node6243 node6244
theorem valid6245 : node6245.valid ![2,2,8,1,0,0,0,0] ![5,2,8,1,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6243,valid6244⟩
def node6246 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r823))) (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r3760))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r810)) (.bad r1010)) (.bad r822))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 4 .skip (.branch 6 1 (.branch 3 5 .skip (.row 24)) (.bad r623))) (.branch 3 4 (.branch 6 1 .skip (.bad r822)) (.bad r1016))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r812)) (.bad r622)) (.bad r2750))) (.bad r1015)) (.bad r3761))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 4 (.branch 3 3 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5250))) (.branch 4 2 (.branch 0 5 .skip (.bad r6674)) (.bad r1015))) (.bad r2750))) (.branch 0 4 (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r3761)) (.bad r5387))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r3760)) (.bad r4578))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r1016)) (.bad r5251))) (.bad r1010)) (.bad r822)) (.bad r4577))) (.bad r4579))) (.bad r621)) (.bad r1009)) (.bad r3759))
theorem valid6246 : node6246.valid ![2,2,8,2,0,0,0,0] ![5,2,8,5,3,2,2,1]=true := by decide +kernel
def node6247 : Tree := .branch 3 2 node6245 node6246
theorem valid6247 : node6247.valid ![2,2,8,1,0,0,0,0] ![5,2,8,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6245,valid6246⟩
def node6248 : Tree := .branch 0 2 node6242 node6247
theorem valid6248 : node6248.valid ![1,2,8,1,0,0,0,0] ![5,2,8,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6242,valid6247⟩
def node6249 : Tree := (.bad r808)
theorem valid6249 : node6249.valid ![1,2,8,1,4,0,0,0] ![5,2,8,5,4,2,2,1]=true := by decide +kernel
def node6250 : Tree := .branch 4 4 node6248 node6249
theorem valid6250 : node6250.valid ![1,2,8,1,0,0,0,0] ![5,2,8,5,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6248,valid6249⟩
def node6251 : Tree := (.bad r1006)
theorem valid6251 : node6251.valid ![1,2,8,1,0,3,0,0] ![5,2,8,5,4,3,2,1]=true := by decide +kernel
def node6252 : Tree := .branch 5 3 node6250 node6251
theorem valid6252 : node6252.valid ![1,2,8,1,0,0,0,0] ![5,2,8,5,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6250,valid6251⟩
def node6253 : Tree := (.bad r2689)
theorem valid6253 : node6253.valid ![1,2,8,1,0,0,0,2] ![5,2,8,5,4,3,2,2]=true := by decide +kernel
def node6254 : Tree := .branch 7 2 node6252 node6253
theorem valid6254 : node6254.valid ![1,2,8,1,0,0,0,0] ![5,2,8,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6252,valid6253⟩
def node6255 : Tree := .branch 3 1 node6241 node6254
theorem valid6255 : node6255.valid ![1,2,8,0,0,0,0,0] ![5,2,8,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6241,valid6254⟩
def node6256 : Tree := .branch 0 1 node6234 node6255
theorem valid6256 : node6256.valid ![0,2,8,0,0,0,0,0] ![5,2,8,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6234,valid6255⟩
def node6257 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r828)) (.bad r818)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1013)) (.bad r827))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r829)) (.bad r632)) (.bad r826))) (.bad r1012)))
theorem valid6257 : node6257.valid ![0,2,9,0,0,0,0,0] ![0,2,9,0,3,2,2,1]=true := by decide +kernel
def node6258 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r831))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r615)) (.bad r826))) (.bad r821)) (.bad r1014))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r832)) (.bad r1022)))) (.branch 3 3 (.branch 4 1 .skip (.bad r823)) (.bad r638))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r620)) (.bad r637)) (.bad r1021))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r833)) (.bad r831)) (.bad r822)) (.bad r1020))) (.bad r636))) (.bad r1019)) (.bad r830))
theorem valid6258 : node6258.valid ![0,2,9,1,0,0,0,0] ![0,2,9,4,3,2,2,1]=true := by decide +kernel
def node6259 : Tree := .branch 3 1 node6257 node6258
theorem valid6259 : node6259.valid ![0,2,9,0,0,0,0,0] ![0,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6257,valid6258⟩
def node6260 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r828)) (.bad r818)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1013)) (.bad r827))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r829)) (.bad r632)) (.bad r826))) (.bad r1012)))
theorem valid6260 : node6260.valid ![1,2,9,0,0,0,0,0] ![1,2,9,0,3,2,2,1]=true := by decide +kernel
def node6261 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r831))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r615)) (.bad r826))) (.bad r821)) (.bad r1014))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r1021))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r822)) (.bad r2752))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1022)) (.bad r823)) (.bad r637)) (.bad r1020))) (.bad r636)) (.bad r2751))) (.bad r1019)) (.bad r830))
theorem valid6261 : node6261.valid ![1,2,9,1,0,0,0,0] ![1,2,9,4,3,2,2,1]=true := by decide +kernel
def node6262 : Tree := .branch 3 1 node6260 node6261
theorem valid6262 : node6262.valid ![1,2,9,0,0,0,0,0] ![1,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6260,valid6261⟩
def node6263 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r3763))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r818)) (.bad r1013)) (.bad r826))) (.bad r1012)) (.bad r3762))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r1011)) (.bad r5388)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r604)) (.bad r628)) (.bad r5252))) (.bad r630))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5253))) (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r3763))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1013)) (.bad r826)) (.bad r4580))) (.bad r1012)) (.bad r3762))))
theorem valid6263 : node6263.valid ![2,2,9,0,0,0,0,0] ![5,2,9,0,3,2,2,1]=true := by decide +kernel
def node6264 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r820)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r831)) (.bad r3765))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r821)) (.bad r1014)) (.bad r3764))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r1021))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r822)) (.bad r2752))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r823)) (.bad r637)) (.bad r1020)) (.bad r3766))) (.bad r636)) (.bad r2751)))
theorem valid6264 : node6264.valid ![2,2,9,1,0,0,0,0] ![2,2,9,4,2,2,1,1]=true := by decide +kernel
def node6265 : Tree := (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.branch 3 2 (.branch 0 5 .skip (.bad r6675)) (.bad r2751))) (.bad r3766))) (.branch 3 2 (.branch 4 1 .skip (.bad r3765)) (.bad r4583))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r1021)) (.bad r5255))) (.bad r1014)) (.bad r4582))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 2 (.branch 3 2 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5254))) (.branch 4 1 (.branch 0 5 .skip (.bad r6676)) (.bad r1020))) (.bad r635)) (.bad r2752)) (.bad r831)) (.bad r3764))) (.bad r4584)) (.bad r4581))
theorem valid6265 : node6265.valid ![3,2,9,1,0,0,0,0] ![5,2,9,4,2,2,1,1]=true := by decide +kernel
def node6266 : Tree := .branch 0 3 node6264 node6265
theorem valid6266 : node6266.valid ![2,2,9,1,0,0,0,0] ![5,2,9,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6264,valid6265⟩
def node6267 : Tree := (.bad r1019)
theorem valid6267 : node6267.valid ![2,2,9,1,3,0,0,0] ![5,2,9,4,3,2,1,1]=true := by decide +kernel
def node6268 : Tree := .branch 4 3 node6266 node6267
theorem valid6268 : node6268.valid ![2,2,9,1,0,0,0,0] ![5,2,9,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6266,valid6267⟩
def node6269 : Tree := (.bad r830)
theorem valid6269 : node6269.valid ![2,2,9,1,0,0,2,0] ![5,2,9,4,3,2,2,1]=true := by decide +kernel
def node6270 : Tree := .branch 6 2 node6268 node6269
theorem valid6270 : node6270.valid ![2,2,9,1,0,0,0,0] ![5,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6268,valid6269⟩
def node6271 : Tree := .branch 3 1 node6263 node6270
theorem valid6271 : node6271.valid ![2,2,9,0,0,0,0,0] ![5,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6263,valid6270⟩
def node6272 : Tree := .branch 0 2 node6262 node6271
theorem valid6272 : node6272.valid ![1,2,9,0,0,0,0,0] ![5,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6262,valid6271⟩
def node6273 : Tree := .branch 0 1 node6259 node6272
theorem valid6273 : node6273.valid ![0,2,9,0,0,0,0,0] ![5,2,9,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6259,valid6272⟩
def node6274 : Tree := (.branch 3 1 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r835)))) (.branch 6 1 (.branch 5 2 .skip (.bad r630)) (.bad r834))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r827))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r837)) (.bad r826)) (.bad r1024))) (.bad r836)) (.bad r642))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r840)) (.bad r1028)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r1027))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r841)) (.bad r834)) (.bad r1026))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r635)) (.bad r839))) (.bad r842)) (.bad r831)) (.bad r645))) (.bad r838)) (.bad r830)) (.bad r1025)))
theorem valid6274 : node6274.valid ![0,2,10,0,0,0,0,0] ![0,2,10,3,3,2,2,1]=true := by decide +kernel
def node6275 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r844)))) (.branch 4 1 (.branch 5 1 .skip (.bad r655)) (.bad r1031))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r834)) (.bad r1030))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r849))) (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r850))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r1033))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r847)) (.bad r848)) (.bad r1034))) (.bad r846)) (.bad r1032)))
theorem valid6275 : node6275.valid ![0,2,11,0,0,0,0,0] ![0,2,11,3,2,2,1,1]=true := by decide +kernel
def node6276 : Tree := (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 13 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r856))) (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r1037))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r852)) (.bad r1038))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r857)) (.bad r854)) (.bad r855)) (.bad r1035))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 14 .skip (.bad r862))) (.branch 2 14 (.branch 5 1 .skip (.bad r683)) (.bad r1043))) (.branch 2 14 (.branch 4 1 (.branch 5 1 .skip (.bad r859)) (.bad r860)) (.bad r1044))) (.bad r1042)) (.bad r1040)) (.bad r1041))) (.bad r1039)) (.bad r853)) (.bad r1036))
theorem valid6276 : node6276.valid ![0,2,12,0,0,0,0,0] ![0,2,15,3,2,2,1,1]=true := by decide +kernel
def node6277 : Tree := .branch 2 12 node6275 node6276
theorem valid6277 : node6277.valid ![0,2,11,0,0,0,0,0] ![0,2,15,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6275,valid6276⟩
def node6278 : Tree := (.bad r845)
theorem valid6278 : node6278.valid ![0,2,11,0,3,0,0,0] ![0,2,15,3,3,2,1,1]=true := by decide +kernel
def node6279 : Tree := .branch 4 3 node6277 node6278
theorem valid6279 : node6279.valid ![0,2,11,0,0,0,0,0] ![0,2,15,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6277,valid6278⟩
def node6280 : Tree := (.bad r654)
theorem valid6280 : node6280.valid ![0,2,11,0,0,0,2,0] ![0,2,15,3,3,2,2,1]=true := by decide +kernel
def node6281 : Tree := .branch 6 2 node6279 node6280
theorem valid6281 : node6281.valid ![0,2,11,0,0,0,0,0] ![0,2,15,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6279,valid6280⟩
def node6282 : Tree := .branch 2 11 node6274 node6281
theorem valid6282 : node6282.valid ![0,2,10,0,0,0,0,0] ![0,2,15,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6274,valid6281⟩
def node6283 : Tree := (.branch 3 1 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r629)) (.bad r835)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r826))) (.branch 5 1 (.branch 6 1 .skip (.bad r643)) (.bad r1024))) (.bad r836)) (.bad r642))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r630)) (.bad r837))) (.bad r827)) (.bad r834))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r840)) (.bad r1028)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r1027))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r1026)) (.bad r2755))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r842)) (.bad r831)) (.bad r645)) (.bad r2754))) (.bad r830)) (.bad r1025)))
theorem valid6283 : node6283.valid ![1,2,10,0,0,0,0,0] ![1,2,10,3,2,2,2,1]=true := by decide +kernel
def node6284 : Tree := (.branch 5 2 (.branch 6 2 (.branch 3 3 (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1032)) (.bad r1034)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1031)) (.bad r2758))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r850)) (.bad r834)) (.bad r2757))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r844)) (.bad r848))) (.bad r1033)) (.bad r655)) (.bad r1030))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 2 13 .skip (.bad r1042))) (.branch 2 13 (.branch 3 1 .skip (.bad r856)) (.bad r1040))) (.branch 2 13 (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r1037)) (.bad r1041))) (.branch 2 13 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r852)) (.bad r1038)) (.bad r2761))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 14 .skip (.bad r1043)) (.bad r854)) (.bad r855)) (.bad r1035)) (.bad r2760))) (.bad r1036))) (.bad r2759)) (.bad r654)) (.bad r2756))
theorem valid6284 : node6284.valid ![1,2,11,0,0,0,0,0] ![1,2,14,3,2,2,2,1]=true := by decide +kernel
def node6285 : Tree := .branch 2 11 node6283 node6284
theorem valid6285 : node6285.valid ![1,2,10,0,0,0,0,0] ![1,2,14,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6283,valid6284⟩
def node6286 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r1024)))) (.branch 5 1 (.branch 4 2 .skip (.bad r827)) (.bad r3768))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r835)) (.bad r826))) (.bad r643)) (.bad r834))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r1027))) (.branch 3 2 (.branch 7 1 .skip (.bad r834)) (.bad r2755))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r645)) (.bad r3770))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r1028)) (.bad r647)) (.bad r1026)) (.bad r2754))) (.bad r1025)) (.bad r3769)))
theorem valid6286 : node6286.valid ![2,2,10,0,0,0,0,0] ![2,2,10,3,2,2,1,1]=true := by decide +kernel
def node6287 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r642)) (.bad r5256))) (.bad r1024))) (.branch 4 1 (.branch 5 1 .skip (.bad r3768)) (.bad r4586))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r643)) (.bad r5257))) (.bad r834)) (.bad r4585))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 .skip (.bad r5390))) (.branch 0 4 (.branch 3 2 .skip (.bad r1027)) (.bad r5258))) (.branch 3 2 (.branch 7 1 .skip (.bad r834)) (.bad r2755))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r831)) (.bad r645)) (.bad r3770))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r1026)) (.bad r2754)) (.bad r4587))) (.bad r1025)) (.bad r3769)))
theorem valid6287 : node6287.valid ![3,2,10,0,0,0,0,0] ![5,2,10,3,2,2,1,1]=true := by decide +kernel
def node6288 : Tree := .branch 0 3 node6286 node6287
theorem valid6288 : node6288.valid ![2,2,10,0,0,0,0,0] ![5,2,10,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6286,valid6287⟩
def node6289 : Tree := (.branch 2 12 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1032)) (.bad r1034)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1031)) (.bad r2758))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r834)) (.bad r2757)) (.bad r3772))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r1033)) (.bad r655)) (.bad r1030)) (.bad r3771))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 13 .skip (.bad r1041))) (.branch 2 13 (.branch 6 1 .skip (.bad r852)) (.bad r2761))) (.branch 2 13 (.branch 5 1 (.branch 6 1 .skip (.bad r855)) (.bad r1035)) (.bad r3775))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 14 .skip (.bad r1044)) (.bad r1037)) (.bad r1038)) (.bad r2760))) (.bad r1036)) (.bad r3774)) (.bad r3773)))
theorem valid6289 : node6289.valid ![2,2,11,0,0,0,0,0] ![2,2,14,2,2,1,1,1]=true := by decide +kernel
def node6290 : Tree := (.branch 4 2 (.branch 2 12 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 1 .skip (.bad r2758))) (.branch 3 1 (.branch 7 1 .skip (.bad r834)) (.bad r3772))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r1030)) (.bad r4589))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r1034)) (.bad r5391))) (.bad r1031)) (.bad r2757)) (.bad r3771))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 13 .skip (.bad r2761))) (.branch 2 13 (.branch 5 1 .skip (.bad r1035)) (.bad r3775))) (.branch 2 13 (.branch 4 1 (.branch 5 1 .skip (.bad r1038)) (.bad r2760)) (.bad r4591))) (.bad r3774)) (.bad r3773)) (.bad r4590))) (.bad r4588))
theorem valid6290 : node6290.valid ![3,2,11,0,0,0,0,0] ![5,2,14,2,2,1,1,1]=true := by decide +kernel
def node6291 : Tree := .branch 0 3 node6289 node6290
theorem valid6291 : node6291.valid ![2,2,11,0,0,0,0,0] ![5,2,14,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6289,valid6290⟩
def node6292 : Tree := (.bad r2759)
theorem valid6292 : node6292.valid ![2,2,11,3,0,0,0,0] ![5,2,14,3,2,1,1,1]=true := by decide +kernel
def node6293 : Tree := .branch 3 3 node6291 node6292
theorem valid6293 : node6293.valid ![2,2,11,0,0,0,0,0] ![5,2,14,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6291,valid6292⟩
def node6294 : Tree := (.bad r2756)
theorem valid6294 : node6294.valid ![2,2,11,0,0,2,0,0] ![5,2,14,3,2,2,1,1]=true := by decide +kernel
def node6295 : Tree := .branch 5 2 node6293 node6294
theorem valid6295 : node6295.valid ![2,2,11,0,0,0,0,0] ![5,2,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6293,valid6294⟩
def node6296 : Tree := .branch 2 11 node6288 node6295
theorem valid6296 : node6296.valid ![2,2,10,0,0,0,0,0] ![5,2,14,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6288,valid6295⟩
def node6297 : Tree := (.bad r3767)
theorem valid6297 : node6297.valid ![2,2,10,0,0,0,2,0] ![5,2,14,3,2,2,2,1]=true := by decide +kernel
def node6298 : Tree := .branch 6 2 node6296 node6297
theorem valid6298 : node6298.valid ![2,2,10,0,0,0,0,0] ![5,2,14,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6296,valid6297⟩
def node6299 : Tree := .branch 0 2 node6285 node6298
theorem valid6299 : node6299.valid ![1,2,10,0,0,0,0,0] ![5,2,14,3,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6285,valid6298⟩

end
end Profile61

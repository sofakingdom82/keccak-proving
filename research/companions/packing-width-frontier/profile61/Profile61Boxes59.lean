import Profile61Boxes58
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows3
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5310 : Tree := .branch 6 3 node5308 node5309
theorem valid5310 : node5310.valid ![0,7,5,0,0,0,0,0] ![0,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5308,valid5309⟩
def node5311 : Tree := .branch 1 7 node5305 node5310
theorem valid5311 : node5311.valid ![0,6,5,0,0,0,0,0] ![0,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5305,valid5310⟩
def node5312 : Tree := .branch 1 6 node5304 node5311
theorem valid5312 : node5312.valid ![0,5,5,0,0,0,0,0] ![0,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5304,valid5311⟩
def node5313 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1586))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r968))) (.bad r1176))) (.bad r967)) (.bad r1587))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1178))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r1386))) (.bad r970)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1180)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1388)) (.bad r2995))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1373)) (.bad r1575)) (.bad r2994))) (.bad r1179)) (.bad r1387))) (.bad r1177)) (.bad r2993)))
theorem valid5313 : node5313.valid ![1,5,5,0,0,0,0,0] ![1,5,5,0,4,3,3,2]=true := by decide +kernel
def node5314 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r2886))) (.bad r1586))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r968))) (.bad r1176))) (.bad r967)) (.bad r1587))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r2886)) (.bad r1586)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r1175)) (.bad r5937))) (.bad r1572))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r1176)) (.bad r5938))) (.bad r4818))) (.bad r1587))) (.bad r4817)))
theorem valid5314 : node5314.valid ![2,5,5,0,0,0,0,0] ![5,5,5,0,0,3,3,2]=true := by decide +kernel
def node5315 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r969)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1178))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r1386))) (.bad r970)) (.bad r1573))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r2995))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r4057))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1180)) (.bad r1388)) (.bad r2994))) (.bad r1179)) (.bad r1387)) (.bad r4056))) (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r969)) (.bad r1178)) (.bad r5940))) (.bad r1574))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5943))) (.bad r2995))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r4057))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1388)) (.bad r2994)) (.bad r4820))) (.bad r1387)) (.bad r4056))) (.bad r4819))) (.bad r1177)) (.bad r2993))
theorem valid5315 : node5315.valid ![2,5,5,0,1,0,0,0] ![5,5,5,0,4,3,3,2]=true := by decide +kernel
def node5316 : Tree := .branch 4 1 node5314 node5315
theorem valid5316 : node5316.valid ![2,5,5,0,0,0,0,0] ![5,5,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5314,valid5315⟩
def node5317 : Tree := .branch 0 2 node5313 node5316
theorem valid5317 : node5317.valid ![1,5,5,0,0,0,0,0] ![5,5,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5313,valid5316⟩
def node5318 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1175)) (.bad r1572)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1176)) (.bad r3140))) (.bad r1587))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1386)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r969)) (.bad r1178))) (.bad r1574))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1795))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r1796))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1388)) (.bad r1793)) (.bad r3142))) (.bad r1387)) (.bad r1794))) (.bad r1792)) (.bad r3141)))
theorem valid5318 : node5318.valid ![1,6,5,0,0,0,0,0] ![1,6,5,0,4,3,2,2]=true := by decide +kernel
def node5319 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2010))) (.branch 5 2 (.branch 7 1 .skip (.bad r2008)) (.bad r3266))) (.bad r1587)) (.bad r2009))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1794)) (.bad r2013)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1795)) (.bad r3268))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1386)) (.bad r1793))) (.bad r1796)) (.bad r2012))) (.bad r1792)) (.bad r2011)) (.bad r3267)))
theorem valid5319 : node5319.valid ![1,7,5,0,0,0,0,0] ![1,7,5,0,3,3,2,2]=true := by decide +kernel
def node5320 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r2008))) (.branch 6 1 (.branch 7 1 .skip (.bad r2010)) (.bad r2214))) (.bad r1587)) (.bad r2009))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2009)) (.bad r2214)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2010)) (.bad r3462))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2586))) (.branch 5 1 (.branch 7 1 .skip (.bad r2584)) (.bad r3532))) (.bad r2585))) (.bad r2423))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2587))) (.bad r2219))) (.branch 4 2 (.branch 7 1 .skip (.bad r2012)) (.bad r3378))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r2013)) (.bad r2426))) (.bad r2217)) (.bad r2218))) (.bad r2011)) (.bad r2216)) (.bad r3377))) (.bad r2215))
theorem valid5320 : node5320.valid ![1,8,5,0,0,0,0,0] ![1,10,5,0,3,3,2,2]=true := by decide +kernel
def node5321 : Tree := .branch 1 8 node5319 node5320
theorem valid5321 : node5321.valid ![1,7,5,0,0,0,0,0] ![1,10,5,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5319,valid5320⟩
def node5322 : Tree := (.bad r3269)
theorem valid5322 : node5322.valid ![1,7,5,0,4,0,0,0] ![1,10,5,0,4,3,2,2]=true := by decide +kernel
def node5323 : Tree := .branch 4 4 node5321 node5322
theorem valid5323 : node5323.valid ![1,7,5,0,0,0,0,0] ![1,10,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5321,valid5322⟩
def node5324 : Tree := .branch 1 7 node5318 node5323
theorem valid5324 : node5324.valid ![1,6,5,0,0,0,0,0] ![1,10,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5318,valid5323⟩
def node5325 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1176))) (.branch 7 1 (.branch 5 3 .skip (.bad r1572)) (.bad r3140))) (.bad r1587)) (.bad r4128))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1386)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1793))) (.branch 5 1 (.branch 6 1 .skip (.bad r1796)) (.bad r3142))) (.bad r1387)) (.bad r1794))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1574)) (.bad r1388))) (.bad r1795)) (.bad r4130))) (.bad r1792)) (.bad r3141)))
theorem valid5325 : node5325.valid ![2,6,5,0,0,0,0,0] ![2,6,5,0,3,3,2,2]=true := by decide +kernel
def node5326 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r2008))) (.branch 6 1 (.branch 7 1 .skip (.bad r2010)) (.bad r3266))) (.bad r1587)) (.bad r2009))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2009)) (.bad r2214)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1586)) (.bad r2008))) (.bad r2010))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r2010))) (.branch 7 1 (.branch 5 2 .skip (.bad r2214)) (.bad r3462))) (.bad r4346))) (.bad r4273))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1794)) (.bad r2013)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r3463))) (.bad r4274))) (.bad r3377))) (.branch 4 2 (.branch 5 1 .skip (.bad r3268)) (.bad r4201))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r1796)) (.bad r3378))) (.bad r2012)) (.bad r4200))) (.bad r2011)) (.bad r3267))) (.bad r4199))
theorem valid5326 : node5326.valid ![2,7,5,0,0,0,0,0] ![2,9,5,0,3,3,2,2]=true := by decide +kernel
def node5327 : Tree := .branch 1 7 node5325 node5326
theorem valid5327 : node5327.valid ![2,6,5,0,0,0,0,0] ![2,9,5,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5325,valid5326⟩
def node5328 : Tree := (.branch 5 1 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r4273)) (.bad r1772))) (.bad r1586))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 1 7 (.branch 6 1 .skip (.bad r1772)) (.bad r6279))) (.bad r1586))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4199)) (.bad r6131))) (.branch 5 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r4129))) (.branch 5 2 (.branch 7 1 .skip (.bad r3140)) (.bad r4904))) (.bad r1587)) (.bad r4128)))
theorem valid5328 : node5328.valid ![3,6,5,0,0,0,0,0] ![5,8,5,0,0,3,2,2]=true := by decide +kernel
def node5329 : Tree := (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r3377))) (.branch 5 2 (.branch 1 8 .skip (.bad r4274)) (.bad r1794))) (.bad r3142))) (.branch 1 8 (.branch 5 1 .skip (.branch 4 3 (.branch 0 5 (.branch 5 2 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r1794)) (.bad r5003))) (.branch 1 7 (.branch 5 2 .skip (.bad r7113)) .skip)) (.bad r3142))) .skip)) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r1795)) (.bad r4201)) (.bad r6133))) (.bad r4906))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4200)) (.bad r6132))) (.branch 1 7 (.branch 5 1 .skip (.bad r1793)) (.bad r5004))) (.bad r1386)) (.bad r1796)) (.bad r4130))) (.bad r1792)) (.bad r3141)) (.bad r4905))
theorem valid5329 : node5329.valid ![3,6,5,0,1,0,0,0] ![5,8,5,0,3,3,2,2]=true := by decide +kernel
def node5330 : Tree := .branch 4 1 node5328 node5329
theorem valid5330 : node5330.valid ![3,6,5,0,0,0,0,0] ![5,8,5,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5328,valid5329⟩
def node5331 : Tree := .skip
theorem valid5331 : node5331.valid ![3,9,5,0,0,0,0,0] ![5,9,5,0,3,3,2,2]=true := by decide +kernel
def node5332 : Tree := .branch 1 9 node5330 node5331
theorem valid5332 : node5332.valid ![3,6,5,0,0,0,0,0] ![5,9,5,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5330,valid5331⟩
def node5333 : Tree := .branch 0 3 node5327 node5332
theorem valid5333 : node5333.valid ![2,6,5,0,0,0,0,0] ![5,9,5,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5327,valid5332⟩
def node5334 : Tree := (.bad r4131)
theorem valid5334 : node5334.valid ![2,6,5,0,4,0,0,0] ![5,9,5,0,4,3,2,2]=true := by decide +kernel
def node5335 : Tree := .branch 4 4 node5333 node5334
theorem valid5335 : node5335.valid ![2,6,5,0,0,0,0,0] ![5,9,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5333,valid5334⟩
def node5336 : Tree := .skip
theorem valid5336 : node5336.valid ![2,10,5,0,0,0,0,0] ![5,10,5,0,4,3,2,2]=true := by decide +kernel
def node5337 : Tree := .branch 1 10 node5335 node5336
theorem valid5337 : node5337.valid ![2,6,5,0,0,0,0,0] ![5,10,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5335,valid5336⟩
def node5338 : Tree := .branch 0 2 node5324 node5337
theorem valid5338 : node5338.valid ![1,6,5,0,0,0,0,0] ![5,10,5,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5324,valid5337⟩
def node5339 : Tree := (.bad r3139)
theorem valid5339 : node5339.valid ![1,6,5,0,0,0,3,0] ![5,10,5,0,4,3,3,2]=true := by decide +kernel
def node5340 : Tree := .branch 6 3 node5338 node5339
theorem valid5340 : node5340.valid ![1,6,5,0,0,0,0,0] ![5,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5338,valid5339⟩
def node5341 : Tree := .branch 1 6 node5317 node5340
theorem valid5341 : node5341.valid ![1,5,5,0,0,0,0,0] ![5,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5317,valid5340⟩
def node5342 : Tree := .branch 0 1 node5312 node5341
theorem valid5342 : node5342.valid ![0,5,5,0,0,0,0,0] ![5,10,5,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5312,valid5341⟩
def node5343 : Tree := (.bad r1588)
theorem valid5343 : node5343.valid ![0,5,5,0,5,0,0,0] ![5,10,5,0,5,3,3,2]=true := by decide +kernel
def node5344 : Tree := .branch 4 5 node5342 node5343
theorem valid5344 : node5344.valid ![0,5,5,0,0,0,0,0] ![5,10,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5342,valid5343⟩
def node5345 : Tree := .branch 1 5 node5303 node5344
theorem valid5345 : node5345.valid ![0,4,5,0,0,0,0,0] ![5,10,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5303,valid5344⟩
def node5346 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r974))) (.bad r1181))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r764))) (.bad r1390))) (.bad r1182)) (.bad r1389))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1391))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r489))) (.branch 6 1 (.branch 7 1 .skip (.bad r766)) (.bad r976))) (.bad r432)) (.bad r765))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r768)) (.bad r978)) (.bad r1376))) (.bad r490)) (.bad r977)) (.bad r1183))) (.bad r488)) (.bad r1375)))
theorem valid5346 : node5346.valid ![0,4,5,1,0,0,0,0] ![0,4,5,1,4,3,3,2]=true := by decide +kernel
def node5347 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r764))) (.bad r1390))) (.bad r1182)) (.bad r1389))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 6 1 (.branch 5 2 .skip (.bad r766)) (.bad r1391))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r768)) (.bad r978)) (.bad r1376))) (.bad r977)) (.bad r1183))) (.bad r1375)) (.bad r2810)))
theorem valid5347 : node5347.valid ![1,4,5,1,0,0,0,0] ![1,4,5,1,4,3,2,2]=true := by decide +kernel
def node5348 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r487))) (.branch 7 1 (.branch 5 3 .skip (.bad r764)) (.bad r2809))) (.bad r1182)) (.bad r1389))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1376))) (.branch 5 1 (.branch 6 1 .skip (.bad r1184)) (.bad r3956))) (.bad r977)) (.bad r1183))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r766)) (.bad r978))) (.bad r1377)) (.bad r1391))) (.bad r1375)) (.bad r2810)))
theorem valid5348 : node5348.valid ![2,4,5,1,0,0,0,0] ![2,4,5,1,3,3,2,2]=true := by decide +kernel
def node5349 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5734))) (.bad r1390))) (.branch 5 2 (.branch 7 1 .skip (.bad r2809)) (.bad r4737))) (.bad r1182)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r3956)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1377)) (.bad r5737))) (.bad r4739))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r976)) (.bad r1376)) (.bad r5735))) (.bad r1184)) (.bad r1391))) (.bad r1375)) (.bad r2810)) (.bad r4738)))
theorem valid5349 : node5349.valid ![3,4,5,1,0,0,0,0] ![5,4,5,1,3,3,2,2]=true := by decide +kernel
def node5350 : Tree := .branch 0 3 node5348 node5349
theorem valid5350 : node5350.valid ![2,4,5,1,0,0,0,0] ![5,4,5,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5348,valid5349⟩
def node5351 : Tree := (.bad r3957)
theorem valid5351 : node5351.valid ![2,4,5,1,4,0,0,0] ![5,4,5,1,4,3,2,2]=true := by decide +kernel
def node5352 : Tree := .branch 4 4 node5350 node5351
theorem valid5352 : node5352.valid ![2,4,5,1,0,0,0,0] ![5,4,5,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5350,valid5351⟩
def node5353 : Tree := .branch 0 2 node5347 node5352
theorem valid5353 : node5353.valid ![1,4,5,1,0,0,0,0] ![5,4,5,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5347,valid5352⟩
def node5354 : Tree := (.bad r2808)
theorem valid5354 : node5354.valid ![1,4,5,1,0,0,3,0] ![5,4,5,1,4,3,3,2]=true := by decide +kernel
def node5355 : Tree := .branch 6 3 node5353 node5354
theorem valid5355 : node5355.valid ![1,4,5,1,0,0,0,0] ![5,4,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5353,valid5354⟩
def node5356 : Tree := .branch 0 1 node5346 node5355
theorem valid5356 : node5356.valid ![0,4,5,1,0,0,0,0] ![5,4,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5346,valid5355⟩
def node5357 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r770))) (.bad r980))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r1170)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1380)) (.bad r1187))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r773)) (.bad r981)) (.bad r1186))) (.bad r1379)))
theorem valid5357 : node5357.valid ![0,4,5,2,0,0,0,0] ![0,4,5,2,3,2,2,1]=true := by decide +kernel
def node5358 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r984)))) (.branch 5 1 (.branch 4 2 .skip (.bad r776)) (.bad r1189))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r775))) (.bad r1172)) (.bad r1381))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1174))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r778)) (.bad r1173)) (.bad r1394))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 6 .skip (.branch 5 1 (.branch 3 7 .skip (.row 12)) (.bad r780))) (.branch 3 6 (.branch 5 1 .skip (.bad r965)) (.bad r1396))) (.bad r779)) (.bad r987)) (.bad r1395))) (.bad r985))) (.bad r1393)) (.bad r1188))
theorem valid5358 : node5358.valid ![0,4,5,3,0,0,0,0] ![0,4,5,7,3,2,2,1]=true := by decide +kernel
def node5359 : Tree := .branch 3 3 node5357 node5358
theorem valid5359 : node5359.valid ![0,4,5,2,0,0,0,0] ![0,4,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5357,valid5358⟩
def node5360 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r770))) (.bad r980))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r772)) (.bad r1170)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1380)) (.bad r1187))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r773)) (.bad r981)) (.bad r1186))) (.bad r1379)))
theorem valid5360 : node5360.valid ![1,4,5,2,0,0,0,0] ![1,4,5,2,3,2,2,1]=true := by decide +kernel
def node5361 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r984)))) (.branch 5 1 (.branch 4 2 .skip (.bad r776)) (.bad r1189))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r508)) (.bad r775))) (.bad r1172)) (.bad r1381))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r1395))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r778)) (.bad r1173)) (.bad r2888))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1396)) (.bad r1174)) (.bad r986)) (.bad r1394))) (.bad r985)) (.bad r2887))) (.bad r1393)) (.bad r1188))
theorem valid5361 : node5361.valid ![1,4,5,3,0,0,0,0] ![1,4,5,6,3,2,2,1]=true := by decide +kernel
def node5362 : Tree := .branch 3 3 node5360 node5361
theorem valid5362 : node5362.valid ![1,4,5,2,0,0,0,0] ![1,4,5,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5360,valid5361⟩
def node5363 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r770))) (.bad r980))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r981)) (.bad r3959))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1380)) (.bad r1186)) (.bad r3960))) (.bad r1379)) (.bad r3958))) (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r979)) (.bad r5739))) (.bad r1378))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r980)) (.bad r5740))) (.bad r4740))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 .skip (.bad r5530))) (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r981)) (.bad r3959))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1380)) (.bad r1186)) (.bad r3960))) (.bad r1379)) (.bad r3958))))
theorem valid5363 : node5363.valid ![2,4,5,2,0,0,0,0] ![5,4,5,2,3,2,2,1]=true := by decide +kernel
def node5364 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3963))) (.branch 4 1 (.branch 7 1 .skip (.bad r1381)) (.bad r3964))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r984)) (.bad r1189)) (.bad r3961))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r1395))) (.branch 3 5 (.branch 6 1 .skip (.bad r1173)) (.bad r2888))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r986)) (.bad r1394)) (.bad r3966))) (.bad r2887)) (.bad r3965))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.branch 3 4 (.branch 0 5 .skip (.bad r6927)) (.bad r2887))) (.bad r3966))) (.branch 3 4 (.branch 4 1 .skip (.bad r3963)) (.bad r3965))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r1395)) (.bad r5535))) (.bad r1381)) (.bad r3964))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 2 (.branch 3 4 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r5533))) (.branch 4 1 (.branch 0 5 .skip (.bad r6928)) (.bad r1394))) (.bad r984)) (.bad r2888)) (.bad r1189)) (.bad r3961))) (.bad r4741))) (.bad r1393)) (.bad r1188)) (.bad r3962))
theorem valid5364 : node5364.valid ![2,4,5,3,0,0,0,0] ![5,4,5,6,3,2,2,1]=true := by decide +kernel
def node5365 : Tree := .branch 3 3 node5363 node5364
theorem valid5365 : node5365.valid ![2,4,5,2,0,0,0,0] ![5,4,5,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5363,valid5364⟩
def node5366 : Tree := .branch 0 2 node5362 node5365
theorem valid5366 : node5366.valid ![1,4,5,2,0,0,0,0] ![5,4,5,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5362,valid5365⟩
def node5367 : Tree := (.bad r2811)
theorem valid5367 : node5367.valid ![1,4,5,7,0,0,0,0] ![5,4,5,7,3,2,2,1]=true := by decide +kernel
def node5368 : Tree := .branch 3 7 node5366 node5367
theorem valid5368 : node5368.valid ![1,4,5,2,0,0,0,0] ![5,4,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5366,valid5367⟩
def node5369 : Tree := .branch 0 1 node5359 node5368
theorem valid5369 : node5369.valid ![0,4,5,2,0,0,0,0] ![5,4,5,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5359,valid5368⟩
def node5370 : Tree := (.bad r982)
theorem valid5370 : node5370.valid ![0,4,5,2,4,0,0,0] ![5,4,5,7,4,2,2,1]=true := by decide +kernel
def node5371 : Tree := .branch 4 4 node5369 node5370
theorem valid5371 : node5371.valid ![0,4,5,2,0,0,0,0] ![5,4,5,7,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5369,valid5370⟩
def node5372 : Tree := (.bad r769)
theorem valid5372 : node5372.valid ![0,4,5,2,0,0,3,0] ![5,4,5,7,4,2,3,1]=true := by decide +kernel
def node5373 : Tree := .branch 6 3 node5371 node5372
theorem valid5373 : node5373.valid ![0,4,5,2,0,0,0,0] ![5,4,5,7,4,2,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5371,valid5372⟩
def node5374 : Tree := (.bad r1185)
theorem valid5374 : node5374.valid ![0,4,5,2,0,3,0,0] ![5,4,5,7,4,3,3,1]=true := by decide +kernel
def node5375 : Tree := .branch 5 3 node5373 node5374
theorem valid5375 : node5375.valid ![0,4,5,2,0,0,0,0] ![5,4,5,7,4,3,3,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5373,valid5374⟩
def node5376 : Tree := (.bad r1392)
theorem valid5376 : node5376.valid ![0,4,5,2,0,0,0,2] ![5,4,5,7,4,3,3,2]=true := by decide +kernel
def node5377 : Tree := .branch 7 2 node5375 node5376
theorem valid5377 : node5377.valid ![0,4,5,2,0,0,0,0] ![5,4,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5375,valid5376⟩
def node5378 : Tree := .branch 3 2 node5356 node5377
theorem valid5378 : node5378.valid ![0,4,5,1,0,0,0,0] ![5,4,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5356,valid5377⟩
def node5379 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r487))) (.branch 7 1 (.branch 5 3 .skip (.bad r764)) (.bad r1577))) (.bad r1182)) (.bad r1389))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r765)) (.bad r976)))) (.branch 6 1 (.branch 5 2 .skip (.bad r766)) (.bad r1391))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r767)) (.bad r1184))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r978)) (.bad r1376)) (.bad r1589))) (.bad r977)) (.bad r1183))) (.bad r1375)) (.bad r1578)))
theorem valid5379 : node5379.valid ![0,5,5,1,0,0,0,0] ![0,5,5,1,4,3,2,2]=true := by decide +kernel
def node5380 : Tree := (.branch 5 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r1378)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r770))) (.bad r980))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r981)) (.bad r1591))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1170)) (.bad r1380)) (.bad r1186))) (.bad r1379)) (.bad r1590))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1171)) (.bad r984)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1189)) (.bad r1593))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1172)) (.bad r1381)) (.bad r1592))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r1395))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r778)) (.bad r1173)) (.bad r1595))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1174)) (.bad r986)) (.bad r1394)) (.bad r1596))) (.bad r985)) (.bad r1594))) (.bad r1393)) (.bad r1188))) (.bad r982)) (.bad r1185))
theorem valid5380 : node5380.valid ![0,5,5,2,0,0,0,0] ![0,5,5,6,4,3,2,1]=true := by decide +kernel
def node5381 : Tree := (.bad r1392)
theorem valid5381 : node5381.valid ![0,5,5,2,0,0,0,2] ![0,5,5,6,4,3,2,2]=true := by decide +kernel
def node5382 : Tree := .branch 7 2 node5380 node5381
theorem valid5382 : node5382.valid ![0,5,5,2,0,0,0,0] ![0,5,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5380,valid5381⟩
def node5383 : Tree := .branch 3 2 node5379 node5382
theorem valid5383 : node5383.valid ![0,5,5,1,0,0,0,0] ![0,5,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5379,valid5382⟩
def node5384 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r1797))) (.bad r1182)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r1589)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1800)) (.bad r1802))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1184)) (.bad r1391)) (.bad r1801))) (.bad r1578)) (.bad r1799)))
theorem valid5384 : node5384.valid ![0,6,5,1,0,0,0,0] ![0,6,5,1,3,2,2,2]=true := by decide +kernel
def node5385 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1590)) (.bad r1807)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1187)) (.bad r1806))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1378)) (.bad r1186))) (.bad r1591)) (.bad r1804))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1594)) (.bad r1596)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1593)) (.bad r1812))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r1381)) (.bad r1810)) (.bad r1813))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1595)) (.bad r1189)) (.bad r1592)) (.bad r1811))) (.bad r1809))) (.bad r1808)) (.bad r1392)) (.bad r1805))
theorem valid5385 : node5385.valid ![0,6,5,2,0,0,0,0] ![0,6,5,5,3,2,2,2]=true := by decide +kernel
def node5386 : Tree := .branch 3 2 node5384 node5385
theorem valid5386 : node5386.valid ![0,6,5,1,0,0,0,0] ![0,6,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5384,valid5385⟩
def node5387 : Tree := (.branch 1 8 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1797)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1181)) (.bad r1577))) (.bad r1390))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1802))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r2016))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1589)) (.bad r1800)) (.bad r1801))) (.bad r1799)) (.bad r2015))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2428))) (.branch 5 2 (.branch 1 10 .skip (.bad r2588)) (.bad r2015))) (.bad r2224))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r1802)) (.bad r2429))) (.bad r2223))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2427))) (.branch 1 9 (.branch 5 1 .skip (.bad r1801)) (.bad r2430))) (.bad r1797)) (.bad r2016)) (.bad r2221))) (.bad r2225)) (.bad r2222)))
theorem valid5387 : node5387.valid ![0,7,5,1,0,0,0,0] ![0,10,5,1,3,2,2,1]=true := by decide +kernel
def node5388 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1590)) (.bad r1807)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1806)) (.bad r2018))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1591)) (.bad r1804)) (.bad r2017))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r1812))) (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r1813))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1592)) (.bad r2020))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1593)) (.bad r1810)) (.bad r1811)) (.bad r2021))) (.bad r1809)) (.bad r2019))) (.branch 4 2 (.branch 5 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.branch 3 4 .skip (.bad r2433))) (.branch 1 9 (.branch 3 3 .skip (.bad r2230)) (.bad r2431))) (.branch 3 3 (.branch 7 1 (.branch 1 10 .skip (.bad r2590)) (.bad r1804)) (.bad r2231))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1806)) (.bad r2017)) (.bad r2232))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 1 9 (.branch 3 4 .skip (.bad r2021)) (.bad r2432))) (.bad r2018)) (.bad r2227)) (.bad r2228))) (.bad r2233)) (.bad r2226)) (.bad r2229))) (.bad r1808)) (.bad r1805))
theorem valid5388 : node5388.valid ![0,7,5,2,0,0,0,0] ![0,10,5,5,3,2,2,1]=true := by decide +kernel
def node5389 : Tree := .branch 3 2 node5387 node5388
theorem valid5389 : node5389.valid ![0,7,5,1,0,0,0,0] ![0,10,5,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5387,valid5388⟩
def node5390 : Tree := (.bad r2014)
theorem valid5390 : node5390.valid ![0,7,5,1,0,0,0,2] ![0,10,5,5,3,2,2,2]=true := by decide +kernel
def node5391 : Tree := .branch 7 2 node5389 node5390
theorem valid5391 : node5391.valid ![0,7,5,1,0,0,0,0] ![0,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5389,valid5390⟩
def node5392 : Tree := .branch 1 7 node5386 node5391
theorem valid5392 : node5392.valid ![0,6,5,1,0,0,0,0] ![0,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5386,valid5391⟩
def node5393 : Tree := (.bad r1814)
theorem valid5393 : node5393.valid ![0,6,5,6,0,0,0,0] ![0,10,5,6,3,2,2,2]=true := by decide +kernel
def node5394 : Tree := .branch 3 6 node5392 node5393
theorem valid5394 : node5394.valid ![0,6,5,1,0,0,0,0] ![0,10,5,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5392,valid5393⟩
def node5395 : Tree := (.bad r1803)
theorem valid5395 : node5395.valid ![0,6,5,1,4,0,0,0] ![0,10,5,6,4,2,2,2]=true := by decide +kernel
def node5396 : Tree := .branch 4 4 node5394 node5395
theorem valid5396 : node5396.valid ![0,6,5,1,0,0,0,0] ![0,10,5,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5394,valid5395⟩
def node5397 : Tree := (.bad r1798)
theorem valid5397 : node5397.valid ![0,6,5,1,0,3,0,0] ![0,10,5,6,4,3,2,2]=true := by decide +kernel
def node5398 : Tree := .branch 5 3 node5396 node5397
theorem valid5398 : node5398.valid ![0,6,5,1,0,0,0,0] ![0,10,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5396,valid5397⟩
def node5399 : Tree := .branch 1 6 node5383 node5398
theorem valid5399 : node5399.valid ![0,5,5,1,0,0,0,0] ![0,10,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5383,valid5398⟩

end
end Profile61

import Profile61Boxes40
import Profile61Boxes47
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows28
import Profile61Rows3
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4320 : Tree := .branch 3 10 node4318 node4319
theorem valid4320 : node4320.valid ![0,1,3,0,0,0,0,0] ![5,10,3,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4318,valid4319⟩
def node4321 : Tree := (.bad r722)
theorem valid4321 : node4321.valid ![0,1,3,0,7,0,0,0] ![5,10,3,10,7,5,4,3]=true := by decide +kernel
def node4322 : Tree := .branch 4 7 node4320 node4321
theorem valid4322 : node4322.valid ![0,1,3,0,0,0,0,0] ![5,10,3,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4320,valid4321⟩
def node4323 : Tree := .branch 1 1 node3611 node4322
theorem valid4323 : node4323.valid ![0,0,3,0,0,0,0,0] ![5,10,3,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3611,valid4322⟩
def node4324 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid4324 : node4324.valid ![0,0,4,0,0,0,0,0] ![0,0,4,0,0,5,4,3]=true := by decide +kernel
def node4325 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))) (.bad r287))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 4 (.branch 7 1 .skip (.bad r288)) (.bad r418))) (.bad r209)) (.bad r355)))) (.bad r287)))) (.bad r207)) (.bad r354)))
theorem valid4325 : node4325.valid ![1,0,4,0,0,0,0,0] ![5,0,4,0,0,5,4,3]=true := by decide +kernel
def node4326 : Tree := .branch 0 1 node4324 node4325
theorem valid4326 : node4326.valid ![0,0,4,0,0,0,0,0] ![5,0,4,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4324,valid4325⟩
def node4327 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r211))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r294)) (.bad r423))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r365))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r427))) (.branch 5 1 (.branch 7 1 .skip (.bad r297)) (.bad r426))) (.bad r363))) (.bad r425)) (.bad r424))) (.bad r361)) (.bad r422)))
theorem valid4327 : node4327.valid ![0,0,4,0,1,0,0,0] ![0,0,4,0,6,4,3,2]=true := by decide +kernel
def node4328 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r211))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r421))) (.bad r291)) (.bad r420))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r421))) (.bad r291)) (.bad r420)))) (.bad r357))))
theorem valid4328 : node4328.valid ![1,0,4,0,1,0,0,0] ![5,0,4,0,1,4,3,2]=true := by decide +kernel
def node4329 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r294)) (.bad r423))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r362))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r298))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r427))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r426))) (.bad r363))) (.bad r425)) (.bad r424)))
theorem valid4329 : node4329.valid ![1,0,4,0,2,0,0,0] ![1,0,4,0,6,3,2,2]=true := by decide +kernel
def node4330 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r215))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r423))) (.bad r360))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r423))) (.bad r360))))
theorem valid4330 : node4330.valid ![2,0,4,0,2,0,0,0] ![5,0,4,0,2,3,2,2]=true := by decide +kernel
def node4331 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r362))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r298)) (.bad r365)))) (.branch 4 5 (.branch 5 1 .skip (.bad r364)) (.bad r427))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r299)) (.bad r297)) (.bad r426))) (.bad r363))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r427))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r4386))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r426))) (.bad r363)) (.bad r4385)))) (.bad r425)) (.bad r424))
theorem valid4331 : node4331.valid ![2,0,4,0,3,0,0,0] ![5,0,4,0,6,3,2,2]=true := by decide +kernel
def node4332 : Tree := .branch 4 3 node4330 node4331
theorem valid4332 : node4332.valid ![2,0,4,0,2,0,0,0] ![5,0,4,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4330,valid4331⟩
def node4333 : Tree := .branch 0 2 node4329 node4332
theorem valid4333 : node4333.valid ![1,0,4,0,2,0,0,0] ![5,0,4,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4329,valid4332⟩
def node4334 : Tree := (.bad r361)
theorem valid4334 : node4334.valid ![1,0,4,0,2,4,0,0] ![5,0,4,0,6,4,2,2]=true := by decide +kernel
def node4335 : Tree := .branch 5 4 node4333 node4334
theorem valid4335 : node4335.valid ![1,0,4,0,2,0,0,0] ![5,0,4,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4333,valid4334⟩
def node4336 : Tree := (.bad r422)
theorem valid4336 : node4336.valid ![1,0,4,0,2,0,3,0] ![5,0,4,0,6,4,3,2]=true := by decide +kernel
def node4337 : Tree := .branch 6 3 node4335 node4336
theorem valid4337 : node4337.valid ![1,0,4,0,2,0,0,0] ![5,0,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4335,valid4336⟩
def node4338 : Tree := .branch 4 2 node4328 node4337
theorem valid4338 : node4338.valid ![1,0,4,0,1,0,0,0] ![5,0,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4328,valid4337⟩
def node4339 : Tree := .branch 0 1 node4327 node4338
theorem valid4339 : node4339.valid ![0,0,4,0,1,0,0,0] ![5,0,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4327,valid4338⟩
def node4340 : Tree := (.bad r292)
theorem valid4340 : node4340.valid ![0,0,4,0,1,5,0,0] ![5,0,4,0,6,5,3,2]=true := by decide +kernel
def node4341 : Tree := .branch 5 5 node4339 node4340
theorem valid4341 : node4341.valid ![0,0,4,0,1,0,0,0] ![5,0,4,0,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4339,valid4340⟩
def node4342 : Tree := (.bad r289)
theorem valid4342 : node4342.valid ![0,0,4,0,1,0,4,0] ![5,0,4,0,6,5,4,2]=true := by decide +kernel
def node4343 : Tree := .branch 6 4 node4341 node4342
theorem valid4343 : node4343.valid ![0,0,4,0,1,0,0,0] ![5,0,4,0,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4341,valid4342⟩
def node4344 : Tree := (.bad r419)
theorem valid4344 : node4344.valid ![0,0,4,0,1,0,0,3] ![5,0,4,0,6,5,4,3]=true := by decide +kernel
def node4345 : Tree := .branch 7 3 node4343 node4344
theorem valid4345 : node4345.valid ![0,0,4,0,1,0,0,0] ![5,0,4,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4343,valid4344⟩
def node4346 : Tree := .branch 4 1 node4326 node4345
theorem valid4346 : node4346.valid ![0,0,4,0,0,0,0,0] ![5,0,4,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4326,valid4345⟩
def node4347 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r302)) (.bad r430))) (.bad r368))) (.bad r225)) (.bad r429))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r228)) (.bad r304))) (.bad r371))) (.bad r432))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r434))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436))) (.branch 7 1 (.branch 4 5 (.branch 5 2 .skip (.bad r233)) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r435))) (.bad r306))) (.bad r433)) (.bad r303)))
theorem valid4347 : node4347.valid ![0,0,4,1,0,0,0,0] ![0,0,4,1,5,4,3,3]=true := by decide +kernel
def node4348 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r302)) (.bad r430))) (.bad r368))) (.bad r225)) (.bad r429))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r226))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r430))) (.bad r368))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r430))) (.bad r368)))) (.bad r225)) (.bad r429))))
theorem valid4348 : node4348.valid ![1,0,4,1,0,0,0,0] ![5,0,4,1,0,4,3,3]=true := by decide +kernel
def node4349 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r77)) (.bad r304))) (.bad r371))) (.bad r432))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r434))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r437))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r436))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r435))) (.bad r306)))
theorem valid4349 : node4349.valid ![1,0,4,1,1,0,0,0] ![1,0,4,1,5,3,3,2]=true := by decide +kernel
def node4350 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r228)) (.bad r371))) (.bad r432))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r432))))
theorem valid4350 : node4350.valid ![2,0,4,1,1,0,0,0] ![5,0,4,1,1,3,3,2]=true := by decide +kernel
def node4351 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r434))) (.bad r231)) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r375))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r436))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r376)) (.bad r374))) (.bad r309)) (.bad r308)) (.bad r435)))
theorem valid4351 : node4351.valid ![2,0,4,1,2,0,0,0] ![2,0,4,1,5,3,2,2]=true := by decide +kernel
def node4352 : Tree := (.branch 5 3 (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r307))) (.branch 6 1 (.branch 7 1 .skip (.bad r373)) (.bad r434))) (.bad r231)) (.bad r372))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r437)))) (.branch 4 4 (.branch 5 1 .skip (.bad r436)) (.bad r4389))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r4388))) (.bad r308)) (.bad r435))) (.bad r4387))
theorem valid4352 : node4352.valid ![3,0,4,1,2,0,0,0] ![5,0,4,1,5,3,2,2]=true := by decide +kernel
def node4353 : Tree := .branch 0 3 node4351 node4352
theorem valid4353 : node4353.valid ![2,0,4,1,2,0,0,0] ![5,0,4,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4351,valid4352⟩
def node4354 : Tree := (.bad r306)
theorem valid4354 : node4354.valid ![2,0,4,1,2,0,3,0] ![5,0,4,1,5,3,3,2]=true := by decide +kernel
def node4355 : Tree := .branch 6 3 node4353 node4354
theorem valid4355 : node4355.valid ![2,0,4,1,2,0,0,0] ![5,0,4,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4353,valid4354⟩
def node4356 : Tree := .branch 4 2 node4350 node4355
theorem valid4356 : node4356.valid ![2,0,4,1,1,0,0,0] ![5,0,4,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4350,valid4355⟩
def node4357 : Tree := .branch 0 2 node4349 node4356
theorem valid4357 : node4357.valid ![1,0,4,1,1,0,0,0] ![5,0,4,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4349,valid4356⟩
def node4358 : Tree := (.bad r433)
theorem valid4358 : node4358.valid ![1,0,4,1,1,4,0,0] ![5,0,4,1,5,4,3,2]=true := by decide +kernel
def node4359 : Tree := .branch 5 4 node4357 node4358
theorem valid4359 : node4359.valid ![1,0,4,1,1,0,0,0] ![5,0,4,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4357,valid4358⟩
def node4360 : Tree := (.bad r303)
theorem valid4360 : node4360.valid ![1,0,4,1,1,0,0,3] ![5,0,4,1,5,4,3,3]=true := by decide +kernel
def node4361 : Tree := .branch 7 3 node4359 node4360
theorem valid4361 : node4361.valid ![1,0,4,1,1,0,0,0] ![5,0,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4359,valid4360⟩
def node4362 : Tree := .branch 4 1 node4348 node4361
theorem valid4362 : node4362.valid ![1,0,4,1,0,0,0,0] ![5,0,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4348,valid4361⟩
def node4363 : Tree := .branch 0 1 node4347 node4362
theorem valid4363 : node4363.valid ![0,0,4,1,0,0,0,0] ![5,0,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4347,valid4362⟩
def node4364 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r439))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r440))) (.bad r239)) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r442))) (.bad r316)) (.bad r441))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r243))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r443))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r445))) (.branch 4 4 (.branch 6 1 .skip (.bad r384)) (.bad r446))) (.bad r319)) (.bad r444))) (.bad r383)) (.bad r382))) (.bad r317)) (.bad r380)))
theorem valid4364 : node4364.valid ![0,0,4,2,0,0,0,0] ![0,0,4,2,5,4,3,2]=true := by decide +kernel
def node4365 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r440))) (.bad r239)) (.bad r378))) (.bad r313)))
theorem valid4365 : node4365.valid ![1,0,4,2,0,0,0,0] ![1,0,4,2,0,4,3,2]=true := by decide +kernel
def node4366 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r440))) (.bad r239)) (.bad r378))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r314))) (.branch 6 1 (.branch 7 1 .skip (.bad r379)) (.bad r440))) (.bad r239)) (.bad r378))))) (.bad r4390))) (.bad r313)))
theorem valid4366 : node4366.valid ![2,0,4,2,0,0,0,0] ![5,0,4,2,0,4,3,2]=true := by decide +kernel
def node4367 : Tree := .branch 0 2 node4365 node4366
theorem valid4367 : node4367.valid ![1,0,4,2,0,0,0,0] ![5,0,4,2,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4365,valid4366⟩
def node4368 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r442))) (.bad r316)) (.bad r441))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r443))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r445))) (.branch 4 4 (.branch 7 1 .skip (.bad r320)) (.bad r446))) (.bad r319)) (.bad r444))) (.bad r383)) (.bad r382)))
theorem valid4368 : node4368.valid ![1,0,4,2,1,0,0,0] ![1,0,4,2,5,3,2,2]=true := by decide +kernel
def node4369 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r442))) (.bad r316)) (.bad r441))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r319)) (.bad r384)) (.bad r445))) (.bad r444))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r244)) (.bad r320))) (.bad r385)) (.bad r443))) (.bad r383)) (.bad r382)))
theorem valid4369 : node4369.valid ![2,0,4,2,1,0,0,0] ![2,0,4,2,4,3,2,2]=true := by decide +kernel
def node4370 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r442))) (.branch 5 2 (.branch 7 1 .skip (.bad r381)) (.bad r4391))) (.bad r316)) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r444)) (.bad r446)))) (.branch 5 1 (.branch 4 4 .skip (.bad r385)) (.bad r4393))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r384))) (.bad r445)) (.bad r443))) (.bad r383)) (.bad r382)) (.bad r4392)))
theorem valid4370 : node4370.valid ![3,0,4,2,1,0,0,0] ![5,0,4,2,4,3,2,2]=true := by decide +kernel
def node4371 : Tree := .branch 0 3 node4369 node4370
theorem valid4371 : node4371.valid ![2,0,4,2,1,0,0,0] ![5,0,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4369,valid4370⟩
def node4372 : Tree := (.bad r3549)
theorem valid4372 : node4372.valid ![2,0,4,2,5,0,0,0] ![5,0,4,2,5,3,2,2]=true := by decide +kernel
def node4373 : Tree := .branch 4 5 node4371 node4372
theorem valid4373 : node4373.valid ![2,0,4,2,1,0,0,0] ![5,0,4,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4371,valid4372⟩
def node4374 : Tree := .branch 0 2 node4368 node4373
theorem valid4374 : node4374.valid ![1,0,4,2,1,0,0,0] ![5,0,4,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4368,valid4373⟩
def node4375 : Tree := (.bad r317)
theorem valid4375 : node4375.valid ![1,0,4,2,1,4,0,0] ![5,0,4,2,5,4,2,2]=true := by decide +kernel
def node4376 : Tree := .branch 5 4 node4374 node4375
theorem valid4376 : node4376.valid ![1,0,4,2,1,0,0,0] ![5,0,4,2,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4374,valid4375⟩
def node4377 : Tree := (.bad r380)
theorem valid4377 : node4377.valid ![1,0,4,2,1,0,3,0] ![5,0,4,2,5,4,3,2]=true := by decide +kernel
def node4378 : Tree := .branch 6 3 node4376 node4377
theorem valid4378 : node4378.valid ![1,0,4,2,1,0,0,0] ![5,0,4,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4376,valid4377⟩
def node4379 : Tree := .branch 4 1 node4367 node4378
theorem valid4379 : node4379.valid ![1,0,4,2,0,0,0,0] ![5,0,4,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4367,valid4378⟩
def node4380 : Tree := .branch 0 1 node4364 node4379
theorem valid4380 : node4380.valid ![0,0,4,2,0,0,0,0] ![5,0,4,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4364,valid4379⟩
def node4381 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r249))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r448))) (.bad r388))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r390))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r453)) (.bad r454))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392)) (.bad r451))) (.bad r391)) (.bad r452))) (.bad r450)) (.bad r449)))
theorem valid4381 : node4381.valid ![0,0,4,3,0,0,0,0] ![0,0,4,3,4,3,2,2]=true := by decide +kernel
def node4382 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r448))) (.bad r388))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r324))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r454))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r393)) (.bad r392)) (.bad r451))) (.bad r391)) (.bad r452))) (.bad r450)) (.bad r449)))
theorem valid4382 : node4382.valid ![1,0,4,3,0,0,0,0] ![1,0,4,3,4,3,2,2]=true := by decide +kernel
def node4383 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 6 1 (.branch 5 3 .skip (.bad r250)) (.bad r448))) (.bad r388))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r250))) (.branch 7 1 (.branch 5 3 .skip (.bad r323)) (.bad r448))) (.bad r388)) (.bad r4394))))
theorem valid4383 : node4383.valid ![2,0,4,3,0,0,0,0] ![5,0,4,3,0,3,2,2]=true := by decide +kernel
def node4384 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r454))) (.branch 4 3 (.branch 7 1 .skip (.bad r392)) (.bad r3550))) (.bad r391)) (.bad r452))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r4396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r453))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r454))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r392)) (.bad r451)) (.bad r3550))) (.bad r391)) (.bad r452)))) (.bad r450)) (.bad r449))
theorem valid4384 : node4384.valid ![2,0,4,3,1,0,0,0] ![5,0,4,3,4,3,2,2]=true := by decide +kernel
def node4385 : Tree := .branch 4 1 node4383 node4384
theorem valid4385 : node4385.valid ![2,0,4,3,0,0,0,0] ![5,0,4,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4383,valid4384⟩
def node4386 : Tree := .branch 0 2 node4382 node4385
theorem valid4386 : node4386.valid ![1,0,4,3,0,0,0,0] ![5,0,4,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4382,valid4385⟩
def node4387 : Tree := .branch 0 1 node4381 node4386
theorem valid4387 : node4387.valid ![0,0,4,3,0,0,0,0] ![5,0,4,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4381,valid4386⟩
def node4388 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r259)) (.bad r396))) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r398))) (.branch 4 2 (.branch 5 1 .skip (.bad r458)) (.bad r460))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r459))) (.bad r331)) (.bad r457)))
theorem valid4388 : node4388.valid ![0,0,4,4,0,0,0,0] ![0,0,4,4,3,2,2,2]=true := by decide +kernel
def node4389 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r465))) (.branch 5 1 (.branch 4 2 .skip (.bad r405)) (.bad r464))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r403))) (.bad r406)) (.bad r462))) (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r468))) (.branch 4 1 (.branch 7 1 .skip (.bad r408)) (.bad r469))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 9 .skip (.branch 5 1 .skip (.bad r351))) (.branch 5 1 (.branch 3 9 .skip (.bad r352)) (.bad r412))) (.bad r413)) (.bad r470)) (.bad r471))) (.bad r467))) (.bad r466)) (.bad r401)) (.bad r463))
theorem valid4389 : node4389.valid ![0,0,4,5,0,0,0,0] ![0,0,4,9,3,2,2,2]=true := by decide +kernel
def node4390 : Tree := .branch 3 5 node4388 node4389
theorem valid4390 : node4390.valid ![0,0,4,4,0,0,0,0] ![0,0,4,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4388,valid4389⟩
def node4391 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r398)) (.bad r400)))) (.branch 4 2 (.branch 5 1 .skip (.bad r458)) (.bad r460))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r459))) (.bad r331)) (.bad r457)))
theorem valid4391 : node4391.valid ![1,0,4,4,0,0,0,0] ![1,0,4,4,3,2,2,2]=true := by decide +kernel
def node4392 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r259)) (.bad r330)) (.bad r396))) (.bad r395))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r3552))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r400)) (.bad r458)) (.bad r459))) (.bad r331)) (.bad r457)) (.bad r3551))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r460))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r3552))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r400)) (.bad r458)) (.bad r459))) (.bad r457)) (.bad r3551))) (.bad r4397)))
theorem valid4392 : node4392.valid ![2,0,4,4,0,0,0,0] ![5,0,4,4,3,2,2,2]=true := by decide +kernel
def node4393 : Tree := .branch 0 2 node4391 node4392
theorem valid4393 : node4393.valid ![1,0,4,4,0,0,0,0] ![5,0,4,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4391,valid4392⟩
def node4394 : Tree := (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r404))) (.branch 5 1 (.branch 4 2 .skip (.bad r405)) (.bad r464))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r336)) (.bad r403))) (.bad r406)) (.bad r462))) (.branch 4 2 (.branch 5 2 (.branch 3 7 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r341))) (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409))) (.branch 5 1 (.branch 7 1 .skip (.bad r410)) (.bad r469))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 4 1 .skip (.bad r352))) (.bad r470)) (.bad r471)) (.bad r2607))) (.bad r467)) (.bad r2606)))
theorem valid4394 : node4394.valid ![1,0,4,5,0,0,0,0] ![1,0,4,9,2,2,1,1]=true := by decide +kernel
def node4395 : Tree := (.branch 0 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r465)))) (.branch 4 1 (.branch 5 1 .skip (.bad r464)) (.bad r3554))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r462)) (.bad r3553))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r465)))) (.branch 4 1 (.branch 5 1 .skip (.bad r464)) (.bad r3554))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r462)) (.bad r3553))))
theorem valid4395 : node4395.valid ![2,0,4,5,0,0,0,0] ![5,0,4,5,2,2,1,1]=true := by decide +kernel
def node4396 : Tree := (.branch 4 2 (.branch 5 2 (.branch 0 3 (.branch 3 7 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r341))) (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r410)) (.bad r468)) (.bad r469))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 8 .skip (.bad r2605))) (.bad r470)) (.bad r471)) (.bad r2607))) (.branch 3 9 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r470))) (.branch 3 7 (.branch 7 1 .skip (.bad r341)) (.bad r471))) (.branch 3 7 (.branch 6 1 (.branch 7 1 .skip (.bad r408)) (.bad r409)) (.bad r2607))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r2605)) (.bad r410)) (.bad r468)) (.bad r469))) (.bad r4398))) (.bad r467)) (.bad r2606))
theorem valid4396 : node4396.valid ![2,0,4,6,0,0,0,0] ![5,0,4,9,2,2,1,1]=true := by decide +kernel
def node4397 : Tree := .branch 3 6 node4395 node4396
theorem valid4397 : node4397.valid ![2,0,4,5,0,0,0,0] ![5,0,4,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4395,valid4396⟩
def node4398 : Tree := .branch 0 2 node4394 node4397
theorem valid4398 : node4398.valid ![1,0,4,5,0,0,0,0] ![5,0,4,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4394,valid4397⟩
def node4399 : Tree := (.bad r466)
theorem valid4399 : node4399.valid ![1,0,4,5,3,0,0,0] ![5,0,4,9,3,2,1,1]=true := by decide +kernel
def node4400 : Tree := .branch 4 3 node4398 node4399
theorem valid4400 : node4400.valid ![1,0,4,5,0,0,0,0] ![5,0,4,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4398,valid4399⟩
def node4401 : Tree := (.bad r401)
theorem valid4401 : node4401.valid ![1,0,4,5,0,0,0,2] ![5,0,4,9,3,2,1,2]=true := by decide +kernel
def node4402 : Tree := .branch 7 2 node4400 node4401
theorem valid4402 : node4402.valid ![1,0,4,5,0,0,0,0] ![5,0,4,9,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4400,valid4401⟩
def node4403 : Tree := (.bad r463)
theorem valid4403 : node4403.valid ![1,0,4,5,0,0,2,0] ![5,0,4,9,3,2,2,2]=true := by decide +kernel
def node4404 : Tree := .branch 6 2 node4402 node4403
theorem valid4404 : node4404.valid ![1,0,4,5,0,0,0,0] ![5,0,4,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4402,valid4403⟩
def node4405 : Tree := .branch 3 5 node4393 node4404
theorem valid4405 : node4405.valid ![1,0,4,4,0,0,0,0] ![5,0,4,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4393,valid4404⟩
def node4406 : Tree := .branch 0 1 node4390 node4405
theorem valid4406 : node4406.valid ![0,0,4,4,0,0,0,0] ![5,0,4,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4390,valid4405⟩
def node4407 : Tree := (.bad r461)
theorem valid4407 : node4407.valid ![0,0,4,4,4,0,0,0] ![5,0,4,9,4,2,2,2]=true := by decide +kernel
def node4408 : Tree := .branch 4 4 node4406 node4407
theorem valid4408 : node4408.valid ![0,0,4,4,0,0,0,0] ![5,0,4,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4406,valid4407⟩
def node4409 : Tree := (.bad r456)
theorem valid4409 : node4409.valid ![0,0,4,4,0,3,0,0] ![5,0,4,9,4,3,2,2]=true := by decide +kernel

end
end Profile61

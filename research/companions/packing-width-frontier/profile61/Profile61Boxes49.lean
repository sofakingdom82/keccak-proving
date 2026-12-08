import Profile61Boxes48
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows29
import Profile61Rows3
import Profile61Rows32
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4410 : Tree := .branch 5 3 node4408 node4409
theorem valid4410 : node4410.valid ![0,0,4,4,0,0,0,0] ![5,0,4,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4408,valid4409⟩
def node4411 : Tree := .branch 3 4 node4387 node4410
theorem valid4411 : node4411.valid ![0,0,4,3,0,0,0,0] ![5,0,4,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4387,valid4410⟩
def node4412 : Tree := (.bad r394)
theorem valid4412 : node4412.valid ![0,0,4,3,5,0,0,0] ![5,0,4,9,5,3,2,2]=true := by decide +kernel
def node4413 : Tree := .branch 4 5 node4411 node4412
theorem valid4413 : node4413.valid ![0,0,4,3,0,0,0,0] ![5,0,4,9,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4411,valid4412⟩
def node4414 : Tree := (.bad r389)
theorem valid4414 : node4414.valid ![0,0,4,3,0,4,0,0] ![5,0,4,9,5,4,2,2]=true := by decide +kernel
def node4415 : Tree := .branch 5 4 node4413 node4414
theorem valid4415 : node4415.valid ![0,0,4,3,0,0,0,0] ![5,0,4,9,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4413,valid4414⟩
def node4416 : Tree := (.bad r447)
theorem valid4416 : node4416.valid ![0,0,4,3,0,0,3,0] ![5,0,4,9,5,4,3,2]=true := by decide +kernel
def node4417 : Tree := .branch 6 3 node4415 node4416
theorem valid4417 : node4417.valid ![0,0,4,3,0,0,0,0] ![5,0,4,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4415,valid4416⟩
def node4418 : Tree := .branch 3 3 node4380 node4417
theorem valid4418 : node4418.valid ![0,0,4,2,0,0,0,0] ![5,0,4,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4380,valid4417⟩
def node4419 : Tree := (.bad r377)
theorem valid4419 : node4419.valid ![0,0,4,2,0,0,0,3] ![5,0,4,9,5,4,3,3]=true := by decide +kernel
def node4420 : Tree := .branch 7 3 node4418 node4419
theorem valid4420 : node4420.valid ![0,0,4,2,0,0,0,0] ![5,0,4,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4418,valid4419⟩
def node4421 : Tree := .branch 3 2 node4363 node4420
theorem valid4421 : node4421.valid ![0,0,4,1,0,0,0,0] ![5,0,4,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4363,valid4420⟩
def node4422 : Tree := (.bad r438)
theorem valid4422 : node4422.valid ![0,0,4,1,6,0,0,0] ![5,0,4,9,6,4,3,3]=true := by decide +kernel
def node4423 : Tree := .branch 4 6 node4421 node4422
theorem valid4423 : node4423.valid ![0,0,4,1,0,0,0,0] ![5,0,4,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4421,valid4422⟩
def node4424 : Tree := (.bad r369)
theorem valid4424 : node4424.valid ![0,0,4,1,0,5,0,0] ![5,0,4,9,6,5,3,3]=true := by decide +kernel
def node4425 : Tree := .branch 5 5 node4423 node4424
theorem valid4425 : node4425.valid ![0,0,4,1,0,0,0,0] ![5,0,4,9,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4423,valid4424⟩
def node4426 : Tree := (.bad r366)
theorem valid4426 : node4426.valid ![0,0,4,1,0,0,4,0] ![5,0,4,9,6,5,4,3]=true := by decide +kernel
def node4427 : Tree := .branch 6 4 node4425 node4426
theorem valid4427 : node4427.valid ![0,0,4,1,0,0,0,0] ![5,0,4,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4425,valid4426⟩
def node4428 : Tree := .branch 3 1 node4346 node4427
theorem valid4428 : node4428.valid ![0,0,4,0,0,0,0,0] ![5,0,4,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4346,valid4427⟩
def node4429 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid4429 : node4429.valid ![0,1,4,0,0,0,0,0] ![0,1,4,0,0,5,4,3]=true := by decide +kernel
def node4430 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r286)) (.bad r416))))
theorem valid4430 : node4430.valid ![1,1,4,0,0,0,0,0] ![5,1,4,0,0,0,4,3]=true := by decide +kernel
def node4431 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))) (.bad r287)))
theorem valid4431 : node4431.valid ![1,1,4,0,0,1,0,0] ![1,1,4,0,0,5,3,2]=true := by decide +kernel
def node4432 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))) (.branch 5 5 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r288))) (.branch 6 1 (.branch 7 1 .skip (.bad r356)) (.bad r418))) (.bad r209)) (.bad r355))))) (.bad r4476))) (.bad r287)))
theorem valid4432 : node4432.valid ![2,1,4,0,0,1,0,0] ![5,1,4,0,0,5,3,2]=true := by decide +kernel
def node4433 : Tree := .branch 0 2 node4431 node4432
theorem valid4433 : node4433.valid ![1,1,4,0,0,1,0,0] ![5,1,4,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4431,valid4432⟩
def node4434 : Tree := (.bad r207)
theorem valid4434 : node4434.valid ![1,1,4,0,0,1,4,0] ![5,1,4,0,0,5,4,2]=true := by decide +kernel
def node4435 : Tree := .branch 6 4 node4433 node4434
theorem valid4435 : node4435.valid ![1,1,4,0,0,1,0,0] ![5,1,4,0,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4433,valid4434⟩
def node4436 : Tree := (.bad r354)
theorem valid4436 : node4436.valid ![1,1,4,0,0,1,0,3] ![5,1,4,0,0,5,4,3]=true := by decide +kernel
def node4437 : Tree := .branch 7 3 node4435 node4436
theorem valid4437 : node4437.valid ![1,1,4,0,0,1,0,0] ![5,1,4,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4435,valid4436⟩
def node4438 : Tree := .branch 5 1 node4430 node4437
theorem valid4438 : node4438.valid ![1,1,4,0,0,0,0,0] ![5,1,4,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4430,valid4437⟩
def node4439 : Tree := .branch 0 1 node4429 node4438
theorem valid4439 : node4439.valid ![0,1,4,0,0,0,0,0] ![5,1,4,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4429,valid4438⟩
def node4440 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r211))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r421))) (.bad r291)) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r215))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r423))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r362))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r427)) (.bad r740))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r426))) (.bad r363)) (.bad r739))) (.bad r425)) (.bad r424))) (.bad r361)) (.bad r422)))
theorem valid4440 : node4440.valid ![0,1,4,0,1,0,0,0] ![0,1,4,0,6,4,3,2]=true := by decide +kernel
def node4441 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r421))) (.bad r291)) (.bad r420))) (.bad r357))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r213))) (.bad r421))) (.bad r291)) (.bad r420))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r421))) (.branch 5 3 (.branch 7 1 .skip (.bad r358)) (.bad r4477))) (.bad r291)) (.bad r420)))) (.bad r357))))
theorem valid4441 : node4441.valid ![1,1,4,0,1,0,0,0] ![5,1,4,0,1,4,3,2]=true := by decide +kernel
def node4442 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r423))) (.bad r360))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r295))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r740))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r365)) (.bad r364)) (.bad r426))) (.bad r363)) (.bad r739))) (.bad r425)) (.bad r424)))
theorem valid4442 : node4442.valid ![1,1,4,0,2,0,0,0] ![1,1,4,0,6,3,2,2]=true := by decide +kernel
def node4443 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r215)) (.bad r294)))) (.branch 6 1 (.branch 5 3 .skip (.bad r216)) (.bad r423))) (.bad r360))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r216))) (.branch 7 1 (.branch 5 3 .skip (.bad r294)) (.bad r423))) (.bad r360)) (.bad r4478))))
theorem valid4443 : node4443.valid ![2,1,4,0,2,0,0,0] ![5,1,4,0,2,3,2,2]=true := by decide +kernel
def node4444 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r218))) (.bad r296))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r740))) (.branch 4 5 (.branch 7 1 .skip (.bad r364)) (.bad r3644))) (.bad r363)) (.bad r739))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r4480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r427))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r740))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r364)) (.bad r426)) (.bad r3644))) (.bad r363)) (.bad r739)))) (.bad r425)) (.bad r424))
theorem valid4444 : node4444.valid ![2,1,4,0,3,0,0,0] ![5,1,4,0,6,3,2,2]=true := by decide +kernel
def node4445 : Tree := .branch 4 3 node4443 node4444
theorem valid4445 : node4445.valid ![2,1,4,0,2,0,0,0] ![5,1,4,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4443,valid4444⟩
def node4446 : Tree := .branch 0 2 node4442 node4445
theorem valid4446 : node4446.valid ![1,1,4,0,2,0,0,0] ![5,1,4,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4442,valid4445⟩
def node4447 : Tree := (.bad r361)
theorem valid4447 : node4447.valid ![1,1,4,0,2,4,0,0] ![5,1,4,0,6,4,2,2]=true := by decide +kernel
def node4448 : Tree := .branch 5 4 node4446 node4447
theorem valid4448 : node4448.valid ![1,1,4,0,2,0,0,0] ![5,1,4,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4446,valid4447⟩
def node4449 : Tree := (.bad r422)
theorem valid4449 : node4449.valid ![1,1,4,0,2,0,3,0] ![5,1,4,0,6,4,3,2]=true := by decide +kernel
def node4450 : Tree := .branch 6 3 node4448 node4449
theorem valid4450 : node4450.valid ![1,1,4,0,2,0,0,0] ![5,1,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4448,valid4449⟩
def node4451 : Tree := .branch 4 2 node4441 node4450
theorem valid4451 : node4451.valid ![1,1,4,0,1,0,0,0] ![5,1,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4441,valid4450⟩
def node4452 : Tree := .branch 0 1 node4440 node4451
theorem valid4452 : node4452.valid ![0,1,4,0,1,0,0,0] ![5,1,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4440,valid4451⟩
def node4453 : Tree := (.bad r292)
theorem valid4453 : node4453.valid ![0,1,4,0,1,5,0,0] ![5,1,4,0,6,5,3,2]=true := by decide +kernel
def node4454 : Tree := .branch 5 5 node4452 node4453
theorem valid4454 : node4454.valid ![0,1,4,0,1,0,0,0] ![5,1,4,0,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4452,valid4453⟩
def node4455 : Tree := (.bad r289)
theorem valid4455 : node4455.valid ![0,1,4,0,1,0,4,0] ![5,1,4,0,6,5,4,2]=true := by decide +kernel
def node4456 : Tree := .branch 6 4 node4454 node4455
theorem valid4456 : node4456.valid ![0,1,4,0,1,0,0,0] ![5,1,4,0,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4454,valid4455⟩
def node4457 : Tree := (.bad r419)
theorem valid4457 : node4457.valid ![0,1,4,0,1,0,0,3] ![5,1,4,0,6,5,4,3]=true := by decide +kernel
def node4458 : Tree := .branch 7 3 node4456 node4457
theorem valid4458 : node4458.valid ![0,1,4,0,1,0,0,0] ![5,1,4,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4456,valid4457⟩
def node4459 : Tree := .branch 4 1 node4439 node4458
theorem valid4459 : node4459.valid ![0,1,4,0,0,0,0,0] ![5,1,4,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4439,valid4458⟩
def node4460 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r226))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r430))) (.bad r368))) (.bad r225)) (.bad r429))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r228)) (.bad r371))) (.bad r432))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r231)) (.bad r373))) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r375))) (.branch 4 4 (.branch 5 1 .skip (.bad r436)) (.bad r743))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r742))) (.bad r308)) (.bad r435))) (.bad r306)) (.bad r741))) (.bad r433)) (.bad r303)))
theorem valid4460 : node4460.valid ![0,1,4,1,0,0,0,0] ![0,1,4,1,5,4,3,3]=true := by decide +kernel
def node4461 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r430))) (.bad r368))) (.bad r225)) (.bad r429))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r430))) (.bad r368))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r227))) (.branch 7 1 (.branch 5 4 .skip (.bad r302)) (.bad r430))) (.bad r368)) (.bad r4481)))) (.bad r225)) (.bad r429))))
theorem valid4461 : node4461.valid ![1,1,4,1,0,0,0,0] ![5,1,4,1,0,4,3,3]=true := by decide +kernel
def node4462 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r304))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r432))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r437)))) (.branch 4 4 (.branch 5 1 .skip (.bad r436)) (.bad r743))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r742))) (.bad r308)) (.bad r435))) (.bad r306)) (.bad r741)))
theorem valid4462 : node4462.valid ![1,1,4,1,1,0,0,0] ![1,1,4,1,5,3,3,2]=true := by decide +kernel
def node4463 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r432))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r4484))) (.bad r432))) (.bad r4483)))
theorem valid4463 : node4463.valid ![2,1,4,1,1,0,0,0] ![5,1,4,1,1,3,3,2]=true := by decide +kernel
def node4464 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r3646))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436)) (.bad r742))) (.bad r308)) (.bad r435)) (.bad r3645))) (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r743))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r3646))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436)) (.bad r742))) (.bad r435)) (.bad r3645))) (.bad r4485))) (.bad r306)) (.bad r741))
theorem valid4464 : node4464.valid ![2,1,4,1,2,0,0,0] ![5,1,4,1,5,3,3,2]=true := by decide +kernel
def node4465 : Tree := .branch 4 2 node4463 node4464
theorem valid4465 : node4465.valid ![2,1,4,1,1,0,0,0] ![5,1,4,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4463,valid4464⟩
def node4466 : Tree := .branch 0 2 node4462 node4465
theorem valid4466 : node4466.valid ![1,1,4,1,1,0,0,0] ![5,1,4,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4462,valid4465⟩
def node4467 : Tree := (.bad r433)
theorem valid4467 : node4467.valid ![1,1,4,1,1,4,0,0] ![5,1,4,1,5,4,3,2]=true := by decide +kernel
def node4468 : Tree := .branch 5 4 node4466 node4467
theorem valid4468 : node4468.valid ![1,1,4,1,1,0,0,0] ![5,1,4,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4466,valid4467⟩
def node4469 : Tree := (.bad r303)
theorem valid4469 : node4469.valid ![1,1,4,1,1,0,0,3] ![5,1,4,1,5,4,3,3]=true := by decide +kernel
def node4470 : Tree := .branch 7 3 node4468 node4469
theorem valid4470 : node4470.valid ![1,1,4,1,1,0,0,0] ![5,1,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4468,valid4469⟩
def node4471 : Tree := .branch 4 1 node4461 node4470
theorem valid4471 : node4471.valid ![1,1,4,1,0,0,0,0] ![5,1,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4461,valid4470⟩
def node4472 : Tree := .branch 0 1 node4460 node4471
theorem valid4472 : node4472.valid ![0,1,4,1,0,0,0,0] ![5,1,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4460,valid4471⟩
def node4473 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r239)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r442)) (.bad r745))) (.bad r316)) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r446))) (.branch 5 1 (.branch 4 4 .skip (.bad r385)) (.bad r747))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r384))) (.bad r445)) (.bad r443))) (.bad r383)) (.bad r382)) (.bad r746))) (.bad r380)))
theorem valid4473 : node4473.valid ![0,1,4,2,0,0,0,0] ![0,1,4,2,4,3,3,2]=true := by decide +kernel
def node4474 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r442)) (.bad r745))) (.bad r316)) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r444))) (.branch 5 1 (.branch 4 4 .skip (.bad r385)) (.bad r747))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r318)) (.bad r384))) (.bad r445)) (.bad r443))) (.bad r383)) (.bad r382)) (.bad r746))) (.bad r380)))
theorem valid4474 : node4474.valid ![1,1,4,2,0,0,0,0] ![1,1,4,2,4,3,3,2]=true := by decide +kernel
def node4475 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r439)))) (.bad r4486))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r4487))))
theorem valid4475 : node4475.valid ![2,1,4,2,0,0,0,0] ![5,1,4,2,0,3,3,2]=true := by decide +kernel
def node4476 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r444)) (.bad r446)))) (.branch 4 3 (.branch 5 1 .skip (.bad r747)) (.bad r3649))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r3648))) (.bad r382)) (.bad r746)))
theorem valid4476 : node4476.valid ![2,1,4,2,1,0,0,0] ![2,1,4,2,4,2,2,2]=true := by decide +kernel
def node4477 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r381))) (.branch 6 1 (.branch 7 1 .skip (.bad r442)) (.bad r745))) (.bad r316)) (.bad r441))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.bad r6494)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r444)) (.bad r446)))) (.branch 4 3 (.branch 5 1 .skip (.bad r747)) (.bad r3649))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r3648))) (.bad r382)) (.bad r746)))
theorem valid4477 : node4477.valid ![3,1,4,2,1,0,0,0] ![5,1,4,2,4,2,2,2]=true := by decide +kernel
def node4478 : Tree := .branch 0 3 node4476 node4477
theorem valid4478 : node4478.valid ![2,1,4,2,1,0,0,0] ![5,1,4,2,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4476,valid4477⟩
def node4479 : Tree := (.bad r380)
theorem valid4479 : node4479.valid ![2,1,4,2,1,0,3,0] ![5,1,4,2,4,2,3,2]=true := by decide +kernel
def node4480 : Tree := .branch 6 3 node4478 node4479
theorem valid4480 : node4480.valid ![2,1,4,2,1,0,0,0] ![5,1,4,2,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4478,valid4479⟩
def node4481 : Tree := (.bad r3647)
theorem valid4481 : node4481.valid ![2,1,4,2,1,3,0,0] ![5,1,4,2,4,3,3,2]=true := by decide +kernel
def node4482 : Tree := .branch 5 3 node4480 node4481
theorem valid4482 : node4482.valid ![2,1,4,2,1,0,0,0] ![5,1,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4480,valid4481⟩
def node4483 : Tree := .branch 4 1 node4475 node4482
theorem valid4483 : node4483.valid ![2,1,4,2,0,0,0,0] ![5,1,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4475,valid4482⟩
def node4484 : Tree := .branch 0 2 node4474 node4483
theorem valid4484 : node4484.valid ![1,1,4,2,0,0,0,0] ![5,1,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4474,valid4483⟩
def node4485 : Tree := .branch 0 1 node4473 node4484
theorem valid4485 : node4485.valid ![0,1,4,2,0,0,0,0] ![5,1,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4473,valid4484⟩
def node4486 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r387))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r750))) (.bad r388)) (.bad r749))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 6 1 (.branch 5 2 .skip (.bad r325)) (.bad r751))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r256))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r454))) (.branch 4 3 (.branch 7 1 .skip (.bad r392)) (.bad r752))) (.bad r391)) (.bad r452))) (.bad r450)) (.bad r449)))
theorem valid4486 : node4486.valid ![0,1,4,3,0,0,0,0] ![0,1,4,3,4,3,2,2]=true := by decide +kernel
def node4487 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r395))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r755))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r400)) (.bad r458)) (.bad r459))) (.bad r457)) (.bad r754))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r404)) (.bad r465)))) (.branch 4 1 (.branch 5 1 .skip (.bad r464)) (.bad r757))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r462)) (.bad r756))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.bad r758))) (.branch 3 7 (.branch 4 1 .skip (.bad r410)) (.bad r470))) (.branch 3 7 (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r468)) (.bad r471))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.bad r415)) (.bad r408)) (.bad r409)) (.bad r469))) (.bad r467))) (.bad r466)) (.bad r463))) (.bad r461)) (.bad r456)) (.bad r753))
theorem valid4487 : node4487.valid ![0,1,4,4,0,0,0,0] ![0,1,4,8,4,3,2,2]=true := by decide +kernel
def node4488 : Tree := .branch 3 4 node4486 node4487
theorem valid4488 : node4488.valid ![0,1,4,3,0,0,0,0] ![0,1,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4486,valid4487⟩
def node4489 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r750))) (.bad r388)) (.bad r749))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r391)) (.bad r451)) (.bad r454))) (.bad r452))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r325)) (.bad r392))) (.bad r453)) (.bad r751))) (.bad r450)) (.bad r449)))
theorem valid4489 : node4489.valid ![1,1,4,3,0,0,0,0] ![1,1,4,3,3,3,2,2]=true := by decide +kernel
def node4490 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r750)) (.bad r3650))) (.bad r388)) (.bad r749))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r452))) (.branch 5 1 (.branch 4 3 .skip (.bad r453)) (.bad r3652))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r451))) (.bad r454)) (.bad r751))) (.bad r450)) (.bad r449)) (.bad r3651)))
theorem valid4490 : node4490.valid ![2,1,4,3,0,0,0,0] ![2,1,4,3,3,3,2,2]=true := by decide +kernel
def node4491 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r750))) (.branch 5 2 (.branch 7 1 .skip (.bad r448)) (.bad r3650))) (.bad r388)) (.bad r749))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r752)))) (.branch 5 1 (.branch 4 3 .skip (.bad r453)) (.bad r3652))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r451)) (.bad r5204))) (.bad r454)) (.bad r751))) (.bad r450)) (.bad r449)) (.bad r3651)))
theorem valid4491 : node4491.valid ![3,1,4,3,0,0,0,0] ![5,1,4,3,3,3,2,2]=true := by decide +kernel
def node4492 : Tree := .branch 0 3 node4490 node4491
theorem valid4492 : node4492.valid ![2,1,4,3,0,0,0,0] ![5,1,4,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4490,valid4491⟩
def node4493 : Tree := .branch 0 2 node4489 node4492
theorem valid4493 : node4493.valid ![1,1,4,3,0,0,0,0] ![5,1,4,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4489,valid4492⟩
def node4494 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r755))) (.branch 4 2 (.branch 7 1 .skip (.bad r458)) (.bad r2661))) (.bad r457)) (.bad r754))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r405))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r465)) (.bad r464)) (.bad r756))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r471))) (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r2607))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r468)) (.bad r469)) (.bad r758))) (.bad r2606)) (.bad r2664))) (.bad r466)) (.bad r463)) (.bad r2662)))
theorem valid4494 : node4494.valid ![1,1,4,4,0,0,0,0] ![1,1,4,8,3,2,2,1]=true := by decide +kernel
def node4495 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r3653))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r460))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r755))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r458)) (.bad r459)) (.bad r2661))) (.bad r457)) (.bad r754))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r3653))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6337))) (.bad r460))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r755))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r458)) (.bad r459)) (.bad r2661))) (.bad r457)) (.bad r754))))
theorem valid4495 : node4495.valid ![2,1,4,4,0,0,0,0] ![5,1,4,4,3,2,2,1]=true := by decide +kernel
def node4496 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r405))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r465)) (.bad r464)) (.bad r756))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r471))) (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r2607))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r468)) (.bad r469)) (.bad r758))) (.bad r2606)) (.bad r2664))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r757))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r6338)) (.bad r465))) (.bad r464)) (.bad r756))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 5 .skip (.branch 3 8 .skip (.bad r5112))) (.branch 3 7 (.branch 0 5 .skip (.bad r6339)) (.bad r471))) (.branch 0 4 (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r2607)) (.bad r5209))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r468)) (.bad r469)) (.bad r758))) (.bad r2606)) (.bad r2664)))) (.bad r466)) (.bad r463)) (.bad r2662))
theorem valid4496 : node4496.valid ![2,1,4,5,0,0,0,0] ![5,1,4,8,3,2,2,1]=true := by decide +kernel
def node4497 : Tree := .branch 3 5 node4495 node4496
theorem valid4497 : node4497.valid ![2,1,4,4,0,0,0,0] ![5,1,4,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4495,valid4496⟩
def node4498 : Tree := .branch 0 2 node4494 node4497
theorem valid4498 : node4498.valid ![1,1,4,4,0,0,0,0] ![5,1,4,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4494,valid4497⟩
def node4499 : Tree := (.bad r456)
theorem valid4499 : node4499.valid ![1,1,4,4,0,3,0,0] ![5,1,4,8,3,3,2,1]=true := by decide +kernel

end
end Profile61

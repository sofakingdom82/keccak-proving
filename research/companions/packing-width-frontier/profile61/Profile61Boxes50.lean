import Profile61Boxes49
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows18
import Profile61Rows2
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows32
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
def node4500 : Tree := .branch 5 3 node4498 node4499
theorem valid4500 : node4500.valid ![1,1,4,4,0,0,0,0] ![5,1,4,8,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4498,valid4499⟩
def node4501 : Tree := (.bad r753)
theorem valid4501 : node4501.valid ![1,1,4,4,0,0,0,2] ![5,1,4,8,3,3,2,2]=true := by decide +kernel
def node4502 : Tree := .branch 7 2 node4500 node4501
theorem valid4502 : node4502.valid ![1,1,4,4,0,0,0,0] ![5,1,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4500,valid4501⟩
def node4503 : Tree := .branch 3 4 node4493 node4502
theorem valid4503 : node4503.valid ![1,1,4,3,0,0,0,0] ![5,1,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4493,valid4502⟩
def node4504 : Tree := (.bad r2660)
theorem valid4504 : node4504.valid ![1,1,4,3,4,0,0,0] ![5,1,4,8,4,3,2,2]=true := by decide +kernel
def node4505 : Tree := .branch 4 4 node4503 node4504
theorem valid4505 : node4505.valid ![1,1,4,3,0,0,0,0] ![5,1,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4503,valid4504⟩
def node4506 : Tree := .branch 0 1 node4488 node4505
theorem valid4506 : node4506.valid ![0,1,4,3,0,0,0,0] ![5,1,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4488,valid4505⟩
def node4507 : Tree := (.bad r447)
theorem valid4507 : node4507.valid ![0,1,4,3,0,0,3,0] ![5,1,4,8,4,3,3,2]=true := by decide +kernel
def node4508 : Tree := .branch 6 3 node4506 node4507
theorem valid4508 : node4508.valid ![0,1,4,3,0,0,0,0] ![5,1,4,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4506,valid4507⟩
def node4509 : Tree := .branch 3 3 node4485 node4508
theorem valid4509 : node4509.valid ![0,1,4,2,0,0,0,0] ![5,1,4,8,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4485,valid4508⟩
def node4510 : Tree := (.bad r748)
theorem valid4510 : node4510.valid ![0,1,4,2,5,0,0,0] ![5,1,4,8,5,3,3,2]=true := by decide +kernel
def node4511 : Tree := .branch 4 5 node4509 node4510
theorem valid4511 : node4511.valid ![0,1,4,2,0,0,0,0] ![5,1,4,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4509,valid4510⟩
def node4512 : Tree := (.bad r744)
theorem valid4512 : node4512.valid ![0,1,4,2,0,4,0,0] ![5,1,4,8,5,4,3,2]=true := by decide +kernel
def node4513 : Tree := .branch 5 4 node4511 node4512
theorem valid4513 : node4513.valid ![0,1,4,2,0,0,0,0] ![5,1,4,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4511,valid4512⟩
def node4514 : Tree := (.bad r377)
theorem valid4514 : node4514.valid ![0,1,4,2,0,0,0,3] ![5,1,4,8,5,4,3,3]=true := by decide +kernel
def node4515 : Tree := .branch 7 3 node4513 node4514
theorem valid4515 : node4515.valid ![0,1,4,2,0,0,0,0] ![5,1,4,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4513,valid4514⟩
def node4516 : Tree := .branch 3 2 node4472 node4515
theorem valid4516 : node4516.valid ![0,1,4,1,0,0,0,0] ![5,1,4,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4472,valid4515⟩
def node4517 : Tree := (.bad r438)
theorem valid4517 : node4517.valid ![0,1,4,1,6,0,0,0] ![5,1,4,8,6,4,3,3]=true := by decide +kernel
def node4518 : Tree := .branch 4 6 node4516 node4517
theorem valid4518 : node4518.valid ![0,1,4,1,0,0,0,0] ![5,1,4,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4516,valid4517⟩
def node4519 : Tree := (.bad r369)
theorem valid4519 : node4519.valid ![0,1,4,1,0,5,0,0] ![5,1,4,8,6,5,3,3]=true := by decide +kernel
def node4520 : Tree := .branch 5 5 node4518 node4519
theorem valid4520 : node4520.valid ![0,1,4,1,0,0,0,0] ![5,1,4,8,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4518,valid4519⟩
def node4521 : Tree := (.bad r366)
theorem valid4521 : node4521.valid ![0,1,4,1,0,0,4,0] ![5,1,4,8,6,5,4,3]=true := by decide +kernel
def node4522 : Tree := .branch 6 4 node4520 node4521
theorem valid4522 : node4522.valid ![0,1,4,1,0,0,0,0] ![5,1,4,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4520,valid4521⟩
def node4523 : Tree := .branch 3 1 node4459 node4522
theorem valid4523 : node4523.valid ![0,1,4,0,0,0,0,0] ![5,1,4,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4459,valid4522⟩
def node4524 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 7 2 .skip (.bad r209)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid4524 : node4524.valid ![0,2,4,0,0,0,0,0] ![0,2,4,0,0,4,4,3]=true := by decide +kernel
def node4525 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid4525 : node4525.valid ![1,2,4,0,0,0,0,0] ![1,2,4,0,0,4,4,3]=true := by decide +kernel
def node4526 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 7 3 (.branch 6 4 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r417)))) (.bad r4568))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r4569)))) (.bad r207)) (.bad r354)))
theorem valid4526 : node4526.valid ![2,2,4,0,0,0,0,0] ![5,2,4,0,0,4,4,3]=true := by decide +kernel
def node4527 : Tree := .branch 0 2 node4525 node4526
theorem valid4527 : node4527.valid ![1,2,4,0,0,0,0,0] ![5,2,4,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4525,valid4526⟩
def node4528 : Tree := .branch 0 1 node4524 node4527
theorem valid4528 : node4528.valid ![0,2,4,0,0,0,0,0] ![5,2,4,0,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4524,valid4527⟩
def node4529 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r943))) (.bad r291)) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r945))) (.bad r360)) (.bad r944))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r946))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r740))) (.branch 4 5 (.branch 7 1 .skip (.bad r364)) (.bad r947))) (.bad r363)) (.bad r739))) (.bad r425)) (.bad r424))) (.bad r361)) (.bad r422)))
theorem valid4529 : node4529.valid ![0,2,4,0,1,0,0,0] ![0,2,4,0,6,4,3,2]=true := by decide +kernel
def node4530 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r943))) (.bad r291)) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r945))) (.bad r360)) (.bad r944))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r363)) (.bad r426)) (.bad r740))) (.bad r739))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r296)) (.bad r364))) (.bad r427)) (.bad r946))) (.bad r425)) (.bad r424))) (.bad r361)) (.bad r422)))
theorem valid4530 : node4530.valid ![1,2,4,0,1,0,0,0] ![1,2,4,0,5,4,3,2]=true := by decide +kernel
def node4531 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357)))
theorem valid4531 : node4531.valid ![2,2,4,0,1,0,0,0] ![2,2,4,0,1,3,3,2]=true := by decide +kernel
def node4532 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r358))) (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r943))) (.bad r291)) (.bad r420))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r943)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r6631)))) (.bad r357)))
theorem valid4532 : node4532.valid ![3,2,4,0,1,0,0,0] ![5,2,4,0,1,3,3,2]=true := by decide +kernel
def node4533 : Tree := .branch 0 3 node4531 node4532
theorem valid4533 : node4533.valid ![2,2,4,0,1,0,0,0] ![5,2,4,0,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4531,valid4532⟩
def node4534 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r945)) (.bad r3732))) (.bad r360)) (.bad r944))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r739))) (.branch 5 1 (.branch 4 5 .skip (.bad r427)) (.bad r3734))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r426))) (.bad r740)) (.bad r946))) (.bad r425)) (.bad r424)) (.bad r3733)))
theorem valid4534 : node4534.valid ![2,2,4,0,2,0,0,0] ![2,2,4,0,5,3,2,2]=true := by decide +kernel
def node4535 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r945))) (.branch 5 2 (.branch 7 1 .skip (.bad r423)) (.bad r3732))) (.bad r360)) (.bad r944))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r739)) (.bad r947)))) (.branch 5 1 (.branch 4 5 .skip (.bad r427)) (.bad r3734))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r426)) (.bad r5310))) (.bad r740)) (.bad r946))) (.bad r425)) (.bad r424)) (.bad r3733)))
theorem valid4535 : node4535.valid ![3,2,4,0,2,0,0,0] ![5,2,4,0,5,3,2,2]=true := by decide +kernel
def node4536 : Tree := .branch 0 3 node4534 node4535
theorem valid4536 : node4536.valid ![2,2,4,0,2,0,0,0] ![5,2,4,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4534,valid4535⟩
def node4537 : Tree := (.bad r422)
theorem valid4537 : node4537.valid ![2,2,4,0,2,0,3,0] ![5,2,4,0,5,3,3,2]=true := by decide +kernel
def node4538 : Tree := .branch 6 3 node4536 node4537
theorem valid4538 : node4538.valid ![2,2,4,0,2,0,0,0] ![5,2,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4536,valid4537⟩
def node4539 : Tree := .branch 4 2 node4533 node4538
theorem valid4539 : node4539.valid ![2,2,4,0,1,0,0,0] ![5,2,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4533,valid4538⟩
def node4540 : Tree := (.bad r3731)
theorem valid4540 : node4540.valid ![2,2,4,0,1,4,0,0] ![5,2,4,0,5,4,3,2]=true := by decide +kernel
def node4541 : Tree := .branch 5 4 node4539 node4540
theorem valid4541 : node4541.valid ![2,2,4,0,1,0,0,0] ![5,2,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4539,valid4540⟩
def node4542 : Tree := .branch 0 2 node4530 node4541
theorem valid4542 : node4542.valid ![1,2,4,0,1,0,0,0] ![5,2,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4530,valid4541⟩
def node4543 : Tree := (.bad r2718)
theorem valid4543 : node4543.valid ![1,2,4,0,6,0,0,0] ![5,2,4,0,6,4,3,2]=true := by decide +kernel
def node4544 : Tree := .branch 4 6 node4542 node4543
theorem valid4544 : node4544.valid ![1,2,4,0,1,0,0,0] ![5,2,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4542,valid4543⟩
def node4545 : Tree := .branch 0 1 node4529 node4544
theorem valid4545 : node4545.valid ![0,2,4,0,1,0,0,0] ![5,2,4,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4529,valid4544⟩
def node4546 : Tree := (.bad r289)
theorem valid4546 : node4546.valid ![0,2,4,0,1,0,4,0] ![5,2,4,0,6,4,4,2]=true := by decide +kernel
def node4547 : Tree := .branch 6 4 node4545 node4546
theorem valid4547 : node4547.valid ![0,2,4,0,1,0,0,0] ![5,2,4,0,6,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4545,valid4546⟩
def node4548 : Tree := (.bad r419)
theorem valid4548 : node4548.valid ![0,2,4,0,1,0,0,3] ![5,2,4,0,6,4,4,3]=true := by decide +kernel
def node4549 : Tree := .branch 7 3 node4547 node4548
theorem valid4549 : node4549.valid ![0,2,4,0,1,0,0,0] ![5,2,4,0,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4547,valid4548⟩
def node4550 : Tree := .branch 4 1 node4528 node4549
theorem valid4550 : node4550.valid ![0,2,4,0,0,0,0,0] ![5,2,4,0,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4528,valid4549⟩
def node4551 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r949))) (.bad r368)) (.bad r948))) (.bad r225)) (.bad r429))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r951))) (.bad r432))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r372))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r954))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436)) (.bad r742))) (.bad r435)) (.bad r953))) (.bad r741)) (.bad r952))) (.bad r433)) (.bad r303)) (.bad r950)))
theorem valid4551 : node4551.valid ![0,2,4,1,0,0,0,0] ![0,2,4,1,5,4,3,3]=true := by decide +kernel
def node4552 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r949))) (.bad r368)) (.bad r948))) (.bad r225)) (.bad r429))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r949)) (.bad r3735))) (.bad r368)) (.bad r948))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r949))) (.branch 5 3 (.branch 7 1 .skip (.bad r430)) (.bad r3735))) (.bad r368)) (.bad r948)))) (.bad r225)) (.bad r429))))
theorem valid4552 : node4552.valid ![1,2,4,1,0,0,0,0] ![5,2,4,1,0,4,3,3]=true := by decide +kernel
def node4553 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r951))) (.bad r432))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r954))) (.branch 4 4 (.branch 7 1 .skip (.bad r436)) (.bad r2719))) (.bad r435)) (.bad r953))) (.bad r741)) (.bad r952)))
theorem valid4553 : node4553.valid ![1,2,4,1,1,0,0,0] ![1,2,4,1,5,3,2,2]=true := by decide +kernel
def node4554 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r3737))) (.bad r432)) (.bad r3736))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3737))) (.branch 7 1 (.branch 5 3 .skip (.bad r371)) (.bad r951))) (.bad r432)) (.bad r3736))))
theorem valid4554 : node4554.valid ![2,2,4,1,1,0,0,0] ![5,2,4,1,1,3,2,2]=true := by decide +kernel
def node4555 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r3738))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r743))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r954))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r436)) (.bad r742)) (.bad r2719))) (.bad r435)) (.bad r953))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r3738))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r5316))) (.bad r743))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r954))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r436)) (.bad r742)) (.bad r2719))) (.bad r435)) (.bad r953)))) (.bad r741)) (.bad r952))
theorem valid4555 : node4555.valid ![2,2,4,1,2,0,0,0] ![5,2,4,1,5,3,2,2]=true := by decide +kernel
def node4556 : Tree := .branch 4 2 node4554 node4555
theorem valid4556 : node4556.valid ![2,2,4,1,1,0,0,0] ![5,2,4,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4554,valid4555⟩
def node4557 : Tree := .branch 0 2 node4553 node4556
theorem valid4557 : node4557.valid ![1,2,4,1,1,0,0,0] ![5,2,4,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4553,valid4556⟩
def node4558 : Tree := (.bad r433)
theorem valid4558 : node4558.valid ![1,2,4,1,1,4,0,0] ![5,2,4,1,5,4,2,2]=true := by decide +kernel
def node4559 : Tree := .branch 5 4 node4557 node4558
theorem valid4559 : node4559.valid ![1,2,4,1,1,0,0,0] ![5,2,4,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4557,valid4558⟩
def node4560 : Tree := (.bad r303)
theorem valid4560 : node4560.valid ![1,2,4,1,1,0,0,3] ![5,2,4,1,5,4,2,3]=true := by decide +kernel
def node4561 : Tree := .branch 7 3 node4559 node4560
theorem valid4561 : node4561.valid ![1,2,4,1,1,0,0,0] ![5,2,4,1,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4559,valid4560⟩
def node4562 : Tree := (.bad r950)
theorem valid4562 : node4562.valid ![1,2,4,1,1,0,3,0] ![5,2,4,1,5,4,3,3]=true := by decide +kernel
def node4563 : Tree := .branch 6 3 node4561 node4562
theorem valid4563 : node4563.valid ![1,2,4,1,1,0,0,0] ![5,2,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4561,valid4562⟩
def node4564 : Tree := .branch 4 1 node4552 node4563
theorem valid4564 : node4564.valid ![1,2,4,1,0,0,0,0] ![5,2,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4552,valid4563⟩
def node4565 : Tree := .branch 0 1 node4551 node4564
theorem valid4565 : node4565.valid ![0,2,4,1,0,0,0,0] ![5,2,4,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4551,valid4564⟩
def node4566 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r955))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r378))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r956))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r444)) (.bad r446)))) (.branch 4 3 (.branch 5 1 .skip (.bad r747)) (.bad r959))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r958))) (.bad r382)) (.bad r746))) (.bad r380)) (.bad r957)))
theorem valid4566 : node4566.valid ![0,2,4,2,0,0,0,0] ![0,2,4,2,4,3,3,2]=true := by decide +kernel
def node4567 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r955))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r956))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r2721))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r446)) (.bad r747)) (.bad r958))) (.bad r382)) (.bad r746)) (.bad r2720))) (.bad r380)) (.bad r957)))
theorem valid4567 : node4567.valid ![1,2,4,2,0,0,0,0] ![1,2,4,2,4,3,3,2]=true := by decide +kernel
def node4568 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r955))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r3740))) (.bad r956))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r3740))) (.bad r956))))
theorem valid4568 : node4568.valid ![2,2,4,2,0,0,0,0] ![5,2,4,2,0,3,2,2]=true := by decide +kernel
def node4569 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r2721))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r446)) (.bad r747)) (.bad r958))) (.bad r746)) (.bad r2720))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381)) (.bad r5319))) (.bad r442))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r959))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r2721))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r446)) (.bad r5320))) (.bad r747)) (.bad r958))) (.bad r746)) (.bad r2720)))) (.bad r957)) (.bad r3741))
theorem valid4569 : node4569.valid ![2,2,4,2,1,0,0,0] ![5,2,4,2,4,3,2,2]=true := by decide +kernel
def node4570 : Tree := .branch 4 1 node4568 node4569
theorem valid4570 : node4570.valid ![2,2,4,2,0,0,0,0] ![5,2,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4568,valid4569⟩
def node4571 : Tree := (.bad r3739)
theorem valid4571 : node4571.valid ![2,2,4,2,0,0,3,0] ![5,2,4,2,4,3,3,2]=true := by decide +kernel
def node4572 : Tree := .branch 6 3 node4570 node4571
theorem valid4572 : node4572.valid ![2,2,4,2,0,0,0,0] ![5,2,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4570,valid4571⟩
def node4573 : Tree := .branch 0 2 node4567 node4572
theorem valid4573 : node4573.valid ![1,2,4,2,0,0,0,0] ![5,2,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4567,valid4572⟩
def node4574 : Tree := .branch 0 1 node4566 node4573
theorem valid4574 : node4574.valid ![0,2,4,2,0,0,0,0] ![5,2,4,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4566,valid4573⟩
def node4575 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r750)) (.bad r960))) (.bad r388)) (.bad r749))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r390))) (.bad r962))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r453))) (.branch 4 3 (.branch 7 1 .skip (.bad r326)) (.bad r454))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r392)) (.bad r451)) (.bad r752))) (.bad r452))) (.bad r450)) (.bad r449)) (.bad r961)))
theorem valid4575 : node4575.valid ![0,2,4,3,0,0,0,0] ![0,2,4,3,4,3,2,2]=true := by decide +kernel
def node4576 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r457)) (.bad r459)) (.bad r755))) (.bad r754))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r396)) (.bad r458))) (.bad r460)) (.bad r963))) (.branch 6 2 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r965))) (.branch 4 1 (.branch 5 1 .skip (.bad r464)) (.bad r757))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r406)) (.bad r462)) (.bad r756))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 7 1 .skip (.branch 3 7 .skip (.bad r470))) (.branch 3 7 (.branch 7 1 .skip (.bad r408)) (.bad r941))) (.branch 3 7 (.branch 5 1 (.branch 7 1 .skip (.bad r410)) (.bad r469)) (.bad r758))) (.bad r467)) (.bad r940)) (.bad r966))) (.bad r463))) (.bad r964)) (.bad r461)) (.bad r456)) (.bad r753))
theorem valid4576 : node4576.valid ![0,2,4,4,0,0,0,0] ![0,2,4,8,4,3,2,2]=true := by decide +kernel
def node4577 : Tree := .branch 3 4 node4575 node4576
theorem valid4577 : node4577.valid ![0,2,4,3,0,0,0,0] ![0,2,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4575,valid4576⟩
def node4578 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r750))) (.bad r749))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r752)))) (.branch 4 2 (.branch 5 1 .skip (.bad r962)) (.bad r2724))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r751)) (.bad r2723))) (.bad r449)) (.bad r961)))
theorem valid4578 : node4578.valid ![1,2,4,3,0,0,0,0] ![1,2,4,3,3,2,2,2]=true := by decide +kernel
def node4579 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r750))) (.bad r749))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r752)))) (.branch 4 2 (.branch 5 1 .skip (.bad r962)) (.bad r2724))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r751)) (.bad r2723))) (.bad r449)) (.bad r961)))
theorem valid4579 : node4579.valid ![2,2,4,3,0,0,0,0] ![2,2,4,3,3,2,2,2]=true := by decide +kernel
def node4580 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r448))) (.branch 6 1 (.branch 7 1 .skip (.bad r750)) (.bad r960))) (.bad r388)) (.bad r749))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r750))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 6 1 (.branch 5 2 .skip (.bad r750)) (.bad r6641)))) (.bad r5322))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r452)) (.bad r5323))) (.bad r752))) (.branch 4 2 (.branch 5 1 .skip (.bad r962)) (.bad r2724))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r454)) (.bad r5324))) (.bad r751)) (.bad r2723))) (.bad r449)) (.bad r961)))
theorem valid4580 : node4580.valid ![3,2,4,3,0,0,0,0] ![5,2,4,3,3,2,2,2]=true := by decide +kernel
def node4581 : Tree := .branch 0 3 node4579 node4580
theorem valid4581 : node4581.valid ![2,2,4,3,0,0,0,0] ![5,2,4,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4579,valid4580⟩
def node4582 : Tree := .branch 0 2 node4578 node4581
theorem valid4582 : node4582.valid ![1,2,4,3,0,0,0,0] ![5,2,4,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4578,valid4581⟩
def node4583 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r754))) (.branch 5 1 (.branch 4 2 .skip (.bad r460)) (.bad r2726))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r455)) (.bad r459))) (.bad r755)) (.bad r963))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r757))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756)) (.bad r965))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 7 .skip (.bad r941))) (.branch 3 7 (.branch 5 1 .skip (.bad r469)) (.bad r758))) (.bad r940)) (.bad r2664)) (.bad r966))) (.bad r2662)))
theorem valid4583 : node4583.valid ![1,2,4,4,0,0,0,0] ![1,2,4,8,2,2,1,1]=true := by decide +kernel
def node4584 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r2661)))) (.branch 5 1 (.branch 4 2 .skip (.bad r460)) (.bad r2726))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r455)) (.bad r459))) (.bad r755)) (.bad r963))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r758)))) (.branch 3 6 (.branch 4 1 .skip (.bad r757)) (.bad r2664))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663)) (.bad r966))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r941)) (.bad r464)) (.bad r756)) (.bad r965))) (.bad r2662)))
theorem valid4584 : node4584.valid ![2,2,4,4,0,0,0,0] ![2,2,4,7,2,2,1,1]=true := by decide +kernel
def node4585 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r2661)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r460)) (.bad r5328))) (.bad r2726))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r455)) (.bad r459)) (.bad r5326))) (.bad r755)) (.bad r963))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 7 (.branch 3 6 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5208))) (.branch 4 2 (.branch 0 5 .skip (.bad r6500)) (.bad r940))) (.bad r758))) (.branch 0 4 (.branch 3 6 (.branch 4 1 .skip (.bad r757)) (.bad r2664)) (.bad r5330))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r2663)) (.bad r966))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r941)) (.bad r5209))) (.bad r464)) (.bad r756)) (.bad r965))) (.bad r2662)))
theorem valid4585 : node4585.valid ![3,2,4,4,0,0,0,0] ![5,2,4,7,2,2,1,1]=true := by decide +kernel
def node4586 : Tree := .branch 0 3 node4584 node4585
theorem valid4586 : node4586.valid ![2,2,4,4,0,0,0,0] ![5,2,4,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4584,valid4585⟩
def node4587 : Tree := (.bad r3742)
theorem valid4587 : node4587.valid ![2,2,4,8,0,0,0,0] ![5,2,4,8,2,2,1,1]=true := by decide +kernel
def node4588 : Tree := .branch 3 8 node4586 node4587
theorem valid4588 : node4588.valid ![2,2,4,4,0,0,0,0] ![5,2,4,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4586,valid4587⟩
def node4589 : Tree := .branch 0 2 node4583 node4588
theorem valid4589 : node4589.valid ![1,2,4,4,0,0,0,0] ![5,2,4,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4583,valid4588⟩

end
end Profile61

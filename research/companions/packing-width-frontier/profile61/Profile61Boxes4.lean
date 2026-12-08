import Profile61Boxes3
import Profile61Rows0
import Profile61Rows1
import Profile61Rows23
import Profile61Rows28
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node360 : Tree := .branch 5 5 node358 node359
theorem valid360 : node360.valid ![0,0,0,1,1,0,0,0] ![5,0,0,1,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid358,valid359⟩
def node361 : Tree := (.bad r75)
theorem valid361 : node361.valid ![0,0,0,1,1,0,4,0] ![5,0,0,1,7,5,4,3]=true := by decide +kernel
def node362 : Tree := .branch 6 4 node360 node361
theorem valid362 : node362.valid ![0,0,0,1,1,0,0,0] ![5,0,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid360,valid361⟩
def node363 : Tree := .branch 4 1 node343 node362
theorem valid363 : node363.valid ![0,0,0,1,0,0,0,0] ![5,0,0,1,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid343,valid362⟩
def node364 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102)))) (.bad r70)))) (.bad r68)) (.bad r100))))
theorem valid364 : node364.valid ![0,0,0,2,0,0,0,0] ![5,0,0,2,0,5,4,3]=true := by decide +kernel
def node365 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 .skip (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad r87)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r94)) (.bad r121))) (.branch 5 1 (.branch 4 6 .skip (.bad r96)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid365 : node365.valid ![0,0,0,2,1,0,0,0] ![0,0,0,2,6,4,3,2]=true := by decide +kernel
def node366 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108)))) (.bad r106))))
theorem valid366 : node366.valid ![1,0,0,2,1,0,0,0] ![5,0,0,2,1,4,3,2]=true := by decide +kernel
def node367 : Tree := (.branch 4 3 (.branch 5 1 .skip (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r94)) (.bad r121))) (.branch 5 1 (.branch 4 6 .skip (.bad r96)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115)))
theorem valid367 : node367.valid ![1,0,0,2,2,0,0,0] ![1,0,0,2,6,3,2,2]=true := by decide +kernel
def node368 : Tree := (.branch 4 3 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.bad r112))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r113))) (.bad r112)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r120))) (.bad r118))) (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r116))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r120))) (.bad r118)))) (.bad r117)) (.bad r115)))
theorem valid368 : node368.valid ![2,0,0,2,2,0,0,0] ![5,0,0,2,6,3,2,2]=true := by decide +kernel
def node369 : Tree := .branch 0 2 node367 node368
theorem valid369 : node369.valid ![1,0,0,2,2,0,0,0] ![5,0,0,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid367,valid368⟩
def node370 : Tree := (.bad r114)
theorem valid370 : node370.valid ![1,0,0,2,2,4,0,0] ![5,0,0,2,6,4,2,2]=true := by decide +kernel
def node371 : Tree := .branch 5 4 node369 node370
theorem valid371 : node371.valid ![1,0,0,2,2,0,0,0] ![5,0,0,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid369,valid370⟩
def node372 : Tree := (.bad r111)
theorem valid372 : node372.valid ![1,0,0,2,2,0,3,0] ![5,0,0,2,6,4,3,2]=true := by decide +kernel
def node373 : Tree := .branch 6 3 node371 node372
theorem valid373 : node373.valid ![1,0,0,2,2,0,0,0] ![5,0,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid371,valid372⟩
def node374 : Tree := .branch 4 2 node366 node373
theorem valid374 : node374.valid ![1,0,0,2,1,0,0,0] ![5,0,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid366,valid373⟩
def node375 : Tree := .branch 0 1 node365 node374
theorem valid375 : node375.valid ![0,0,0,2,1,0,0,0] ![5,0,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid365,valid374⟩
def node376 : Tree := (.bad r80)
theorem valid376 : node376.valid ![0,0,0,2,1,5,0,0] ![5,0,0,2,6,5,3,2]=true := by decide +kernel
def node377 : Tree := .branch 5 5 node375 node376
theorem valid377 : node377.valid ![0,0,0,2,1,0,0,0] ![5,0,0,2,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid375,valid376⟩
def node378 : Tree := (.bad r75)
theorem valid378 : node378.valid ![0,0,0,2,1,0,4,0] ![5,0,0,2,6,5,4,2]=true := by decide +kernel
def node379 : Tree := .branch 6 4 node377 node378
theorem valid379 : node379.valid ![0,0,0,2,1,0,0,0] ![5,0,0,2,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid377,valid378⟩
def node380 : Tree := (.bad r105)
theorem valid380 : node380.valid ![0,0,0,2,1,0,0,3] ![5,0,0,2,6,5,4,3]=true := by decide +kernel
def node381 : Tree := .branch 7 3 node379 node380
theorem valid381 : node381.valid ![0,0,0,2,1,0,0,0] ![5,0,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid379,valid380⟩
def node382 : Tree := .branch 4 1 node364 node381
theorem valid382 : node382.valid ![0,0,0,2,0,0,0,0] ![5,0,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid364,valid381⟩
def node383 : Tree := (.branch 0 1 (.branch 5 1 (.branch 7 3 .skip (.branch 6 1 .skip (.bad r67))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 .skip (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r127))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r128))) (.bad r127)))) (.bad r100)) (.bad r126)))))
theorem valid383 : node383.valid ![0,0,0,3,0,0,0,0] ![5,0,0,3,0,4,3,3]=true := by decide +kernel
def node384 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r136))) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.branch 5 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r143))) (.bad r141))) (.bad r117)) (.bad r115)) (.bad r139))) (.bad r111)))
theorem valid384 : node384.valid ![0,0,0,3,1,0,0,0] ![0,0,0,3,6,3,3,2]=true := by decide +kernel
def node385 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 0 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r77)) (.bad r108))) (.bad r133))) (.bad r132)))))
theorem valid385 : node385.valid ![1,0,0,3,1,0,0,0] ![5,0,0,3,1,3,3,2]=true := by decide +kernel
def node386 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r136))) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r142))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r143))) (.bad r141))) (.bad r117)) (.bad r115)) (.bad r139)))
theorem valid386 : node386.valid ![1,0,0,3,2,0,0,0] ![1,0,0,3,6,3,2,2]=true := by decide +kernel
def node387 : Tree := (.branch 4 3 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r136))) (.bad r135))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r138))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r142))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r143))) (.bad r141))) (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.bad r140))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r142))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120)) (.bad r143))) (.bad r141)))) (.bad r117)) (.bad r115)) (.bad r139)))
theorem valid387 : node387.valid ![2,0,0,3,2,0,0,0] ![5,0,0,3,6,3,2,2]=true := by decide +kernel
def node388 : Tree := .branch 0 2 node386 node387
theorem valid388 : node388.valid ![1,0,0,3,2,0,0,0] ![5,0,0,3,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid386,valid387⟩
def node389 : Tree := (.bad r111)
theorem valid389 : node389.valid ![1,0,0,3,2,0,3,0] ![5,0,0,3,6,3,3,2]=true := by decide +kernel
def node390 : Tree := .branch 6 3 node388 node389
theorem valid390 : node390.valid ![1,0,0,3,2,0,0,0] ![5,0,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid388,valid389⟩
def node391 : Tree := .branch 4 2 node385 node390
theorem valid391 : node391.valid ![1,0,0,3,1,0,0,0] ![5,0,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid385,valid390⟩
def node392 : Tree := .branch 0 1 node384 node391
theorem valid392 : node392.valid ![0,0,0,3,1,0,0,0] ![5,0,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid384,valid391⟩
def node393 : Tree := (.bad r134)
theorem valid393 : node393.valid ![0,0,0,3,1,4,0,0] ![5,0,0,3,6,4,3,2]=true := by decide +kernel
def node394 : Tree := .branch 5 4 node392 node393
theorem valid394 : node394.valid ![0,0,0,3,1,0,0,0] ![5,0,0,3,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid392,valid393⟩
def node395 : Tree := (.bad r105)
theorem valid395 : node395.valid ![0,0,0,3,1,0,0,3] ![5,0,0,3,6,4,3,3]=true := by decide +kernel
def node396 : Tree := .branch 7 3 node394 node395
theorem valid396 : node396.valid ![0,0,0,3,1,0,0,0] ![5,0,0,3,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid394,valid395⟩
def node397 : Tree := .branch 4 1 node383 node396
theorem valid397 : node397.valid ![0,0,0,3,0,0,0,0] ![5,0,0,3,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid383,valid396⟩
def node398 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r159))) (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153))) (.bad r134)) (.bad r149)))
theorem valid398 : node398.valid ![0,0,0,4,0,0,0,0] ![0,0,0,4,5,4,3,2]=true := by decide +kernel
def node399 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r147))) (.bad r146))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146)))) (.bad r126))))
theorem valid399 : node399.valid ![1,0,0,4,0,0,0,0] ![5,0,0,4,0,4,3,2]=true := by decide +kernel
def node400 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r158))) (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153)))
theorem valid400 : node400.valid ![1,0,0,4,1,0,0,0] ![1,0,0,4,5,3,2,2]=true := by decide +kernel
def node401 : Tree := (.branch 4 2 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151)))) (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r137)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r158)) (.bad r159))) (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157)))) (.bad r155)) (.bad r153)))
theorem valid401 : node401.valid ![2,0,0,4,1,0,0,0] ![5,0,0,4,5,3,2,2]=true := by decide +kernel
def node402 : Tree := .branch 0 2 node400 node401
theorem valid402 : node402.valid ![1,0,0,4,1,0,0,0] ![5,0,0,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid400,valid401⟩
def node403 : Tree := (.bad r134)
theorem valid403 : node403.valid ![1,0,0,4,1,4,0,0] ![5,0,0,4,5,4,2,2]=true := by decide +kernel
def node404 : Tree := .branch 5 4 node402 node403
theorem valid404 : node404.valid ![1,0,0,4,1,0,0,0] ![5,0,0,4,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid402,valid403⟩
def node405 : Tree := (.bad r149)
theorem valid405 : node405.valid ![1,0,0,4,1,0,3,0] ![5,0,0,4,5,4,3,2]=true := by decide +kernel
def node406 : Tree := .branch 6 3 node404 node405
theorem valid406 : node406.valid ![1,0,0,4,1,0,0,0] ![5,0,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid404,valid405⟩
def node407 : Tree := .branch 4 1 node399 node406
theorem valid407 : node407.valid ![1,0,0,4,0,0,0,0] ![5,0,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid399,valid406⟩
def node408 : Tree := .branch 0 1 node398 node407
theorem valid408 : node408.valid ![0,0,0,4,0,0,0,0] ![5,0,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid398,valid407⟩
def node409 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170))) (.branch 5 1 (.branch 7 1 .skip (.bad r154)) (.bad r171))) (.bad r169))) (.bad r168)) (.bad r166)))
theorem valid409 : node409.valid ![0,0,0,5,0,0,0,0] ![0,0,0,5,4,3,2,2]=true := by decide +kernel
def node410 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170))) (.branch 5 1 (.branch 7 1 .skip (.bad r154)) (.bad r171))) (.bad r169))) (.bad r168)) (.bad r166)))
theorem valid410 : node410.valid ![1,0,0,5,0,0,0,0] ![1,0,0,5,4,3,2,2]=true := by decide +kernel
def node411 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r164))) (.bad r163))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))))
theorem valid411 : node411.valid ![2,0,0,5,0,0,0,0] ![5,0,0,5,0,3,2,2]=true := by decide +kernel
def node412 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r173))) (.branch 4 3 (.branch 5 1 .skip (.bad r170)) (.bad r172))) (.branch 5 1 (.branch 7 1 .skip (.bad r154)) (.bad r171))) (.bad r169))) (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r173)))) (.branch 4 3 (.branch 5 1 .skip (.bad r170)) (.bad r172))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r171))) (.bad r169)))) (.bad r168)) (.bad r166))
theorem valid412 : node412.valid ![2,0,0,5,1,0,0,0] ![5,0,0,5,4,3,2,2]=true := by decide +kernel
def node413 : Tree := .branch 4 1 node411 node412
theorem valid413 : node413.valid ![2,0,0,5,0,0,0,0] ![5,0,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid411,valid412⟩
def node414 : Tree := .branch 0 2 node410 node413
theorem valid414 : node414.valid ![1,0,0,5,0,0,0,0] ![5,0,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid410,valid413⟩
def node415 : Tree := .branch 0 1 node409 node414
theorem valid415 : node415.valid ![0,0,0,5,0,0,0,0] ![5,0,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid409,valid414⟩
def node416 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r164)) (.bad r176))) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r178))) (.branch 5 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r172)) (.bad r182))) (.branch 4 3 (.branch 6 1 .skip (.bad r171)) (.bad r183))) (.bad r181))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid416 : node416.valid ![0,0,0,6,0,0,0,0] ![0,0,0,6,4,3,2,2]=true := by decide +kernel
def node417 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 8 (.branch 4 1 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r177)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r189)) (.bad r190))) (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r187))) (.bad r179)) (.bad r188))) (.branch 6 2 (.branch 4 3 (.branch 3 9 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r196))) (.branch 4 1 (.branch 5 1 .skip (.bad r193)) (.bad r195))) (.branch 5 1 (.branch 7 1 .skip (.bad r185)) (.bad r194))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 11 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 10 (.branch 7 1 .skip (.bad r185)) (.bad r203))) (.branch 3 10 (.branch 7 1 .skip (.bad r193)) (.bad r204))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r199)) (.bad r200))) (.bad r198)) (.bad r201))) (.bad r197)) (.bad r192))) (.bad r191)) (.bad r186)) (.bad r184))
theorem valid417 : node417.valid ![0,0,0,7,0,0,0,0] ![0,0,0,11,4,3,2,2]=true := by decide +kernel
def node418 : Tree := .branch 3 7 node416 node417
theorem valid418 : node418.valid ![0,0,0,6,0,0,0,0] ![0,0,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid416,valid417⟩
def node419 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r180))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r182))) (.branch 4 3 (.branch 6 1 .skip (.bad r171)) (.bad r183))) (.bad r181))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid419 : node419.valid ![1,0,0,6,0,0,0,0] ![1,0,0,6,4,3,2,2]=true := by decide +kernel
def node420 : Tree := (.branch 4 1 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r147))) (.branch 5 2 (.branch 7 1 .skip (.bad r164)) (.bad r177))) (.bad r163)) (.bad r175)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r167))) (.bad r180))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r182))) (.branch 4 3 (.branch 7 1 .skip (.bad r170)) (.bad r183))) (.bad r181))) (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r181)) (.bad r183)))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r180))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r182)) (.bad r178))) (.bad r4354))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid420 : node420.valid ![2,0,0,6,0,0,0,0] ![5,0,0,6,4,3,2,2]=true := by decide +kernel
def node421 : Tree := .branch 0 2 node419 node420
theorem valid421 : node421.valid ![1,0,0,6,0,0,0,0] ![5,0,0,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid419,valid420⟩
def node422 : Tree := (.branch 3 8 (.branch 4 1 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r177)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r189)) (.bad r190))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r187))) (.bad r179)) (.bad r188))) (.branch 6 2 (.branch 4 3 (.branch 3 9 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r188))) (.branch 4 1 (.branch 5 1 .skip (.bad r193)) (.bad r195))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r194))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 11 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 10 (.branch 7 1 .skip (.bad r185)) (.bad r203))) (.branch 3 10 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r204))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r199)) (.bad r200))) (.bad r198)) (.bad r201))) (.bad r197)) (.bad r192)))
theorem valid422 : node422.valid ![1,0,0,7,0,0,0,0] ![1,0,0,11,3,2,2,1]=true := by decide +kernel
def node423 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r175))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r190))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r187))) (.bad r179)) (.bad r188))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r189))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r190))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r187)) (.bad r4355))) (.bad r179)) (.bad r188))))
theorem valid423 : node423.valid ![2,0,0,7,0,0,0,0] ![5,0,0,7,3,2,2,1]=true := by decide +kernel
def node424 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 9 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r196)))) (.branch 4 1 (.branch 5 1 .skip (.bad r193)) (.bad r195))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r194))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 11 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 10 (.branch 7 1 .skip (.bad r185)) (.bad r203))) (.branch 3 10 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r204))) (.branch 3 10 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r199)) (.bad r200)) (.bad r3538))) (.bad r198)) (.bad r201))) (.branch 5 2 (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r195))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r4357))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r196)) (.bad r193)) (.bad r194))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 10 .skip (.bad r203))) (.branch 3 10 (.branch 6 1 .skip (.bad r194)) (.bad r204))) (.branch 3 10 (.branch 5 1 (.branch 6 1 .skip (.bad r199)) (.bad r200)) (.bad r3538))) (.bad r201)) (.bad r4358))) (.bad r4356))) (.bad r197)) (.bad r192))
theorem valid424 : node424.valid ![2,0,0,8,0,0,0,0] ![5,0,0,11,3,2,2,1]=true := by decide +kernel
def node425 : Tree := .branch 3 8 node423 node424
theorem valid425 : node425.valid ![2,0,0,7,0,0,0,0] ![5,0,0,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid423,valid424⟩
def node426 : Tree := .branch 0 2 node422 node425
theorem valid426 : node426.valid ![1,0,0,7,0,0,0,0] ![5,0,0,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid422,valid425⟩
def node427 : Tree := (.bad r191)
theorem valid427 : node427.valid ![1,0,0,7,4,0,0,0] ![5,0,0,11,4,2,2,1]=true := by decide +kernel
def node428 : Tree := .branch 4 4 node426 node427
theorem valid428 : node428.valid ![1,0,0,7,0,0,0,0] ![5,0,0,11,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid426,valid427⟩
def node429 : Tree := (.bad r186)
theorem valid429 : node429.valid ![1,0,0,7,0,3,0,0] ![5,0,0,11,4,3,2,1]=true := by decide +kernel
def node430 : Tree := .branch 5 3 node428 node429
theorem valid430 : node430.valid ![1,0,0,7,0,0,0,0] ![5,0,0,11,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid428,valid429⟩
def node431 : Tree := (.bad r184)
theorem valid431 : node431.valid ![1,0,0,7,0,0,0,2] ![5,0,0,11,4,3,2,2]=true := by decide +kernel
def node432 : Tree := .branch 7 2 node430 node431
theorem valid432 : node432.valid ![1,0,0,7,0,0,0,0] ![5,0,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid430,valid431⟩
def node433 : Tree := .branch 3 7 node421 node432
theorem valid433 : node433.valid ![1,0,0,6,0,0,0,0] ![5,0,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid421,valid432⟩
def node434 : Tree := .branch 0 1 node418 node433
theorem valid434 : node434.valid ![0,0,0,6,0,0,0,0] ![5,0,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid418,valid433⟩
def node435 : Tree := .branch 3 6 node415 node434
theorem valid435 : node435.valid ![0,0,0,5,0,0,0,0] ![5,0,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid415,valid434⟩
def node436 : Tree := (.bad r174)
theorem valid436 : node436.valid ![0,0,0,5,5,0,0,0] ![5,0,0,11,5,3,2,2]=true := by decide +kernel
def node437 : Tree := .branch 4 5 node435 node436
theorem valid437 : node437.valid ![0,0,0,5,0,0,0,0] ![5,0,0,11,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid435,valid436⟩
def node438 : Tree := (.bad r165)
theorem valid438 : node438.valid ![0,0,0,5,0,4,0,0] ![5,0,0,11,5,4,2,2]=true := by decide +kernel
def node439 : Tree := .branch 5 4 node437 node438
theorem valid439 : node439.valid ![0,0,0,5,0,0,0,0] ![5,0,0,11,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid437,valid438⟩
def node440 : Tree := (.bad r162)
theorem valid440 : node440.valid ![0,0,0,5,0,0,3,0] ![5,0,0,11,5,4,3,2]=true := by decide +kernel
def node441 : Tree := .branch 6 3 node439 node440
theorem valid441 : node441.valid ![0,0,0,5,0,0,0,0] ![5,0,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid439,valid440⟩
def node442 : Tree := .branch 3 5 node408 node441
theorem valid442 : node442.valid ![0,0,0,4,0,0,0,0] ![5,0,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid408,valid441⟩
def node443 : Tree := (.bad r160)
theorem valid443 : node443.valid ![0,0,0,4,6,0,0,0] ![5,0,0,11,6,4,3,2]=true := by decide +kernel
def node444 : Tree := .branch 4 6 node442 node443
theorem valid444 : node444.valid ![0,0,0,4,0,0,0,0] ![5,0,0,11,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid442,valid443⟩
def node445 : Tree := (.bad r144)
theorem valid445 : node445.valid ![0,0,0,4,0,0,0,3] ![5,0,0,11,6,4,3,3]=true := by decide +kernel
def node446 : Tree := .branch 7 3 node444 node445
theorem valid446 : node446.valid ![0,0,0,4,0,0,0,0] ![5,0,0,11,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid444,valid445⟩
def node447 : Tree := .branch 3 4 node397 node446
theorem valid447 : node447.valid ![0,0,0,3,0,0,0,0] ![5,0,0,11,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid397,valid446⟩
def node448 : Tree := (.bad r129)
theorem valid448 : node448.valid ![0,0,0,3,0,5,0,0] ![5,0,0,11,6,5,3,3]=true := by decide +kernel
def node449 : Tree := .branch 5 5 node447 node448
theorem valid449 : node449.valid ![0,0,0,3,0,0,0,0] ![5,0,0,11,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid447,valid448⟩

end
end Profile61

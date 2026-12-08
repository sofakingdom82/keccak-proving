import Profile60Boxes1
import Profile60Boxes2
import Profile60Boxes3
import Profile60Boxes4
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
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
def node450 : Tree := .branch 3 5 node440 node449
theorem valid450 : node450.valid ![1,5,0,4,0,0,0] ![5,5,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid440,valid449⟩
def node451 : Tree := (.branch 3 5 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r809))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r690)) (.bad r922)))) (.branch 5 1 (.branch 4 3 .skip (.bad r691)) (.bad r921))) (.bad r1647))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r924)) (.bad r811)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r573)) (.bad r693))) (.bad r925))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r695)) (.bad r927)))) (.branch 3 7 (.branch 4 1 .skip (.bad r813)) (.bad r1735))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r696)) (.bad r926)) (.bad r1734))) (.bad r812))) (.bad r1733)) (.bad r923)))
theorem valid451 : node451.valid ![1,6,0,4,0,0,0] ![1,6,0,8,3,2,2]=true := by decide +kernel
def node452 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r809)) (.bad r1045)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r691))) (.branch 6 1 (.branch 4 3 .skip (.bad r922)) (.bad r921))) (.bad r1046)) (.bad r1802))) (.branch 4 3 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r809)) (.bad r1045)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r921))) (.branch 5 1 (.branch 6 1 .skip (.bad r1152)) (.bad r1153))) (.bad r1046)) (.bad r1151))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1151)) (.bad r1153)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1152)) (.bad r1929))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1386))) (.branch 4 1 (.branch 6 1 .skip (.bad r1384)) (.bad r1973))) (.bad r1385))) (.bad r1280))) (.bad r1874)))
theorem valid452 : node452.valid ![1,7,0,4,0,0,0] ![1,10,0,4,3,2,2]=true := by decide +kernel
def node453 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r924)) (.bad r811)))) (.branch 5 1 (.branch 4 2 .skip (.bad r925)) (.bad r1804))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1050))) (.branch 3 7 (.branch 6 1 .skip (.bad r926)) (.bad r1051))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r813)) (.bad r1048)) (.bad r1805))) (.bad r812)) (.bad r1049))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1049)) (.bad r1157)))) (.branch 4 2 (.branch 3 6 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 7 .skip (.bad r1388))) (.bad r1930))) (.bad r1283))) (.branch 3 6 (.branch 4 1 .skip (.bad r1156)) (.bad r1876))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.branch 1 9 (.branch 3 7 .skip (.bad r1051)) (.bad r1285))) (.bad r1154)) (.bad r1875))) (.bad r1158)) (.bad r1155))) (.bad r1047)) (.bad r923))
theorem valid453 : node453.valid ![1,7,0,5,0,0,0] ![1,10,0,8,3,2,2]=true := by decide +kernel
def node454 : Tree := .branch 3 5 node452 node453
theorem valid454 : node454.valid ![1,7,0,4,0,0,0] ![1,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid452,valid453⟩
def node455 : Tree := .branch 1 7 node451 node454
theorem valid455 : node455.valid ![1,6,0,4,0,0,0] ![1,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid451,valid454⟩
def node456 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r809)) (.bad r1646)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r690)) (.bad r922)))) (.branch 5 1 (.branch 4 3 .skip (.bad r691)) (.bad r921))) (.bad r1647))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1280))) (.branch 6 2 (.branch 1 9 .skip (.bad r1929)) (.bad r809))) (.bad r1045))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 8 .skip (.bad r1874))) (.bad r1803))) (.branch 4 2 (.branch 6 1 .skip (.bad r921)) (.bad r2361))) (.bad r1046)) (.bad r1802))))
theorem valid456 : node456.valid ![2,6,0,4,0,0,0] ![2,9,0,4,3,2,2]=true := by decide +kernel
def node457 : Tree := (.branch 1 9 (.branch 4 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 8 .skip (.bad r2405)) (.bad r809))) (.bad r1646))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 5 (.branch 5 1 .skip (.bad r809)) (.bad r4046))) (.bad r1646))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 1 7 .skip (.bad r2808))) (.branch 4 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2749))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r922)) (.bad r2361)) (.bad r3437))) (.bad r921))) (.bad r1647)) (.bad r2748))) .skip)
theorem valid457 : node457.valid ![3,6,0,4,0,0,0] ![5,9,0,4,3,2,2]=true := by decide +kernel
def node458 : Tree := .branch 0 3 node456 node457
theorem valid458 : node458.valid ![2,6,0,4,0,0,0] ![5,9,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid456,valid457⟩
def node459 : Tree := (.branch 1 7 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r924)) (.bad r811)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r573)) (.bad r693))) (.bad r925))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1735))) (.branch 3 7 (.branch 6 1 .skip (.bad r926)) (.bad r2327))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r927)) (.bad r813)) (.bad r1734))) (.bad r812)) (.bad r2326))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 7 (.branch 3 6 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r1283))) (.branch 4 2 (.branch 1 9 .skip (.bad r1930)) (.bad r1049))) (.bad r1805))) (.branch 4 1 (.branch 3 6 .skip (.branch 1 8 (.branch 3 7 .skip (.bad r1050)) (.bad r1876))) (.bad r2363))) (.branch 6 1 (.branch 3 7 (.branch 4 2 (.branch 3 6 (.branch 4 1 .skip (.branch 1 8 .skip (.bad r1875))) (.branch 1 8 (.branch 4 1 .skip (.bad r1048)) (.bad r2407))) (.bad r811)) (.bad r1051)) (.bad r1804))) (.bad r2364)) (.bad r2362)))
theorem valid459 : node459.valid ![2,6,0,5,0,0,0] ![2,9,0,8,2,2,1]=true := by decide +kernel
def node460 : Tree := (.branch 1 9 (.branch 3 6 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r924)) (.bad r811)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 2 .skip (.bad r2406))) (.bad r2809))) (.bad r2362))) (.branch 1 8 (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3441))) (.bad r3439)) .skip)) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r925)) (.bad r2363)) (.bad r3440))) (.bad r2750))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 3 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2364)) (.bad r3443)))) (.branch 0 4 (.branch 1 7 (.branch 3 7 .skip (.bad r1735)) (.bad r2810)) (.bad r3442))) (.branch 3 7 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2407)) (.bad r3542))) (.bad r926)) (.bad r2327))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 1 8 .skip (.bad r2866)) (.bad r813)) (.bad r1734)) (.bad r2751))) (.bad r812)) (.bad r2326))) .skip)
theorem valid460 : node460.valid ![3,6,0,5,0,0,0] ![5,9,0,8,2,2,1]=true := by decide +kernel
def node461 : Tree := .branch 0 3 node459 node460
theorem valid461 : node461.valid ![2,6,0,5,0,0,0] ![5,9,0,8,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid459,valid460⟩
def node462 : Tree := (.bad r1733)
theorem valid462 : node462.valid ![2,6,0,5,3,0,0] ![5,9,0,8,3,2,1]=true := by decide +kernel
def node463 : Tree := .branch 4 3 node461 node462
theorem valid463 : node463.valid ![2,6,0,5,0,0,0] ![5,9,0,8,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid461,valid462⟩
def node464 : Tree := (.bad r923)
theorem valid464 : node464.valid ![2,6,0,5,0,0,2] ![5,9,0,8,3,2,2]=true := by decide +kernel
def node465 : Tree := .branch 6 2 node463 node464
theorem valid465 : node465.valid ![2,6,0,5,0,0,0] ![5,9,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid463,valid464⟩
def node466 : Tree := .branch 3 5 node458 node465
theorem valid466 : node466.valid ![2,6,0,4,0,0,0] ![5,9,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid458,valid465⟩
def node467 : Tree := .skip
theorem valid467 : node467.valid ![2,10,0,4,0,0,0] ![5,10,0,8,3,2,2]=true := by decide +kernel
def node468 : Tree := .branch 1 10 node466 node467
theorem valid468 : node468.valid ![2,6,0,4,0,0,0] ![5,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid466,valid467⟩
def node469 : Tree := .branch 0 2 node455 node468
theorem valid469 : node469.valid ![1,6,0,4,0,0,0] ![5,10,0,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid455,valid468⟩
def node470 : Tree := (.bad r928)
theorem valid470 : node470.valid ![1,6,0,9,0,0,0] ![5,10,0,9,3,2,2]=true := by decide +kernel
def node471 : Tree := .branch 3 9 node469 node470
theorem valid471 : node471.valid ![1,6,0,4,0,0,0] ![5,10,0,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid469,valid470⟩
def node472 : Tree := (.bad r920)
theorem valid472 : node472.valid ![1,6,0,4,0,3,0] ![5,10,0,9,3,3,2]=true := by decide +kernel
def node473 : Tree := .branch 5 3 node471 node472
theorem valid473 : node473.valid ![1,6,0,4,0,0,0] ![5,10,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid471,valid472⟩
def node474 : Tree := .branch 1 6 node450 node473
theorem valid474 : node474.valid ![1,5,0,4,0,0,0] ![5,10,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid450,valid473⟩
def node475 : Tree := .branch 0 1 node439 node474
theorem valid475 : node475.valid ![0,5,0,4,0,0,0] ![5,10,0,9,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid439,valid474⟩
def node476 : Tree := (.bad r810)
theorem valid476 : node476.valid ![0,5,0,4,4,0,0] ![5,10,0,9,4,3,2]=true := by decide +kernel
def node477 : Tree := .branch 4 4 node475 node476
theorem valid477 : node477.valid ![0,5,0,4,0,0,0] ![5,10,0,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid475,valid476⟩
def node478 : Tree := (.bad r462)
theorem valid478 : node478.valid ![0,5,0,4,5,0,0] ![5,10,0,9,5,3,2]=true := by decide +kernel
def node479 : Tree := .branch 4 5 node477 node478
theorem valid479 : node479.valid ![0,5,0,4,0,0,0] ![5,10,0,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid477,valid478⟩
def node480 : Tree := (.bad r689)
theorem valid480 : node480.valid ![0,5,0,4,0,0,3] ![5,10,0,9,5,3,3]=true := by decide +kernel
def node481 : Tree := .branch 6 3 node479 node480
theorem valid481 : node481.valid ![0,5,0,4,0,0,0] ![5,10,0,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid479,valid480⟩
def node482 : Tree := .branch 3 4 node428 node481
theorem valid482 : node482.valid ![0,5,0,3,0,0,0] ![5,10,0,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid428,valid481⟩
def node483 : Tree := (.bad r806)
theorem valid483 : node483.valid ![0,5,0,3,0,4,0] ![5,10,0,9,5,4,3]=true := by decide +kernel
def node484 : Tree := .branch 5 4 node482 node483
theorem valid484 : node484.valid ![0,5,0,3,0,0,0] ![5,10,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid482,valid483⟩
def node485 : Tree := .branch 1 5 node397 node484
theorem valid485 : node485.valid ![0,4,0,3,0,0,0] ![5,10,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid397,valid484⟩
def node486 : Tree := .branch 3 3 node370 node485
theorem valid486 : node486.valid ![0,4,0,2,0,0,0] ![5,10,0,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid370,valid485⟩
def node487 : Tree := (.bad r685)
theorem valid487 : node487.valid ![0,4,0,2,6,0,0] ![5,10,0,9,6,4,3]=true := by decide +kernel
def node488 : Tree := .branch 4 6 node486 node487
theorem valid488 : node488.valid ![0,4,0,2,0,0,0] ![5,10,0,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid486,valid487⟩
def node489 : Tree := .branch 1 4 node329 node488
theorem valid489 : node489.valid ![0,3,0,2,0,0,0] ![5,10,0,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid329,valid488⟩
def node490 : Tree := (.bad r579)
theorem valid490 : node490.valid ![0,3,0,10,0,0,0] ![5,10,0,10,6,4,3]=true := by decide +kernel
def node491 : Tree := .branch 3 10 node489 node490
theorem valid491 : node491.valid ![0,3,0,2,0,0,0] ![5,10,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid489,valid490⟩
def node492 : Tree := .branch 1 3 node294 node491
theorem valid492 : node492.valid ![0,2,0,2,0,0,0] ![5,10,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid294,valid491⟩
def node493 : Tree := .branch 1 2 node259 node492
theorem valid493 : node493.valid ![0,1,0,2,0,0,0] ![5,10,0,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid259,valid492⟩
def node494 : Tree := (.bad r364)
theorem valid494 : node494.valid ![0,1,0,11,0,0,0] ![5,10,0,11,6,4,3]=true := by decide +kernel
def node495 : Tree := .branch 3 11 node493 node494
theorem valid495 : node495.valid ![0,1,0,2,0,0,0] ![5,10,0,11,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid493,valid494⟩
def node496 : Tree := (.bad r364)
theorem valid496 : node496.valid ![0,1,0,12,0,0,0] ![5,10,0,12,6,4,3]=true := by decide +kernel
def node497 : Tree := .branch 3 12 node495 node496
theorem valid497 : node497.valid ![0,1,0,2,0,0,0] ![5,10,0,12,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid495,valid496⟩
def node498 : Tree := .branch 1 1 node224 node497
theorem valid498 : node498.valid ![0,0,0,2,0,0,0] ![5,10,0,12,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid224,valid497⟩
def node499 : Tree := (.bad r49)
theorem valid499 : node499.valid ![0,0,0,2,7,0,0] ![5,10,0,12,7,4,3]=true := by decide +kernel
def node500 : Tree := .branch 4 7 node498 node499
theorem valid500 : node500.valid ![0,0,0,2,0,0,0] ![5,10,0,12,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid498,valid499⟩
def node501 : Tree := (.bad r40)
theorem valid501 : node501.valid ![0,0,0,2,0,5,0] ![5,10,0,12,7,5,3]=true := by decide +kernel
def node502 : Tree := .branch 5 5 node500 node501
theorem valid502 : node502.valid ![0,0,0,2,0,0,0] ![5,10,0,12,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid500,valid501⟩
def node503 : Tree := (.bad r38)
theorem valid503 : node503.valid ![0,0,0,2,0,0,4] ![5,10,0,12,7,5,4]=true := by decide +kernel
def node504 : Tree := .branch 6 4 node502 node503
theorem valid504 : node504.valid ![0,0,0,2,0,0,0] ![5,10,0,12,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid502,valid503⟩
def node505 : Tree := .branch 3 2 node189 node504
theorem valid505 : node505.valid ![0,0,0,1,0,0,0] ![5,10,0,12,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid189,valid504⟩
def node506 : Tree := .branch 3 1 node96 node505
theorem valid506 : node506.valid ![0,0,0,0,0,0,0] ![5,10,0,12,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid96,valid505⟩
def node507 : Tree := (.branch 5 3 .skip (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r2)) (.bad r3))))
theorem valid507 : node507.valid ![0,0,1,0,0,0,0] ![5,0,1,0,0,5,4]=true := by decide +kernel
def node508 : Tree := (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r7))))
theorem valid508 : node508.valid ![0,0,1,0,1,0,0] ![5,0,1,0,1,4,3]=true := by decide +kernel
def node509 : Tree := (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r101))) (.bad r100))) (.bad r18))) (.bad r15)) (.bad r13)))
theorem valid509 : node509.valid ![0,0,1,0,2,0,0] ![0,0,1,0,7,4,3]=true := by decide +kernel
def node510 : Tree := (.branch 4 3 (.branch 5 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8)))) (.bad r11))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 4 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r14))) (.branch 5 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.bad r18))) (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r99))) (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 6 (.branch 5 1 .skip (.bad r20)) (.bad r101))) (.bad r100))) (.branch 4 5 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r17))) (.branch 5 2 (.branch 6 2 (.branch 4 6 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 7 .skip (.branch 5 1 .skip (.bad r23)))) (.bad r101))) (.bad r19)) (.bad r100)))) (.bad r18)))) (.bad r15)) (.bad r13)))
theorem valid510 : node510.valid ![1,0,1,0,2,0,0] ![5,0,1,0,7,4,3]=true := by decide +kernel
def node511 : Tree := .branch 0 1 node509 node510
theorem valid511 : node511.valid ![0,0,1,0,2,0,0] ![5,0,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid509,valid510⟩
def node512 : Tree := .branch 4 2 node508 node511
theorem valid512 : node512.valid ![0,0,1,0,1,0,0] ![5,0,1,0,7,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid508,valid511⟩
def node513 : Tree := (.bad r97)
theorem valid513 : node513.valid ![0,0,1,0,1,5,0] ![5,0,1,0,7,5,3]=true := by decide +kernel
def node514 : Tree := .branch 5 5 node512 node513
theorem valid514 : node514.valid ![0,0,1,0,1,0,0] ![5,0,1,0,7,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid512,valid513⟩
def node515 : Tree := (.bad r96)
theorem valid515 : node515.valid ![0,0,1,0,1,0,4] ![5,0,1,0,7,5,4]=true := by decide +kernel
def node516 : Tree := .branch 6 4 node514 node515
theorem valid516 : node516.valid ![0,0,1,0,1,0,0] ![5,0,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid514,valid515⟩
def node517 : Tree := .branch 4 1 node507 node516
theorem valid517 : node517.valid ![0,0,1,0,0,0,0] ![5,0,1,0,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid507,valid516⟩
def node518 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r102))) (.bad r1))))
theorem valid518 : node518.valid ![0,0,1,1,0,0,0] ![5,0,1,1,0,5,4]=true := by decide +kernel
def node519 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 .skip (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.bad r34))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid519 : node519.valid ![0,0,1,1,1,0,0] ![0,0,1,1,6,4,3]=true := by decide +kernel
def node520 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.bad r34))) (.bad r105))) (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r35)) (.bad r37)))) (.bad r34))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r35))) (.branch 5 1 (.branch 4 6 .skip (.bad r36)) (.bad r106))) (.bad r34)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid520 : node520.valid ![1,0,1,1,1,0,0] ![5,0,1,1,6,4,3]=true := by decide +kernel
def node521 : Tree := .branch 0 1 node519 node520
theorem valid521 : node521.valid ![0,0,1,1,1,0,0] ![5,0,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid519,valid520⟩
def node522 : Tree := (.bad r29)
theorem valid522 : node522.valid ![0,0,1,1,1,5,0] ![5,0,1,1,6,5,3]=true := by decide +kernel
def node523 : Tree := .branch 5 5 node521 node522
theorem valid523 : node523.valid ![0,0,1,1,1,0,0] ![5,0,1,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid521,valid522⟩
def node524 : Tree := (.bad r27)
theorem valid524 : node524.valid ![0,0,1,1,1,0,4] ![5,0,1,1,6,5,4]=true := by decide +kernel
def node525 : Tree := .branch 6 4 node523 node524
theorem valid525 : node525.valid ![0,0,1,1,1,0,0] ![5,0,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid523,valid524⟩
def node526 : Tree := .branch 4 1 node518 node525
theorem valid526 : node526.valid ![0,0,1,1,0,0,0] ![5,0,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid518,valid525⟩
def node527 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 5 4 (.branch 0 1 (.branch 4 2 (.branch 6 3 .skip (.branch 5 1 .skip (.bad r28))) (.branch 6 3 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 4 4 (.branch 5 3 .skip (.bad r45)) (.bad r47))) (.bad r112))) (.bad r111))) (.bad r43))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 6 3 (.branch 0 2 (.branch 4 3 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r30))) (.branch 6 2 (.branch 5 3 (.branch 4 4 .skip (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r48))) (.bad r47))) (.bad r45)) (.bad r111))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 .skip (.branch 5 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r48)) (.bad r112))) (.bad r47))) (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 .skip (.bad r36))) (.branch 4 5 (.branch 6 1 .skip (.bad r46)) (.bad r112))) (.bad r47)))) (.bad r45)) (.bad r111)))) (.bad r43)))) (.bad r109)))
theorem valid527 : node527.valid ![0,0,1,2,0,0,0] ![5,0,1,2,6,4,3]=true := by decide +kernel
def node528 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 .skip (.bad r57)) (.bad r116))) (.bad r115))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid528 : node528.valid ![0,0,1,3,0,0,0] ![0,0,1,3,5,4,3]=true := by decide +kernel
def node529 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r42))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 .skip (.bad r57)) (.bad r116))) (.bad r115))) (.bad r55))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r54))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 .skip (.bad r57)) (.bad r116))) (.bad r115))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r58))) (.bad r116))) (.bad r56)) (.bad r115)))) (.bad r55)))) (.bad r53)) (.bad r52)))
theorem valid529 : node529.valid ![1,0,1,3,0,0,0] ![5,0,1,3,5,4,3]=true := by decide +kernel
def node530 : Tree := .branch 0 1 node528 node529
theorem valid530 : node530.valid ![0,0,1,3,0,0,0] ![5,0,1,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid528,valid529⟩
def node531 : Tree := (.branch 0 1 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.bad r64))) (.bad r118))) (.branch 0 2 (.branch 4 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r60))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 4 .skip (.bad r67)) (.bad r119))) (.bad r64))) (.bad r118))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 4 4 .skip (.bad r67)) (.bad r119))) (.bad r64))) (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r65)) (.bad r67)))) (.branch 5 1 (.branch 4 4 .skip (.bad r66)) (.bad r119))) (.bad r64)))) (.bad r118)))))
theorem valid531 : node531.valid ![0,0,1,4,0,0,0] ![5,0,1,4,4,3,2]=true := by decide +kernel
def node532 : Tree := (.branch 3 6 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 6 2 (.branch 5 3 (.branch 4 2 .skip (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r73)) (.bad r123))) (.bad r72))) (.bad r70)) (.bad r122))) (.branch 5 3 (.branch 4 4 (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 .skip (.bad r78)) (.bad r125))) (.bad r124))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 5 1 .skip (.branch 6 1 (.branch 4 2 .skip (.bad r84)) (.bad r126))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r130))) (.branch 5 1 (.branch 6 1 .skip (.bad r87)) (.bad r128))) (.bad r86)) (.bad r129))) (.bad r127)) (.bad r81))) (.bad r80)) (.bad r76)))
theorem valid532 : node532.valid ![0,0,1,5,0,0,0] ![0,0,1,10,4,3,2]=true := by decide +kernel
def node533 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 3 (.branch 4 2 .skip (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r73)) (.bad r123))) (.bad r72))) (.bad r70)) (.bad r122))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r73)) (.bad r123))) (.bad r72))) (.branch 4 4 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r123)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r63)) (.bad r71))) (.bad r73))) (.bad r2489))) (.bad r70)) (.bad r122))))
theorem valid533 : node533.valid ![1,0,1,5,0,0,0] ![5,0,1,5,4,3,2]=true := by decide +kernel
def node534 : Tree := (.branch 3 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r75))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r79))) (.bad r125))) (.bad r77)) (.bad r124))) (.branch 6 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r82))) (.branch 5 1 (.branch 4 2 .skip (.bad r83)) (.bad r126))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r131))) (.branch 5 1 (.branch 6 1 .skip (.bad r87)) (.bad r128))) (.bad r86)) (.bad r129))) (.bad r127)) (.bad r81)))
theorem valid534 : node534.valid ![1,0,1,6,0,0,0] ![1,0,1,10,3,2,2]=true := by decide +kernel
def node535 : Tree := (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r79))) (.bad r125))) (.bad r77)) (.bad r124))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r75)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r125))) (.branch 4 2 (.branch 6 1 .skip (.bad r78)) (.bad r2490))) (.bad r77)) (.bad r124))))
theorem valid535 : node535.valid ![2,0,1,6,0,0,0] ![5,0,1,6,3,2,2]=true := by decide +kernel
def node536 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r82)) (.bad r84)))) (.branch 5 1 (.branch 4 2 .skip (.bad r83)) (.bad r126))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 10 .skip (.branch 6 1 .skip (.bad r91))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r131))) (.branch 3 9 (.branch 6 1 .skip (.bad r87)) (.bad r2004))) (.bad r86)) (.bad r129))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r83))) (.branch 6 1 (.branch 4 2 .skip (.bad r84)) (.bad r126))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 9 .skip (.bad r130))) (.branch 3 9 (.branch 6 1 .skip (.bad r85)) (.bad r131))) (.branch 3 9 (.branch 5 1 (.branch 6 1 .skip (.bad r87)) (.bad r128)) (.bad r2004))) (.bad r129))) (.bad r2491))) (.bad r127)) (.bad r81))
theorem valid536 : node536.valid ![2,0,1,7,0,0,0] ![5,0,1,10,3,2,2]=true := by decide +kernel
def node537 : Tree := .branch 3 7 node535 node536
theorem valid537 : node537.valid ![2,0,1,6,0,0,0] ![5,0,1,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid535,valid536⟩
def node538 : Tree := .branch 0 2 node534 node537
theorem valid538 : node538.valid ![1,0,1,6,0,0,0] ![5,0,1,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid534,valid537⟩
def node539 : Tree := (.bad r80)
theorem valid539 : node539.valid ![1,0,1,6,4,0,0] ![5,0,1,10,4,2,2]=true := by decide +kernel

end
end Profile60

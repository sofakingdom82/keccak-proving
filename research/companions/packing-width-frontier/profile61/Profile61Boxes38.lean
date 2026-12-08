import Profile61Boxes29
import Profile61Boxes31
import Profile61Boxes33
import Profile61Boxes34
import Profile61Boxes35
import Profile61Boxes36
import Profile61Boxes37
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3420 : Tree := .branch 0 1 node3398 node3419
theorem valid3420 : node3420.valid ![0,5,2,3,0,0,0,0] ![5,10,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3398,valid3419⟩
def node3421 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1550))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r330))) (.branch 6 1 (.branch 7 1 .skip (.bad r908)) (.bad r1117))) (.bad r259)) (.bad r907))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r910)) (.bad r1119)) (.bad r1523))) (.bad r331)) (.bad r1118)) (.bad r1340)))
theorem valid3421 : node3421.valid ![0,5,2,4,0,0,0,0] ![0,5,2,4,3,2,2,2]=true := by decide +kernel
def node3422 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r912)) (.bad r1309)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1526)) (.bad r1343))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r913)) (.bad r1120)) (.bad r1342))) (.branch 4 2 (.branch 5 2 (.branch 3 7 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r341))) (.branch 6 1 (.branch 7 1 .skip (.bad r718)) (.bad r914))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r915)) (.bad r1311)) (.bad r1122))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 (.branch 3 9 .skip (.row 15)) (.bad r916))) (.bad r1312)) (.bad r1123)) (.bad r1552))) (.bad r1310)) (.bad r1551))) (.bad r1121)) (.bad r911)) (.bad r1525))
theorem valid3422 : node3422.valid ![0,5,2,5,0,0,0,0] ![0,5,2,9,3,2,2,2]=true := by decide +kernel
def node3423 : Tree := .branch 3 5 node3421 node3422
theorem valid3423 : node3423.valid ![0,5,2,4,0,0,0,0] ![0,5,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3421,valid3422⟩
def node3424 : Tree := (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1523))) (.branch 5 1 (.branch 6 1 .skip (.bad r1341)) (.bad r1742))) (.bad r1118)) (.bad r1340))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r908)) (.bad r1119))) (.bad r1524)) (.bad r1550))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1551)) (.bad r1749)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1343)) (.bad r1747))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r1120)) (.bad r1745)) (.bad r1748))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1552)) (.bad r1526)) (.bad r1342)) (.bad r1746))) (.bad r1525)) (.bad r1744)))
theorem valid3424 : node3424.valid ![0,6,2,4,0,0,0,0] ![0,6,2,7,2,2,2,1]=true := by decide +kernel
def node3425 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1742)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1958)) (.bad r1960))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1341)) (.bad r1550)) (.bad r1959))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1747))) (.branch 3 6 (.branch 7 1 .skip (.bad r1120)) (.bad r1748))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1342)) (.bad r1962))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1749)) (.bad r1343)) (.bad r1745)) (.bad r1746))) (.bad r1744)) (.bad r1961)))
theorem valid3425 : node3425.valid ![0,7,2,4,0,0,0,0] ![0,7,2,7,2,2,1,1]=true := by decide +kernel
def node3426 : Tree := (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1961)) (.bad r2159)))) (.branch 4 2 (.branch 3 5 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 6 .skip (.bad r2552))) (.bad r2383))) (.bad r2381))) (.branch 3 5 (.branch 4 1 (.branch 1 10 .skip (.bad r2550)) (.bad r1960)) (.bad r2157))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r2155)) (.bad r2158))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 1 9 (.branch 3 6 .skip (.bad r1962)) (.bad r2382))) (.bad r1958)) (.bad r1959)) (.bad r2156))) (.bad r2160)) (.bad r2154))
theorem valid3426 : node3426.valid ![0,8,2,4,0,0,0,0] ![0,10,2,7,2,2,1,1]=true := by decide +kernel
def node3427 : Tree := .branch 1 8 node3425 node3426
theorem valid3427 : node3427.valid ![0,7,2,4,0,0,0,0] ![0,10,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3425,valid3426⟩
def node3428 : Tree := (.bad r1957)
theorem valid3428 : node3428.valid ![0,7,2,4,0,0,2,0] ![0,10,2,7,2,2,2,1]=true := by decide +kernel
def node3429 : Tree := .branch 6 2 node3427 node3428
theorem valid3429 : node3429.valid ![0,7,2,4,0,0,0,0] ![0,10,2,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3427,valid3428⟩
def node3430 : Tree := .branch 1 7 node3424 node3429
theorem valid3430 : node3430.valid ![0,6,2,4,0,0,0,0] ![0,10,2,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3424,valid3429⟩
def node3431 : Tree := (.bad r1750)
theorem valid3431 : node3431.valid ![0,6,2,8,0,0,0,0] ![0,10,2,8,2,2,2,1]=true := by decide +kernel
def node3432 : Tree := .branch 3 8 node3430 node3431
theorem valid3432 : node3432.valid ![0,6,2,4,0,0,0,0] ![0,10,2,8,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3430,valid3431⟩
def node3433 : Tree := (.bad r1726)
theorem valid3433 : node3433.valid ![0,6,2,9,0,0,0,0] ![0,10,2,9,2,2,2,1]=true := by decide +kernel
def node3434 : Tree := .branch 3 9 node3432 node3433
theorem valid3434 : node3434.valid ![0,6,2,4,0,0,0,0] ![0,10,2,9,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3432,valid3433⟩
def node3435 : Tree := (.bad r1743)
theorem valid3435 : node3435.valid ![0,6,2,4,3,0,0,0] ![0,10,2,9,3,2,2,1]=true := by decide +kernel
def node3436 : Tree := .branch 4 3 node3434 node3435
theorem valid3436 : node3436.valid ![0,6,2,4,0,0,0,0] ![0,10,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3434,valid3435⟩
def node3437 : Tree := (.bad r1720)
theorem valid3437 : node3437.valid ![0,6,2,4,0,0,0,2] ![0,10,2,9,3,2,2,2]=true := by decide +kernel
def node3438 : Tree := .branch 7 2 node3436 node3437
theorem valid3438 : node3438.valid ![0,6,2,4,0,0,0,0] ![0,10,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3436,valid3437⟩
def node3439 : Tree := .branch 1 6 node3423 node3438
theorem valid3439 : node3439.valid ![0,5,2,4,0,0,0,0] ![0,10,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3423,valid3438⟩
def node3440 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 6 1 (.branch 5 2 .skip (.bad r908)) (.bad r1550))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1524))) (.branch 4 2 (.branch 7 1 .skip (.bad r909)) (.bad r1341))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1119)) (.bad r1523)) (.bad r2959))) (.bad r1118)) (.bad r1340))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1551)) (.bad r2963)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1343)) (.bad r2962))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1123)) (.bad r1120)) (.bad r2961))) (.branch 6 1 (.branch 7 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1309)) (.bad r1122))) (.bad r1552)) (.bad r1526)) (.bad r1342))) (.bad r1121)) (.bad r1525)) (.bad r2960)))
theorem valid3440 : node3440.valid ![1,5,2,4,0,0,0,0] ![1,5,2,7,3,2,2,1]=true := by decide +kernel
def node3441 : Tree := (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r907)) (.bad r1117)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1523))) (.branch 5 1 (.branch 6 1 .skip (.bad r1341)) (.bad r2959))) (.bad r1118)) (.bad r1340))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r908)) (.bad r1119))) (.bad r1524)) (.bad r1550))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1551)) (.bad r2963)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1343)) (.bad r2962))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r1120)) (.bad r2961)) (.bad r4042))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1552)) (.bad r1526)) (.bad r1342)) (.bad r4041))) (.bad r1525)) (.bad r2960)))
theorem valid3441 : node3441.valid ![2,5,2,4,0,0,0,0] ![2,5,2,7,2,2,2,1]=true := by decide +kernel
def node3442 : Tree := (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r2959)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1524)) (.bad r5882))) (.bad r4789))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r1117)) (.bad r1523)) (.bad r5880))) (.bad r1341)) (.bad r1550))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r2962))) (.branch 3 6 (.branch 7 1 .skip (.bad r1120)) (.bad r4042))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1342)) (.bad r4791))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r2963)) (.bad r5885))) (.bad r1343)) (.bad r2961)) (.bad r4041))) (.bad r2960)) (.bad r4790))) (.bad r4788))
theorem valid3442 : node3442.valid ![3,5,2,4,0,0,0,0] ![5,5,2,7,2,2,2,1]=true := by decide +kernel
def node3443 : Tree := .branch 0 3 node3441 node3442
theorem valid3443 : node3443.valid ![2,5,2,4,0,0,0,0] ![5,5,2,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3441,valid3442⟩
def node3444 : Tree := (.bad r4040)
theorem valid3444 : node3444.valid ![2,5,2,4,3,0,0,0] ![5,5,2,7,3,2,2,1]=true := by decide +kernel
def node3445 : Tree := .branch 4 3 node3443 node3444
theorem valid3445 : node3445.valid ![2,5,2,4,0,0,0,0] ![5,5,2,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3443,valid3444⟩
def node3446 : Tree := .branch 0 2 node3440 node3445
theorem valid3446 : node3446.valid ![1,5,2,4,0,0,0,0] ![5,5,2,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3440,valid3445⟩
def node3447 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1742)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1524)) (.bad r3108))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1117)) (.bad r1523))) (.bad r1341)) (.bad r1550))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1747))) (.branch 3 6 (.branch 7 1 .skip (.bad r1120)) (.bad r1748))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1342)) (.bad r3110))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1749)) (.bad r1343)) (.bad r1745)) (.bad r1746))) (.bad r1744)) (.bad r3109)))
theorem valid3447 : node3447.valid ![1,6,2,4,0,0,0,0] ![1,6,2,7,2,2,1,1]=true := by decide +kernel
def node3448 : Tree := (.branch 5 2 (.branch 3 7 (.branch 1 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1961)) (.bad r3234)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1960)) (.bad r3233))) (.branch 4 1 (.branch 7 1 (.branch 3 6 .skip (.bad r1748)) (.bad r1550)) (.bad r3232))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1742)) (.bad r1746))) (.bad r1962)) (.bad r1958)) (.bad r1959))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.branch 3 6 .skip (.bad r2552))) (.branch 1 9 (.branch 3 5 .skip (.bad r2157)) (.bad r3444))) (.branch 3 5 (.branch 7 1 (.branch 1 10 .skip (.bad r2551)) (.bad r1550)) (.bad r2158))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r1958)) (.bad r1959)) (.bad r3355))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 1 9 (.branch 3 6 .skip (.bad r2159)) (.bad r2383))) (.bad r1960)) (.bad r2155)) (.bad r2156))) (.bad r3354))) (.bad r3235)) (.bad r3231))
theorem valid3448 : node3448.valid ![1,7,2,4,0,0,0,0] ![1,10,2,7,2,2,1,1]=true := by decide +kernel
def node3449 : Tree := .branch 1 7 node3447 node3448
theorem valid3449 : node3449.valid ![1,6,2,4,0,0,0,0] ![1,10,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3447,valid3448⟩
def node3450 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1340)) (.bad r1742)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3108)) (.bad r4106))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1341)) (.bad r1550)) (.bad r4105))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1747))) (.branch 3 6 (.branch 7 1 .skip (.bad r1120)) (.bad r1748))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r1526)) (.bad r1342)) (.bad r3110))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1343)) (.bad r1745)) (.bad r1746)) (.bad r4107))) (.bad r1744)) (.bad r3109)))
theorem valid3450 : node3450.valid ![2,6,2,4,0,0,0,0] ![2,6,2,7,2,2,1,1]=true := by decide +kernel
def node3451 : Tree := (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r1961)) (.bad r3234)))) (.branch 4 2 (.branch 3 5 .skip (.branch 4 1 (.branch 1 9 .skip (.branch 3 6 .skip (.bad r3445))) (.bad r4254))) (.bad r3354))) (.branch 3 5 (.branch 4 1 (.branch 1 9 .skip (.bad r3444)) (.bad r1960)) (.bad r3233))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r1550)) (.bad r3232)) (.bad r4177))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 1 8 (.branch 3 6 .skip (.bad r1962)) (.bad r3355))) (.bad r1958)) (.bad r1959)) (.bad r4176))) (.bad r3235)) (.bad r3231))
theorem valid3451 : node3451.valid ![2,7,2,4,0,0,0,0] ![2,9,2,7,2,2,1,1]=true := by decide +kernel
def node3452 : Tree := .branch 1 7 node3450 node3451
theorem valid3452 : node3452.valid ![2,6,2,4,0,0,0,0] ![2,9,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3450,valid3451⟩
def node3453 : Tree := (.branch 5 2 (.branch 1 9 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 4 1 .skip (.branch 3 6 (.branch 3 5 (.branch 1 8 .skip (.branch 4 2 .skip (.bad r3354))) (.branch 4 2 (.branch 1 8 .skip (.bad r4254)) (.bad r3109))) (.bad r4107))) (.branch 1 8 (.branch 4 1 .skip (.branch 3 6 (.branch 0 5 (.branch 4 2 .skip (.branch 1 7 (.branch 3 5 .skip (.bad r3109)) (.bad r4979))) (.branch 1 7 (.branch 4 2 .skip (.bad r7100)) .skip)) (.bad r4107))) .skip)) (.branch 3 5 (.branch 4 1 (.branch 1 8 .skip (.bad r5074)) (.bad r4106)) (.bad r4877))) (.branch 4 1 (.branch 7 1 (.branch 3 6 (.branch 3 5 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4177)) (.bad r6094))) (.bad r1748)) (.bad r1550)) (.bad r4876))) (.branch 6 1 (.branch 7 1 (.branch 3 6 (.branch 4 2 (.branch 3 5 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4176)) (.bad r6093))) (.branch 1 7 (.branch 4 1 .skip (.bad r1746)) (.bad r4980))) (.bad r1742)) (.bad r3110)) (.bad r3108)) (.bad r4105))) (.bad r4878)) .skip) (.bad r4875))
theorem valid3453 : node3453.valid ![3,6,2,4,0,0,0,0] ![5,9,2,7,2,2,1,1]=true := by decide +kernel
def node3454 : Tree := .branch 0 3 node3452 node3453
theorem valid3454 : node3454.valid ![2,6,2,4,0,0,0,0] ![5,9,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3452,valid3453⟩
def node3455 : Tree := .skip
theorem valid3455 : node3455.valid ![2,10,2,4,0,0,0,0] ![5,10,2,7,2,2,1,1]=true := by decide +kernel
def node3456 : Tree := .branch 1 10 node3454 node3455
theorem valid3456 : node3456.valid ![2,6,2,4,0,0,0,0] ![5,10,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3454,valid3455⟩
def node3457 : Tree := .branch 0 2 node3449 node3456
theorem valid3457 : node3457.valid ![1,6,2,4,0,0,0,0] ![5,10,2,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3449,valid3456⟩
def node3458 : Tree := (.bad r1743)
theorem valid3458 : node3458.valid ![1,6,2,4,3,0,0,0] ![5,10,2,7,3,2,1,1]=true := by decide +kernel
def node3459 : Tree := .branch 4 3 node3457 node3458
theorem valid3459 : node3459.valid ![1,6,2,4,0,0,0,0] ![5,10,2,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3457,valid3458⟩
def node3460 : Tree := (.bad r3107)
theorem valid3460 : node3460.valid ![1,6,2,4,0,0,2,0] ![5,10,2,7,3,2,2,1]=true := by decide +kernel
def node3461 : Tree := .branch 6 2 node3459 node3460
theorem valid3461 : node3461.valid ![1,6,2,4,0,0,0,0] ![5,10,2,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3459,valid3460⟩
def node3462 : Tree := .branch 1 6 node3446 node3461
theorem valid3462 : node3462.valid ![1,5,2,4,0,0,0,0] ![5,10,2,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3446,valid3461⟩
def node3463 : Tree := (.bad r2964)
theorem valid3463 : node3463.valid ![1,5,2,8,0,0,0,0] ![5,10,2,8,3,2,2,1]=true := by decide +kernel
def node3464 : Tree := .branch 3 8 node3462 node3463
theorem valid3464 : node3464.valid ![1,5,2,4,0,0,0,0] ![5,10,2,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3462,valid3463⟩
def node3465 : Tree := (.bad r2945)
theorem valid3465 : node3465.valid ![1,5,2,9,0,0,0,0] ![5,10,2,9,3,2,2,1]=true := by decide +kernel
def node3466 : Tree := .branch 3 9 node3464 node3465
theorem valid3466 : node3466.valid ![1,5,2,4,0,0,0,0] ![5,10,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3464,valid3465⟩
def node3467 : Tree := (.bad r2864)
theorem valid3467 : node3467.valid ![1,5,2,4,0,0,0,2] ![5,10,2,9,3,2,2,2]=true := by decide +kernel
def node3468 : Tree := .branch 7 2 node3466 node3467
theorem valid3468 : node3468.valid ![1,5,2,4,0,0,0,0] ![5,10,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3466,valid3467⟩
def node3469 : Tree := .branch 0 1 node3439 node3468
theorem valid3469 : node3469.valid ![0,5,2,4,0,0,0,0] ![5,10,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3439,valid3468⟩
def node3470 : Tree := (.bad r1307)
theorem valid3470 : node3470.valid ![0,5,2,4,4,0,0,0] ![5,10,2,9,4,2,2,2]=true := by decide +kernel
def node3471 : Tree := .branch 4 4 node3469 node3470
theorem valid3471 : node3471.valid ![0,5,2,4,0,0,0,0] ![5,10,2,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3469,valid3470⟩
def node3472 : Tree := (.bad r1522)
theorem valid3472 : node3472.valid ![0,5,2,4,0,3,0,0] ![5,10,2,9,4,3,2,2]=true := by decide +kernel
def node3473 : Tree := .branch 5 3 node3471 node3472
theorem valid3473 : node3473.valid ![0,5,2,4,0,0,0,0] ![5,10,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3471,valid3472⟩
def node3474 : Tree := .branch 3 4 node3420 node3473
theorem valid3474 : node3474.valid ![0,5,2,3,0,0,0,0] ![5,10,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3420,valid3473⟩
def node3475 : Tree := .branch 1 5 node3387 node3474
theorem valid3475 : node3475.valid ![0,4,2,3,0,0,0,0] ![5,10,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3387,valid3474⟩
def node3476 : Tree := (.bad r902)
theorem valid3476 : node3476.valid ![0,4,2,3,0,4,0,0] ![5,10,2,9,4,4,2,2]=true := by decide +kernel
def node3477 : Tree := .branch 5 4 node3475 node3476
theorem valid3477 : node3477.valid ![0,4,2,3,0,0,0,0] ![5,10,2,9,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3475,valid3476⟩
def node3478 : Tree := (.bad r1336)
theorem valid3478 : node3478.valid ![0,4,2,3,0,0,3,0] ![5,10,2,9,4,4,3,2]=true := by decide +kernel
def node3479 : Tree := .branch 6 3 node3477 node3478
theorem valid3479 : node3479.valid ![0,4,2,3,0,0,0,0] ![5,10,2,9,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3477,valid3478⟩
def node3480 : Tree := .branch 3 3 node3348 node3479
theorem valid3480 : node3480.valid ![0,4,2,2,0,0,0,0] ![5,10,2,9,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3348,valid3479⟩
def node3481 : Tree := (.bad r1335)
theorem valid3481 : node3481.valid ![0,4,2,2,5,0,0,0] ![5,10,2,9,5,4,3,2]=true := by decide +kernel
def node3482 : Tree := .branch 4 5 node3480 node3481
theorem valid3482 : node3482.valid ![0,4,2,2,0,0,0,0] ![5,10,2,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3480,valid3481⟩
def node3483 : Tree := (.bad r1330)
theorem valid3483 : node3483.valid ![0,4,2,2,0,0,0,3] ![5,10,2,9,5,4,3,3]=true := by decide +kernel
def node3484 : Tree := .branch 7 3 node3482 node3483
theorem valid3484 : node3484.valid ![0,4,2,2,0,0,0,0] ![5,10,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3482,valid3483⟩
def node3485 : Tree := .branch 1 4 node3281 node3484
theorem valid3485 : node3485.valid ![0,3,2,2,0,0,0,0] ![5,10,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3281,valid3484⟩
def node3486 : Tree := (.bad r710)
theorem valid3486 : node3486.valid ![0,3,2,2,6,0,0,0] ![5,10,2,9,6,4,3,3]=true := by decide +kernel
def node3487 : Tree := .branch 4 6 node3485 node3486
theorem valid3487 : node3487.valid ![0,3,2,2,0,0,0,0] ![5,10,2,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3485,valid3486⟩
def node3488 : Tree := (.bad r237)
theorem valid3488 : node3488.valid ![0,3,2,2,0,0,4,0] ![5,10,2,9,6,4,4,3]=true := by decide +kernel
def node3489 : Tree := .branch 6 4 node3487 node3488
theorem valid3489 : node3489.valid ![0,3,2,2,0,0,0,0] ![5,10,2,9,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3487,valid3488⟩
def node3490 : Tree := .branch 3 2 node3220 node3489
theorem valid3490 : node3490.valid ![0,3,2,1,0,0,0,0] ![5,10,2,9,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3220,valid3489⟩
def node3491 : Tree := (.bad r1099)
theorem valid3491 : node3491.valid ![0,3,2,1,0,5,0,0] ![5,10,2,9,6,5,4,3]=true := by decide +kernel
def node3492 : Tree := .branch 5 5 node3490 node3491
theorem valid3492 : node3492.valid ![0,3,2,1,0,0,0,0] ![5,10,2,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3490,valid3491⟩
def node3493 : Tree := .branch 1 3 node3077 node3492
theorem valid3493 : node3493.valid ![0,2,2,1,0,0,0,0] ![5,10,2,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3077,valid3492⟩
def node3494 : Tree := (.bad r895)
theorem valid3494 : node3494.valid ![0,2,2,10,0,0,0,0] ![5,10,2,10,6,5,4,3]=true := by decide +kernel
def node3495 : Tree := .branch 3 10 node3493 node3494
theorem valid3495 : node3495.valid ![0,2,2,1,0,0,0,0] ![5,10,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3493,valid3494⟩
def node3496 : Tree := .branch 1 2 node2982 node3495
theorem valid3496 : node3496.valid ![0,1,2,1,0,0,0,0] ![5,10,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2982,valid3495⟩
def node3497 : Tree := (.bad r312)
theorem valid3497 : node3497.valid ![0,1,2,1,7,0,0,0] ![5,10,2,10,7,5,4,3]=true := by decide +kernel
def node3498 : Tree := .branch 4 7 node3496 node3497
theorem valid3498 : node3498.valid ![0,1,2,1,0,0,0,0] ![5,10,2,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3496,valid3497⟩
def node3499 : Tree := .branch 3 1 node2875 node3498
theorem valid3499 : node3499.valid ![0,1,2,0,0,0,0,0] ![5,10,2,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2875,valid3498⟩
def node3500 : Tree := .branch 1 1 node2626 node3499
theorem valid3500 : node3500.valid ![0,0,2,0,0,0,0,0] ![5,10,2,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2626,valid3499⟩
def node3501 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.bad r207)) (.bad r354)))
theorem valid3501 : node3501.valid ![0,0,3,0,0,0,0,0] ![0,0,3,0,0,5,4,3]=true := by decide +kernel
def node3502 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 0 5 .skip (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4)))) (.bad r353))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.bad r287))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r288)) (.bad r356))) (.bad r355))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r356))) (.bad r209)) (.bad r355)))) (.bad r287)))) (.bad r207)) (.bad r354)))
theorem valid3502 : node3502.valid ![1,0,3,0,0,0,0,0] ![5,0,3,0,0,5,4,3]=true := by decide +kernel
def node3503 : Tree := .branch 0 1 node3501 node3502
theorem valid3503 : node3503.valid ![0,0,3,0,0,0,0,0] ![5,0,3,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3501,valid3502⟩
def node3504 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.bad r291))) (.bad r24)) (.bad r357)))
theorem valid3504 : node3504.valid ![0,0,3,0,1,0,0,0] ![0,0,3,0,1,4,3,3]=true := by decide +kernel
def node3505 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.bad r291))) (.bad r24)) (.bad r357))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22)))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r213)) (.bad r358))) (.bad r291))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r213)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r358))) (.bad r291)))) (.bad r24)) (.bad r357))))
theorem valid3505 : node3505.valid ![1,0,3,0,1,0,0,0] ![5,0,3,0,1,4,3,3]=true := by decide +kernel
def node3506 : Tree := .branch 0 1 node3504 node3505
theorem valid3506 : node3506.valid ![0,0,3,0,1,0,0,0] ![5,0,3,0,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3504,valid3505⟩
def node3507 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r215))) (.bad r294))) (.bad r360))) (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r218)) (.bad r296))) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r297))) (.branch 5 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r222)) (.bad r299))) (.branch 4 6 (.branch 6 1 .skip (.bad r221)) (.bad r365))) (.bad r298))) (.bad r220)) (.bad r219)) (.bad r363))) (.bad r217)))
theorem valid3507 : node3507.valid ![0,0,3,0,2,0,0,0] ![0,0,3,0,7,3,3,2]=true := by decide +kernel
def node3508 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r215))) (.bad r294))) (.bad r360))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r37)) (.bad r215))) (.bad r294))) (.bad r360))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r215))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r216))) (.bad r37)) (.bad r360)))))
theorem valid3508 : node3508.valid ![1,0,3,0,2,0,0,0] ![5,0,3,0,2,3,3,2]=true := by decide +kernel
def node3509 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r296)) (.bad r362))) (.bad r45)) (.bad r295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r364))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r299))) (.branch 4 6 (.branch 6 1 .skip (.bad r221)) (.bad r365))) (.bad r298))) (.bad r220)) (.bad r219)) (.bad r363)))
theorem valid3509 : node3509.valid ![1,0,3,0,3,0,0,0] ![1,0,3,0,7,3,2,2]=true := by decide +kernel

end
end Profile61

import Profile61Boxes56
import Profile61Boxes57
import Profile61Boxes58
import Profile61Boxes59
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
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
import Profile61Rows31
import Profile61Rows32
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
def node5400 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1390))) (.branch 5 2 (.branch 7 1 .skip (.bad r1577)) (.bad r2996))) (.bad r1182)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r1589)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1377)) (.bad r2998))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r976)) (.bad r1376))) (.bad r1184)) (.bad r1391))) (.bad r1375)) (.bad r1578)) (.bad r2997)))
theorem valid5400 : node5400.valid ![1,5,5,1,0,0,0,0] ![1,5,5,1,3,3,2,2]=true := by decide +kernel
def node5401 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 3 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r979)) (.bad r1378)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1186))) (.branch 5 1 (.branch 6 1 .skip (.bad r1591)) (.bad r3001))) (.bad r1379)) (.bad r1590))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r980)) (.bad r1380))) (.bad r1187)) (.bad r3000))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1594)) (.bad r1596)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1593)) (.bad r3006))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r1381)) (.bad r3004)) (.bad r3007))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1595)) (.bad r1189)) (.bad r1592)) (.bad r3005))) (.bad r1188)) (.bad r3003))) (.bad r1185)) (.bad r3002)) (.bad r1392))
theorem valid5401 : node5401.valid ![1,5,5,2,0,0,0,0] ![1,5,5,5,3,3,2,2]=true := by decide +kernel
def node5402 : Tree := .branch 3 2 node5400 node5401
theorem valid5402 : node5402.valid ![1,5,5,1,0,0,0,0] ![1,5,5,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5400,valid5401⟩
def node5403 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r2996))) (.bad r1182)) (.bad r1389))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1183)) (.bad r1589)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2998)) (.bad r4060))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1184)) (.bad r1391)) (.bad r4059))) (.bad r1578)) (.bad r2997)))
theorem valid5403 : node5403.valid ![2,5,5,1,0,0,0,0] ![2,5,5,1,3,2,2,2]=true := by decide +kernel
def node5404 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r2996))) (.bad r1182)) (.bad r1389))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r2996)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1390)) (.bad r5945))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r2996)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1390)) (.bad r5945)))) (.bad r5944))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r4060))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r4822))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1589)) (.bad r5946))) (.bad r2998)) (.bad r4059))) (.bad r1578)) (.bad r2997)) (.bad r4821)))
theorem valid5404 : node5404.valid ![3,5,5,1,0,0,0,0] ![5,5,5,1,3,2,2,2]=true := by decide +kernel
def node5405 : Tree := .branch 0 3 node5403 node5404
theorem valid5405 : node5405.valid ![2,5,5,1,0,0,0,0] ![5,5,5,1,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5403,valid5404⟩
def node5406 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1590)) (.bad r3001)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1187)) (.bad r4062))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1378)) (.bad r1186))) (.bad r1591)) (.bad r3000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r3006))) (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r3007))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1592)) (.bad r4064))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r1596)) (.bad r1593)) (.bad r3004)) (.bad r3005))) (.bad r3003)) (.bad r4063)))
theorem valid5406 : node5406.valid ![2,5,5,2,0,0,0,0] ![2,5,5,5,2,2,1,1]=true := by decide +kernel
def node5407 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r1590)) (.bad r5947))) (.bad r3001))) (.branch 4 1 (.branch 5 1 .skip (.bad r4062)) (.bad r4824))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1591)) (.bad r5948))) (.bad r3000)) (.bad r4823))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 5 .skip (.bad r7038))) (.branch 0 4 (.branch 3 4 .skip (.bad r3006)) (.bad r5949))) (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r3007))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1592)) (.bad r4064))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r1596)) (.bad r5950))) (.bad r1593)) (.bad r3004)) (.bad r3005))) (.bad r3003)) (.bad r4063)))
theorem valid5407 : node5407.valid ![3,5,5,2,0,0,0,0] ![5,5,5,5,2,2,1,1]=true := by decide +kernel
def node5408 : Tree := .branch 0 3 node5406 node5407
theorem valid5408 : node5408.valid ![2,5,5,2,0,0,0,0] ![5,5,5,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5406,valid5407⟩
def node5409 : Tree := (.bad r3002)
theorem valid5409 : node5409.valid ![2,5,5,2,3,0,0,0] ![5,5,5,5,3,2,1,1]=true := by decide +kernel
def node5410 : Tree := .branch 4 3 node5408 node5409
theorem valid5410 : node5410.valid ![2,5,5,2,0,0,0,0] ![5,5,5,5,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5408,valid5409⟩
def node5411 : Tree := (.bad r1392)
theorem valid5411 : node5411.valid ![2,5,5,2,0,0,0,2] ![5,5,5,5,3,2,1,2]=true := by decide +kernel
def node5412 : Tree := .branch 7 2 node5410 node5411
theorem valid5412 : node5412.valid ![2,5,5,2,0,0,0,0] ![5,5,5,5,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5410,valid5411⟩
def node5413 : Tree := (.bad r4061)
theorem valid5413 : node5413.valid ![2,5,5,2,0,0,2,0] ![5,5,5,5,3,2,2,2]=true := by decide +kernel
def node5414 : Tree := .branch 6 2 node5412 node5413
theorem valid5414 : node5414.valid ![2,5,5,2,0,0,0,0] ![5,5,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5412,valid5413⟩
def node5415 : Tree := .branch 3 2 node5405 node5414
theorem valid5415 : node5415.valid ![2,5,5,1,0,0,0,0] ![5,5,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5405,valid5414⟩
def node5416 : Tree := (.bad r4058)
theorem valid5416 : node5416.valid ![2,5,5,1,0,3,0,0] ![5,5,5,5,3,3,2,2]=true := by decide +kernel
def node5417 : Tree := .branch 5 3 node5415 node5416
theorem valid5417 : node5417.valid ![2,5,5,1,0,0,0,0] ![5,5,5,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5415,valid5416⟩
def node5418 : Tree := .branch 0 2 node5402 node5417
theorem valid5418 : node5418.valid ![1,5,5,1,0,0,0,0] ![5,5,5,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5402,valid5417⟩
def node5419 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r974)) (.bad r1181)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1390)) (.bad r1797))) (.bad r1182)) (.bad r1389))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1802))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r3144))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1589)) (.bad r1800)) (.bad r1801))) (.bad r1578)) (.bad r1799)) (.bad r3143)))
theorem valid5419 : node5419.valid ![1,6,5,1,0,0,0,0] ![1,6,5,1,3,2,2,2]=true := by decide +kernel
def node5420 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1590)) (.bad r1807)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1806)) (.bad r3146))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1591)) (.bad r1804)) (.bad r3145))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 4 .skip (.bad r1812))) (.branch 3 4 (.branch 7 1 .skip (.bad r1381)) (.bad r1813))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1189)) (.bad r1592)) (.bad r3148))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r1593)) (.bad r1810)) (.bad r1811)) (.bad r3149))) (.bad r1809)) (.bad r3147))) (.bad r1808)) (.bad r1392)) (.bad r1805))
theorem valid5420 : node5420.valid ![1,6,5,2,0,0,0,0] ![1,6,5,5,3,2,2,2]=true := by decide +kernel
def node5421 : Tree := .branch 3 2 node5419 node5420
theorem valid5421 : node5421.valid ![1,6,5,1,0,0,0,0] ![1,6,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5419,valid5420⟩
def node5422 : Tree := (.branch 3 2 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1797)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1801))) (.branch 5 1 (.branch 6 1 .skip (.bad r2016)) (.bad r3271))) (.bad r1799)) (.bad r2015))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1390)) (.bad r1800))) (.bad r1802)) (.bad r3270))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r2019)) (.bad r2021)))) (.branch 3 3 (.branch 4 1 .skip (.bad r2018)) (.bad r3276))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r1804)) (.bad r3274)) (.bad r3277))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r2020)) (.bad r1806)) (.bad r2017)) (.bad r3275))) (.bad r1805)) (.bad r3273)))
theorem valid5422 : node5422.valid ![1,7,5,1,0,0,0,0] ![1,7,5,4,2,2,2,1]=true := by decide +kernel
def node5423 : Tree := (.branch 6 2 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2015)) (.bad r2224)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r2589))) (.bad r3464))) (.bad r2428))) (.branch 4 1 (.branch 5 1 .skip (.bad r2223)) (.bad r3380))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r2016)) (.bad r2430))) (.bad r2221)) (.bad r3379))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 1 9 .skip (.bad r2433))) (.branch 1 9 (.branch 3 3 .skip (.bad r2230)) (.bad r2431))) (.branch 1 9 (.branch 3 3 (.branch 7 1 .skip (.bad r1804)) (.bad r2231)) (.bad r3465))) (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.bad r2591)) (.bad r1806)) (.bad r2017)) (.bad r2232))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r2018)) (.bad r2227)) (.bad r2228)) (.bad r3381))) (.bad r2226)) (.bad r2229))) (.bad r2222))
theorem valid5423 : node5423.valid ![1,8,5,1,0,0,0,0] ![1,10,5,4,2,2,2,1]=true := by decide +kernel
def node5424 : Tree := .branch 1 8 node5422 node5423
theorem valid5424 : node5424.valid ![1,7,5,1,0,0,0,0] ![1,10,5,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5422,valid5423⟩
def node5425 : Tree := (.bad r3278)
theorem valid5425 : node5425.valid ![1,7,5,5,0,0,0,0] ![1,10,5,5,2,2,2,1]=true := by decide +kernel
def node5426 : Tree := .branch 3 5 node5424 node5425
theorem valid5426 : node5426.valid ![1,7,5,1,0,0,0,0] ![1,10,5,5,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5424,valid5425⟩
def node5427 : Tree := (.bad r3272)
theorem valid5427 : node5427.valid ![1,7,5,1,3,0,0,0] ![1,10,5,5,3,2,2,1]=true := by decide +kernel
def node5428 : Tree := .branch 4 3 node5426 node5427
theorem valid5428 : node5428.valid ![1,7,5,1,0,0,0,0] ![1,10,5,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5426,valid5427⟩
def node5429 : Tree := (.bad r2014)
theorem valid5429 : node5429.valid ![1,7,5,1,0,0,0,2] ![1,10,5,5,3,2,2,2]=true := by decide +kernel
def node5430 : Tree := .branch 7 2 node5428 node5429
theorem valid5430 : node5430.valid ![1,7,5,1,0,0,0,0] ![1,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5428,valid5429⟩
def node5431 : Tree := .branch 1 7 node5421 node5430
theorem valid5431 : node5431.valid ![1,6,5,1,0,0,0,0] ![1,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5421,valid5430⟩
def node5432 : Tree := (.branch 1 7 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1797)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1181)) (.bad r1577))) (.bad r1390))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1802))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r3144))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1800)) (.bad r1801)) (.bad r4133))) (.bad r1799)) (.bad r3143))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r2428))) (.branch 5 2 (.branch 1 9 .skip (.bad r3464)) (.bad r2015))) (.bad r3271))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r1802)) (.bad r3380))) (.bad r4203))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3379))) (.branch 1 8 (.branch 5 1 .skip (.bad r1801)) (.bad r4276))) (.bad r1797)) (.bad r2016)) (.bad r3270))) (.bad r3272)) (.bad r4202)))
theorem valid5432 : node5432.valid ![2,6,5,1,0,0,0,0] ![2,9,5,1,3,2,2,1]=true := by decide +kernel
def node5433 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1797)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1801))) (.branch 5 1 (.branch 6 1 .skip (.bad r3144)) (.bad r4133))) (.bad r1799)) (.bad r3143))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2015)) (.bad r3271)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2016)) (.bad r5005))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r4276))) (.branch 4 1 (.branch 6 1 .skip (.bad r3379)) (.bad r5094))) (.bad r4275))) (.bad r4202)))
theorem valid5433 : node5433.valid ![3,6,5,1,0,0,0,0] ![3,8,5,1,2,2,2,0]=true := by decide +kernel
def node5434 : Tree := (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r3143)) (.bad r4133)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1797)) (.bad r1801))) (.bad r3144))) (.branch 5 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r2016))) (.branch 6 1 (.branch 4 2 .skip (.bad r3271)) (.bad r5005))) (.bad r6281))) (.branch 1 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r3143)) (.bad r4133)))) (.branch 5 1 (.branch 4 2 .skip (.bad r3144)) (.bad r7115))) .skip)) (.bad r6134)) .skip)
theorem valid5434 : node5434.valid ![4,6,5,1,0,0,0,0] ![5,8,5,1,2,2,2,0]=true := by decide +kernel
def node5435 : Tree := .branch 0 4 node5433 node5434
theorem valid5435 : node5435.valid ![3,6,5,1,0,0,0,0] ![5,8,5,1,2,2,2,0]=true := Bool.and_eq_true_iff.mpr ⟨valid5433,valid5434⟩
def node5436 : Tree := (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4203)) (.bad r6135))) (.branch 1 7 (.branch 5 1 .skip (.bad r1800)) (.bad r5006))) (.bad r1390)) (.bad r1802)) (.bad r4907))
theorem valid5436 : node5436.valid ![3,6,5,1,0,0,0,1] ![5,8,5,1,2,2,2,1]=true := by decide +kernel
def node5437 : Tree := .branch 7 1 node5435 node5436
theorem valid5437 : node5437.valid ![3,6,5,1,0,0,0,0] ![5,8,5,1,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5435,valid5436⟩
def node5438 : Tree := (.bad r4908)
theorem valid5438 : node5438.valid ![3,6,5,1,3,0,0,0] ![5,8,5,1,3,2,2,1]=true := by decide +kernel
def node5439 : Tree := .branch 4 3 node5437 node5438
theorem valid5439 : node5439.valid ![3,6,5,1,0,0,0,0] ![5,8,5,1,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5437,valid5438⟩
def node5440 : Tree := .skip
theorem valid5440 : node5440.valid ![3,9,5,1,0,0,0,0] ![5,9,5,1,3,2,2,1]=true := by decide +kernel
def node5441 : Tree := .branch 1 9 node5439 node5440
theorem valid5441 : node5441.valid ![3,6,5,1,0,0,0,0] ![5,9,5,1,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5439,valid5440⟩
def node5442 : Tree := .branch 0 3 node5432 node5441
theorem valid5442 : node5442.valid ![2,6,5,1,0,0,0,0] ![5,9,5,1,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5432,valid5441⟩
def node5443 : Tree := (.branch 1 7 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3146))) (.branch 4 1 (.branch 7 1 .skip (.bad r1804)) (.bad r4135))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1807)) (.bad r1806)) (.bad r3145))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1813))) (.branch 3 4 (.branch 6 1 .skip (.bad r1592)) (.bad r3148))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r1810)) (.bad r1811)) (.bad r3149))) (.bad r3147)) (.bad r4136))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r2019)) (.bad r2021)))) (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r2229)) (.bad r3381))) (.bad r4278))) (.branch 1 8 (.branch 3 3 (.branch 4 1 .skip (.bad r2018)) (.bad r3276)) (.bad r4277))) (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 1 9 .skip (.bad r3465)) (.bad r1804)) (.bad r3274)) (.bad r3277))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 3 3 .skip (.branch 1 8 (.branch 3 4 .skip (.bad r2020)) (.bad r2232))) (.bad r4349)) (.bad r1806)) (.bad r2017)) (.bad r3275))) (.bad r3278)))
theorem valid5443 : node5443.valid ![2,6,5,2,0,0,0,0] ![2,9,5,5,2,1,1,1]=true := by decide +kernel
def node5444 : Tree := (.branch 1 9 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r3147)) (.bad r3149)))) (.branch 4 2 (.branch 3 3 .skip (.branch 1 8 (.branch 3 4 .skip (.branch 4 1 .skip (.bad r2021))) (.branch 3 4 (.branch 4 1 .skip (.bad r3381)) (.bad r4278)))) (.bad r5007))) (.branch 1 8 (.branch 4 2 (.branch 3 3 .skip (.branch 0 5 (.branch 4 1 .skip (.branch 1 7 (.branch 3 4 .skip (.bad r3149)) (.bad r6284))) (.branch 1 7 (.branch 4 1 .skip (.bad r7117)) .skip))) (.bad r6136)) .skip)) (.branch 3 3 (.branch 4 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4277)) (.bad r6283))) (.bad r3146)) (.bad r4136))) (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 1 8 .skip (.bad r5095)) (.bad r1804)) (.bad r4135)) (.bad r4910))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 3 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r5008)) (.bad r6137))) (.bad r3148)) (.bad r1806)) (.bad r3145)) (.bad r4909))) (.bad r4911)) .skip)
theorem valid5444 : node5444.valid ![3,6,5,2,0,0,0,0] ![5,9,5,5,2,1,1,1]=true := by decide +kernel
def node5445 : Tree := .branch 0 3 node5443 node5444
theorem valid5445 : node5445.valid ![2,6,5,2,0,0,0,0] ![5,9,5,5,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5443,valid5444⟩
def node5446 : Tree := (.bad r1808)
theorem valid5446 : node5446.valid ![2,6,5,2,3,0,0,0] ![5,9,5,5,3,1,1,1]=true := by decide +kernel
def node5447 : Tree := .branch 4 3 node5445 node5446
theorem valid5447 : node5447.valid ![2,6,5,2,0,0,0,0] ![5,9,5,5,3,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5445,valid5446⟩
def node5448 : Tree := (.bad r1805)
theorem valid5448 : node5448.valid ![2,6,5,2,0,0,2,0] ![5,9,5,5,3,1,2,1]=true := by decide +kernel
def node5449 : Tree := .branch 6 2 node5447 node5448
theorem valid5449 : node5449.valid ![2,6,5,2,0,0,0,0] ![5,9,5,5,3,1,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5447,valid5448⟩
def node5450 : Tree := (.bad r4134)
theorem valid5450 : node5450.valid ![2,6,5,2,0,2,0,0] ![5,9,5,5,3,2,2,1]=true := by decide +kernel
def node5451 : Tree := .branch 5 2 node5449 node5450
theorem valid5451 : node5451.valid ![2,6,5,2,0,0,0,0] ![5,9,5,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5449,valid5450⟩
def node5452 : Tree := .branch 3 2 node5442 node5451
theorem valid5452 : node5452.valid ![2,6,5,1,0,0,0,0] ![5,9,5,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5442,valid5451⟩
def node5453 : Tree := .skip
theorem valid5453 : node5453.valid ![2,10,5,1,0,0,0,0] ![5,10,5,5,3,2,2,1]=true := by decide +kernel
def node5454 : Tree := .branch 1 10 node5452 node5453
theorem valid5454 : node5454.valid ![2,6,5,1,0,0,0,0] ![5,10,5,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5452,valid5453⟩
def node5455 : Tree := (.bad r4132)
theorem valid5455 : node5455.valid ![2,6,5,1,0,0,0,2] ![5,10,5,5,3,2,2,2]=true := by decide +kernel
def node5456 : Tree := .branch 7 2 node5454 node5455
theorem valid5456 : node5456.valid ![2,6,5,1,0,0,0,0] ![5,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5454,valid5455⟩
def node5457 : Tree := .branch 0 2 node5431 node5456
theorem valid5457 : node5457.valid ![1,6,5,1,0,0,0,0] ![5,10,5,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5431,valid5456⟩
def node5458 : Tree := (.bad r1798)
theorem valid5458 : node5458.valid ![1,6,5,1,0,3,0,0] ![5,10,5,5,3,3,2,2]=true := by decide +kernel
def node5459 : Tree := .branch 5 3 node5457 node5458
theorem valid5459 : node5459.valid ![1,6,5,1,0,0,0,0] ![5,10,5,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5457,valid5458⟩
def node5460 : Tree := .branch 1 6 node5418 node5459
theorem valid5460 : node5460.valid ![1,5,5,1,0,0,0,0] ![5,10,5,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5418,valid5459⟩
def node5461 : Tree := (.bad r3008)
theorem valid5461 : node5461.valid ![1,5,5,6,0,0,0,0] ![5,10,5,6,3,3,2,2]=true := by decide +kernel
def node5462 : Tree := .branch 3 6 node5460 node5461
theorem valid5462 : node5462.valid ![1,5,5,1,0,0,0,0] ![5,10,5,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5460,valid5461⟩
def node5463 : Tree := (.bad r2999)
theorem valid5463 : node5463.valid ![1,5,5,1,4,0,0,0] ![5,10,5,6,4,3,2,2]=true := by decide +kernel
def node5464 : Tree := .branch 4 4 node5462 node5463
theorem valid5464 : node5464.valid ![1,5,5,1,0,0,0,0] ![5,10,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5462,valid5463⟩
def node5465 : Tree := .branch 0 1 node5399 node5464
theorem valid5465 : node5465.valid ![0,5,5,1,0,0,0,0] ![5,10,5,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5399,valid5464⟩
def node5466 : Tree := (.bad r1585)
theorem valid5466 : node5466.valid ![0,5,5,7,0,0,0,0] ![5,10,5,7,4,3,2,2]=true := by decide +kernel
def node5467 : Tree := .branch 3 7 node5465 node5466
theorem valid5467 : node5467.valid ![0,5,5,1,0,0,0,0] ![5,10,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5465,valid5466⟩
def node5468 : Tree := (.bad r1576)
theorem valid5468 : node5468.valid ![0,5,5,1,0,0,3,0] ![5,10,5,7,4,3,3,2]=true := by decide +kernel
def node5469 : Tree := .branch 6 3 node5467 node5468
theorem valid5469 : node5469.valid ![0,5,5,1,0,0,0,0] ![5,10,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5467,valid5468⟩
def node5470 : Tree := .branch 1 5 node5378 node5469
theorem valid5470 : node5470.valid ![0,4,5,1,0,0,0,0] ![5,10,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5378,valid5469⟩
def node5471 : Tree := (.bad r1166)
theorem valid5471 : node5471.valid ![0,4,5,1,5,0,0,0] ![5,10,5,7,5,3,3,2]=true := by decide +kernel
def node5472 : Tree := .branch 4 5 node5470 node5471
theorem valid5472 : node5472.valid ![0,4,5,1,0,0,0,0] ![5,10,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5470,valid5471⟩
def node5473 : Tree := .branch 3 1 node5345 node5472
theorem valid5473 : node5473.valid ![0,4,5,0,0,0,0,0] ![5,10,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5345,valid5472⟩
def node5474 : Tree := (.bad r1385)
theorem valid5474 : node5474.valid ![0,4,5,0,0,4,0,0] ![5,10,5,7,5,4,3,2]=true := by decide +kernel
def node5475 : Tree := .branch 5 4 node5473 node5474
theorem valid5475 : node5475.valid ![0,4,5,0,0,0,0,0] ![5,10,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5473,valid5474⟩
def node5476 : Tree := (.bad r1384)
theorem valid5476 : node5476.valid ![0,4,5,0,0,0,0,3] ![5,10,5,7,5,4,3,3]=true := by decide +kernel
def node5477 : Tree := .branch 7 3 node5475 node5476
theorem valid5477 : node5477.valid ![0,4,5,0,0,0,0,0] ![5,10,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5475,valid5476⟩
def node5478 : Tree := .branch 1 4 node5288 node5477
theorem valid5478 : node5478.valid ![0,3,5,0,0,0,0,0] ![5,10,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5288,valid5477⟩
def node5479 : Tree := .branch 1 3 node5219 node5478
theorem valid5479 : node5479.valid ![0,2,5,0,0,0,0,0] ![5,10,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5219,valid5478⟩
def node5480 : Tree := .branch 1 2 node5156 node5479
theorem valid5480 : node5480.valid ![0,1,5,0,0,0,0,0] ![5,10,5,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5156,valid5479⟩
def node5481 : Tree := (.bad r763)
theorem valid5481 : node5481.valid ![0,1,5,0,6,0,0,0] ![5,10,5,7,6,4,3,3]=true := by decide +kernel
def node5482 : Tree := .branch 4 6 node5480 node5481
theorem valid5482 : node5482.valid ![0,1,5,0,0,0,0,0] ![5,10,5,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5480,valid5481⟩
def node5483 : Tree := .branch 1 1 node5073 node5482
theorem valid5483 : node5483.valid ![0,0,5,0,0,0,0,0] ![5,10,5,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5073,valid5482⟩
def node5484 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r355))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r526))) (.bad r475))) (.bad r354)) (.bad r525))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r357)) (.bad r478))) (.bad r528))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r360)) (.bad r480))) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r482))) (.branch 4 4 (.branch 5 1 .skip (.bad r533)) (.bad r535))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r534))) (.bad r424)) (.bad r532))) (.bad r422)) (.bad r531))) (.bad r529)) (.bad r419)))
theorem valid5484 : node5484.valid ![0,0,6,0,0,0,0,0] ![0,0,6,0,5,4,3,3]=true := by decide +kernel
def node5485 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r526))) (.bad r475))) (.bad r354)) (.bad r525))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r526))) (.bad r475))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r4411))) (.bad r475)) (.bad r4410)))) (.bad r354)) (.bad r525))))
theorem valid5485 : node5485.valid ![1,0,6,0,0,0,0,0] ![5,0,6,0,0,4,3,3]=true := by decide +kernel
def node5486 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r420))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r528))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r482)) (.bad r484)))) (.branch 4 4 (.branch 5 1 .skip (.bad r533)) (.bad r535))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r534))) (.bad r424)) (.bad r532))) (.bad r422)) (.bad r531)))
theorem valid5486 : node5486.valid ![1,0,6,0,1,0,0,0] ![1,0,6,0,5,3,3,2]=true := by decide +kernel
def node5487 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r528))) (.branch 6 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r4413))) (.bad r528))) (.bad r4412)))
theorem valid5487 : node5487.valid ![2,0,6,0,1,0,0,0] ![5,0,6,0,1,3,3,2]=true := by decide +kernel
def node5488 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r3566))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r484)) (.bad r533)) (.bad r534))) (.bad r424)) (.bad r532)) (.bad r3565))) (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r535))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r3566))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r484)) (.bad r533)) (.bad r534))) (.bad r532)) (.bad r3565))) (.bad r4414))) (.bad r422)) (.bad r531))
theorem valid5488 : node5488.valid ![2,0,6,0,2,0,0,0] ![5,0,6,0,5,3,3,2]=true := by decide +kernel
def node5489 : Tree := .branch 4 2 node5487 node5488
theorem valid5489 : node5489.valid ![2,0,6,0,1,0,0,0] ![5,0,6,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5487,valid5488⟩

end
end Profile61

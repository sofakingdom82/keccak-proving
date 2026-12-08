import Profile61Boxes66
import Profile61Boxes67
import Profile61Rows10
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows24
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows29
import Profile61Rows3
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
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
def node6120 : Tree := .branch 4 4 node6118 node6119
theorem valid6120 : node6120.valid ![0,6,6,0,0,0,0,0] ![0,10,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6118,valid6119⟩
def node6121 : Tree := .branch 1 6 node6097 node6120
theorem valid6121 : node6121.valid ![0,5,6,0,0,0,0,0] ![0,10,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6097,valid6120⟩
def node6122 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r782))) (.branch 7 1 (.branch 5 3 .skip (.bad r989)) (.bad r1398))) (.bad r1587)) (.bad r3009))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r1386)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1192))) (.branch 5 1 (.branch 6 1 .skip (.bad r1598)) (.bad r3012))) (.bad r1387)) (.bad r1597))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r991)) (.bad r1388))) (.bad r1193)) (.bad r3011))) (.bad r1191)) (.bad r1399)))
theorem valid6122 : node6122.valid ![1,5,6,0,0,0,0,0] ![1,5,6,0,3,3,2,2]=true := by decide +kernel
def node6123 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1194)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r788)) (.bad r995))) (.bad r1390))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1601))) (.branch 4 2 (.branch 7 1 .skip (.bad r1391)) (.bad r3016))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1196)) (.bad r1600)) (.bad r3017))) (.bad r1195)) (.bad r3015))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1606)) (.bad r3023)))) (.branch 3 3 (.branch 4 1 .skip (.bad r3020)) (.bad r3022))) (.branch 4 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1607)) (.bad r1197)) (.bad r3021))) (.branch 6 1 (.branch 7 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r1401)) (.bad r1605))) (.bad r1608)) (.bad r1603)) (.bad r3018))) (.bad r1604)) (.bad r1602)) (.bad r3019))) (.bad r1599)) (.bad r3014))
theorem valid6123 : node6123.valid ![1,5,6,1,0,0,0,0] ![1,5,6,4,3,3,2,2]=true := by decide +kernel
def node6124 : Tree := .branch 3 1 node6122 node6123
theorem valid6124 : node6124.valid ![1,5,6,0,0,0,0,0] ![1,5,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6122,valid6123⟩
def node6125 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3010))) (.branch 5 2 (.branch 7 1 .skip (.bad r1398)) (.bad r4065))) (.bad r1587)) (.bad r3009))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1597)) (.bad r3012)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1193)) (.bad r4067))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1386)) (.bad r1192))) (.bad r1598)) (.bad r3011))) (.bad r1191)) (.bad r1399)) (.bad r4066)))
theorem valid6125 : node6125.valid ![2,5,6,0,0,0,0,0] ![2,5,6,0,3,3,2,2]=true := by decide +kernel
def node6126 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r3010)) (.bad r4065))) (.bad r1587)) (.bad r3009))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r3009)) (.bad r4065)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1586)) (.bad r1398))) (.bad r3010))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r3009)) (.bad r4065)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1586)) (.bad r1398))) (.bad r3010)))) (.bad r5951))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1597)) (.bad r5952))) (.bad r3012))) (.branch 4 2 (.branch 5 1 .skip (.bad r4067)) (.bad r4827))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1598)) (.bad r5953))) (.bad r3011)) (.bad r4826))) (.bad r1399)) (.bad r4066))) (.bad r4825))
theorem valid6126 : node6126.valid ![3,5,6,0,0,0,0,0] ![5,5,6,0,3,3,2,2]=true := by decide +kernel
def node6127 : Tree := .branch 0 3 node6125 node6126
theorem valid6127 : node6127.valid ![2,5,6,0,0,0,0,0] ![5,5,6,0,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6125,valid6126⟩
def node6128 : Tree := (.branch 3 2 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1389)) (.bad r1194)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1600))) (.branch 5 1 (.branch 6 1 .skip (.bad r3016)) (.bad r3017))) (.bad r1195)) (.bad r3015))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1390)) (.bad r1196))) (.bad r1601)) (.bad r4068))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1606)) (.bad r3023)))) (.branch 3 3 (.branch 4 1 .skip (.bad r3020)) (.bad r3022))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r1197)) (.bad r3021)) (.bad r4071))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1608)) (.bad r1603)) (.bad r3018)) (.bad r4070))) (.bad r1602)) (.bad r3019)))
theorem valid6128 : node6128.valid ![2,5,6,1,0,0,0,0] ![2,5,6,4,2,2,2,1]=true := by decide +kernel
def node6129 : Tree := (.branch 6 2 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r3015)) (.bad r3017)))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1601)) (.bad r5955))) (.bad r4829))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r1194)) (.bad r1600)) (.bad r5954))) (.bad r3016)) (.bad r4068))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 4 (.branch 3 3 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r5956))) (.branch 4 2 (.branch 0 5 .skip (.bad r7043)) (.bad r1606))) (.bad r3023))) (.branch 3 3 (.branch 4 1 .skip (.bad r3020)) (.bad r3022))) (.branch 3 3 (.branch 4 1 (.branch 7 1 .skip (.bad r1197)) (.bad r3021)) (.bad r4071))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r1608)) (.bad r5957))) (.bad r1603)) (.bad r3018)) (.bad r4070))) (.bad r3019))) (.bad r4828))
theorem valid6129 : node6129.valid ![3,5,6,1,0,0,0,0] ![5,5,6,4,2,2,2,1]=true := by decide +kernel
def node6130 : Tree := .branch 0 3 node6128 node6129
theorem valid6130 : node6130.valid ![2,5,6,1,0,0,0,0] ![5,5,6,4,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6128,valid6129⟩
def node6131 : Tree := (.bad r1599)
theorem valid6131 : node6131.valid ![2,5,6,1,0,3,0,0] ![5,5,6,4,2,3,2,1]=true := by decide +kernel
def node6132 : Tree := .branch 5 3 node6130 node6131
theorem valid6132 : node6132.valid ![2,5,6,1,0,0,0,0] ![5,5,6,4,2,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6130,valid6131⟩
def node6133 : Tree := (.bad r4069)
theorem valid6133 : node6133.valid ![2,5,6,1,3,0,0,0] ![5,5,6,4,3,3,2,1]=true := by decide +kernel
def node6134 : Tree := .branch 4 3 node6132 node6133
theorem valid6134 : node6134.valid ![2,5,6,1,0,0,0,0] ![5,5,6,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6132,valid6133⟩
def node6135 : Tree := (.bad r3014)
theorem valid6135 : node6135.valid ![2,5,6,1,0,0,0,2] ![5,5,6,4,3,3,2,2]=true := by decide +kernel
def node6136 : Tree := .branch 7 2 node6134 node6135
theorem valid6136 : node6136.valid ![2,5,6,1,0,0,0,0] ![5,5,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6134,valid6135⟩
def node6137 : Tree := .branch 3 1 node6127 node6136
theorem valid6137 : node6137.valid ![2,5,6,0,0,0,0,0] ![5,5,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6127,valid6136⟩
def node6138 : Tree := .branch 0 2 node6124 node6137
theorem valid6138 : node6138.valid ![1,5,6,0,0,0,0,0] ![5,5,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6124,valid6137⟩
def node6139 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1816)) (.bad r1817))) (.bad r1587)) (.bad r1815))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1597)) (.bad r1821)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1820)) (.bad r3152))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1598)) (.bad r1818)) (.bad r3151))) (.bad r1399)) (.bad r1819)))
theorem valid6139 : node6139.valid ![1,6,6,0,0,0,0,0] ![1,6,6,0,3,2,2,2]=true := by decide +kernel
def node6140 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1825)) (.bad r1827)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1601)) (.bad r3154))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r1194)) (.bad r1600))) (.bad r1826)) (.bad r1824))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1832))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r3158))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1603)) (.bad r1828)) (.bad r3159))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1833)) (.bad r1830)) (.bad r1831)) (.bad r3156))) (.bad r1829)) (.bad r3157))) (.bad r3155)) (.bad r1823)) (.bad r3153))
theorem valid6140 : node6140.valid ![1,6,6,1,0,0,0,0] ![1,6,6,4,3,2,2,2]=true := by decide +kernel
def node6141 : Tree := .branch 3 1 node6139 node6140
theorem valid6141 : node6141.valid ![1,6,6,0,0,0,0,0] ![1,6,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6139,valid6140⟩
def node6142 : Tree := (.branch 1 8 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1815)) (.bad r1817)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1586)) (.bad r1398))) (.bad r1816))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2024))) (.branch 4 2 (.branch 7 1 .skip (.bad r1818)) (.bad r3281))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1820)) (.bad r2023)) (.bad r3282))) (.bad r1819)) (.bad r3280))) (.branch 6 2 (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2592))) (.branch 5 2 (.branch 1 10 .skip (.bad r2594)) (.bad r2236))) (.bad r2238))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r2024)) (.bad r2437))) (.bad r3383))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2436))) (.branch 1 9 (.branch 5 1 .skip (.bad r2023)) (.bad r3467))) (.bad r1817)) (.bad r2237)) (.bad r2235))) (.bad r2239)) (.bad r3382)))
theorem valid6142 : node6142.valid ![1,7,6,0,0,0,0,0] ![1,10,6,0,3,2,2,1]=true := by decide +kernel
def node6143 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r3285))) (.branch 4 1 (.branch 7 1 .skip (.bad r1824)) (.bad r3286))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1827)) (.bad r2026)) (.bad r3283))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r2030))) (.branch 3 3 (.branch 6 1 .skip (.bad r1828)) (.bad r2031))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1831)) (.bad r2028)) (.bad r3288))) (.bad r2029)) (.bad r3287))) (.branch 4 2 (.branch 3 4 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 .skip (.branch 3 3 .skip (.bad r2597))) (.branch 1 9 (.branch 3 2 .skip (.bad r2245)) (.bad r3468))) (.branch 3 2 (.branch 7 1 (.branch 1 10 .skip (.bad r2596)) (.bad r1824)) (.bad r2246))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r2026)) (.bad r2240)) (.bad r3385))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 1 9 (.branch 3 3 .skip (.bad r2247)) (.bad r2440))) (.bad r2242)) (.bad r2243)) (.bad r2244))) (.bad r2248)) (.bad r3384))) (.bad r2027)) (.bad r2025)) (.bad r3284))
theorem valid6143 : node6143.valid ![1,7,6,1,0,0,0,0] ![1,10,6,4,3,2,2,1]=true := by decide +kernel
def node6144 : Tree := .branch 3 1 node6142 node6143
theorem valid6144 : node6144.valid ![1,7,6,0,0,0,0,0] ![1,10,6,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6142,valid6143⟩
def node6145 : Tree := (.bad r3279)
theorem valid6145 : node6145.valid ![1,7,6,0,0,0,0,2] ![1,10,6,4,3,2,2,2]=true := by decide +kernel
def node6146 : Tree := .branch 7 2 node6144 node6145
theorem valid6146 : node6146.valid ![1,7,6,0,0,0,0,0] ![1,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6144,valid6145⟩
def node6147 : Tree := .branch 1 7 node6141 node6146
theorem valid6147 : node6147.valid ![1,6,6,0,0,0,0,0] ![1,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6141,valid6146⟩
def node6148 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1190)) (.bad r1586)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1398))) (.branch 6 1 (.branch 7 1 .skip (.bad r1816)) (.bad r1817))) (.bad r1587)) (.bad r1815))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r3152))) (.branch 4 2 (.branch 7 1 .skip (.bad r1818)) (.bad r4138))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1821)) (.bad r1820)) (.bad r3151))) (.bad r1399)) (.bad r1819)) (.bad r4137)))
theorem valid6148 : node6148.valid ![2,6,6,0,0,0,0,0] ![2,6,6,0,3,2,2,2]=true := by decide +kernel
def node6149 : Tree := (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 1 8 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1815)) (.bad r1817)))) (.branch 6 2 (.branch 5 1 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r3466))) (.bad r4279))) (.bad r3382))) (.branch 6 1 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.bad r1816)) (.bad r3383))) (.bad r4204))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 8 .skip (.bad r2239))) (.branch 1 8 (.branch 4 2 .skip (.bad r2024)) (.bad r4280))) (.branch 4 2 (.branch 7 1 (.branch 1 9 .skip (.bad r3467)) (.bad r1818)) (.bad r3281))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1820)) (.bad r2023)) (.bad r3282))) (.bad r1819)) (.bad r3280))) (.bad r3279))
theorem valid6149 : node6149.valid ![2,7,6,0,0,0,0,0] ![2,9,6,0,3,2,2,2]=true := by decide +kernel
def node6150 : Tree := .branch 1 7 node6148 node6149
theorem valid6150 : node6150.valid ![2,6,6,0,0,0,0,0] ![2,9,6,0,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6148,valid6149⟩
def node6151 : Tree := (.branch 7 2 (.branch 1 9 (.branch 4 1 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3382))) (.branch 6 2 (.branch 1 8 .skip (.bad r4279)) (.bad r1815))) (.bad r1817))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 (.branch 6 2 .skip (.branch 1 7 (.branch 5 1 .skip (.bad r1815)) (.bad r5009))) (.branch 1 7 (.branch 6 2 .skip (.bad r7118)) .skip)) (.bad r1817))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4204)) (.bad r6138))) (.branch 1 7 (.branch 6 1 .skip (.bad r1398)) (.bad r5010))) (.bad r1586)) (.bad r1816))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r5011)) (.bad r6139))) (.branch 4 2 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4280)) (.bad r6287))) (.bad r3152))) (.branch 4 2 (.branch 7 1 (.branch 1 8 .skip (.bad r5097)) (.bad r1818)) (.bad r4138))) (.branch 4 2 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1820)) (.bad r3151)) (.bad r4913))) (.bad r1819)) (.bad r4137))) .skip) (.bad r4912))
theorem valid6151 : node6151.valid ![3,6,6,0,0,0,0,0] ![5,9,6,0,3,2,2,2]=true := by decide +kernel
def node6152 : Tree := .branch 0 3 node6150 node6151
theorem valid6152 : node6152.valid ![2,6,6,0,0,0,0,0] ![5,9,6,0,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6150,valid6151⟩
def node6153 : Tree := (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1825)) (.bad r1827)))) (.branch 4 1 (.branch 5 1 .skip (.bad r3154)) (.bad r4140))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r1826)) (.bad r1824)) (.bad r4139))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r1832))) (.branch 3 3 (.branch 7 1 .skip (.bad r1197)) (.bad r3158))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1603)) (.bad r1828)) (.bad r3159))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.bad r1833)) (.bad r1830)) (.bad r1831)) (.bad r3156))) (.bad r1829)) (.bad r3157)))
theorem valid6153 : node6153.valid ![2,6,6,1,0,0,0,0] ![2,6,6,4,2,2,1,1]=true := by decide +kernel
def node6154 : Tree := (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 8 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r2029)) (.bad r3288)))) (.branch 4 2 (.branch 3 2 .skip (.branch 4 1 (.branch 1 9 .skip (.branch 3 3 .skip (.bad r3469))) (.bad r4281))) (.bad r3384))) (.branch 3 2 (.branch 4 1 (.branch 1 9 .skip (.bad r3468)) (.bad r3285)) (.bad r3287))) (.branch 4 1 (.branch 7 1 (.branch 1 9 (.branch 3 2 .skip (.branch 1 8 (.branch 3 3 .skip (.bad r2030)) (.bad r2246))) (.bad r4351)) (.bad r1824)) (.bad r3286))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 2 (.branch 3 2 (.branch 4 1 .skip (.branch 1 8 .skip (.bad r2244))) (.branch 1 8 (.branch 4 1 .skip (.bad r2028)) (.bad r3385))) (.bad r1827)) (.bad r2031)) (.bad r2026)) (.bad r3283))) (.bad r4205)) (.bad r3284))
theorem valid6154 : node6154.valid ![2,7,6,1,0,0,0,0] ![2,9,6,4,2,2,1,1]=true := by decide +kernel
def node6155 : Tree := .branch 1 7 node6153 node6154
theorem valid6155 : node6155.valid ![2,6,6,1,0,0,0,0] ![2,9,6,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6153,valid6154⟩
def node6156 : Tree := (.branch 5 2 (.branch 1 9 (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3384)) (.bad r6288))) (.bad r7120))) (.branch 4 1 (.branch 1 8 .skip (.bad r5098)) (.bad r4140))) (.branch 4 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1824)) (.bad r4915))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1827)) (.bad r5012)) (.bad r6140))) (.bad r3154)) (.bad r4139))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 3 4 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r4205)) (.bad r6142)))) (.branch 0 4 (.branch 1 7 (.branch 3 3 .skip (.bad r3158)) (.bad r5013)) (.bad r6141))) (.branch 3 3 (.branch 6 1 (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r3385)) (.bad r6289))) (.bad r7121)) (.bad r1828)) (.bad r3159))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4281)) (.bad r6290))) (.bad r1831)) (.bad r3156)) (.bad r4917))) (.bad r3157)) (.bad r4916))) .skip) (.bad r4914))
theorem valid6156 : node6156.valid ![3,6,6,1,0,0,0,0] ![5,9,6,4,2,2,1,1]=true := by decide +kernel
def node6157 : Tree := .branch 0 3 node6155 node6156
theorem valid6157 : node6157.valid ![2,6,6,1,0,0,0,0] ![5,9,6,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6155,valid6156⟩
def node6158 : Tree := (.bad r3155)
theorem valid6158 : node6158.valid ![2,6,6,1,3,0,0,0] ![5,9,6,4,3,2,1,1]=true := by decide +kernel
def node6159 : Tree := .branch 4 3 node6157 node6158
theorem valid6159 : node6159.valid ![2,6,6,1,0,0,0,0] ![5,9,6,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6157,valid6158⟩
def node6160 : Tree := (.bad r1823)
theorem valid6160 : node6160.valid ![2,6,6,1,0,0,0,2] ![5,9,6,4,3,2,1,2]=true := by decide +kernel
def node6161 : Tree := .branch 7 2 node6159 node6160
theorem valid6161 : node6161.valid ![2,6,6,1,0,0,0,0] ![5,9,6,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6159,valid6160⟩
def node6162 : Tree := (.bad r3153)
theorem valid6162 : node6162.valid ![2,6,6,1,0,0,2,0] ![5,9,6,4,3,2,2,2]=true := by decide +kernel
def node6163 : Tree := .branch 6 2 node6161 node6162
theorem valid6163 : node6163.valid ![2,6,6,1,0,0,0,0] ![5,9,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6161,valid6162⟩
def node6164 : Tree := .branch 3 1 node6152 node6163
theorem valid6164 : node6164.valid ![2,6,6,0,0,0,0,0] ![5,9,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6152,valid6163⟩
def node6165 : Tree := .skip
theorem valid6165 : node6165.valid ![2,10,6,0,0,0,0,0] ![5,10,6,4,3,2,2,2]=true := by decide +kernel
def node6166 : Tree := .branch 1 10 node6164 node6165
theorem valid6166 : node6166.valid ![2,6,6,0,0,0,0,0] ![5,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6164,valid6165⟩
def node6167 : Tree := .branch 0 2 node6147 node6166
theorem valid6167 : node6167.valid ![1,6,6,0,0,0,0,0] ![5,10,6,4,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6147,valid6166⟩
def node6168 : Tree := (.bad r3150)
theorem valid6168 : node6168.valid ![1,6,6,0,0,3,0,0] ![5,10,6,4,3,3,2,2]=true := by decide +kernel
def node6169 : Tree := .branch 5 3 node6167 node6168
theorem valid6169 : node6169.valid ![1,6,6,0,0,0,0,0] ![5,10,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6167,valid6168⟩
def node6170 : Tree := .branch 1 6 node6138 node6169
theorem valid6170 : node6170.valid ![1,5,6,0,0,0,0,0] ![5,10,6,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6138,valid6169⟩
def node6171 : Tree := (.bad r3024)
theorem valid6171 : node6171.valid ![1,5,6,5,0,0,0,0] ![5,10,6,5,3,3,2,2]=true := by decide +kernel
def node6172 : Tree := .branch 3 5 node6170 node6171
theorem valid6172 : node6172.valid ![1,5,6,0,0,0,0,0] ![5,10,6,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6170,valid6171⟩
def node6173 : Tree := (.bad r3013)
theorem valid6173 : node6173.valid ![1,5,6,0,4,0,0,0] ![5,10,6,5,4,3,2,2]=true := by decide +kernel
def node6174 : Tree := .branch 4 4 node6172 node6173
theorem valid6174 : node6174.valid ![1,5,6,0,0,0,0,0] ![5,10,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6172,valid6173⟩
def node6175 : Tree := .branch 0 1 node6121 node6174
theorem valid6175 : node6175.valid ![0,5,6,0,0,0,0,0] ![5,10,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6121,valid6174⟩
def node6176 : Tree := .branch 1 5 node6088 node6175
theorem valid6176 : node6176.valid ![0,4,6,0,0,0,0,0] ![5,10,6,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6088,valid6175⟩
def node6177 : Tree := (.bad r1406)
theorem valid6177 : node6177.valid ![0,4,6,6,0,0,0,0] ![5,10,6,6,4,3,2,2]=true := by decide +kernel
def node6178 : Tree := .branch 3 6 node6176 node6177
theorem valid6178 : node6178.valid ![0,4,6,0,0,0,0,0] ![5,10,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6176,valid6177⟩
def node6179 : Tree := (.bad r1385)
theorem valid6179 : node6179.valid ![0,4,6,0,0,4,0,0] ![5,10,6,6,4,4,2,2]=true := by decide +kernel
def node6180 : Tree := .branch 5 4 node6178 node6179
theorem valid6180 : node6180.valid ![0,4,6,0,0,0,0,0] ![5,10,6,6,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6178,valid6179⟩
def node6181 : Tree := (.bad r1397)
theorem valid6181 : node6181.valid ![0,4,6,0,0,0,3,0] ![5,10,6,6,4,4,3,2]=true := by decide +kernel
def node6182 : Tree := .branch 6 3 node6180 node6181
theorem valid6182 : node6182.valid ![0,4,6,0,0,0,0,0] ![5,10,6,6,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6180,valid6181⟩
def node6183 : Tree := .branch 1 4 node6055 node6182
theorem valid6183 : node6183.valid ![0,3,6,0,0,0,0,0] ![5,10,6,6,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6055,valid6182⟩
def node6184 : Tree := (.bad r1200)
theorem valid6184 : node6184.valid ![0,3,6,7,0,0,0,0] ![5,10,6,7,4,4,3,2]=true := by decide +kernel
def node6185 : Tree := .branch 3 7 node6183 node6184
theorem valid6185 : node6185.valid ![0,3,6,0,0,0,0,0] ![5,10,6,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6183,valid6184⟩
def node6186 : Tree := .branch 1 3 node6004 node6185
theorem valid6186 : node6186.valid ![0,2,6,0,0,0,0,0] ![5,10,6,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6004,valid6185⟩
def node6187 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1002))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r570))) (.bad r525)) (.bad r1003))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r575))) (.branch 5 2 (.branch 7 1 .skip (.bad r573)) (.bad r802))) (.bad r528)) (.bad r574))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r535))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r534)) (.bad r580))) (.bad r804))) (.bad r576)) (.bad r803)) (.bad r1004))) (.bad r572)))
theorem valid6187 : node6187.valid ![0,2,7,0,0,0,0,0] ![0,2,7,0,4,3,3,2]=true := by decide +kernel
def node6188 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1002))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r2746))) (.bad r1003))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573))) (.bad r575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r535))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r804)) (.bad r2680))) (.bad r803)) (.bad r1004))) (.bad r2679)) (.bad r2747)))
theorem valid6188 : node6188.valid ![1,2,7,0,0,0,0,0] ![1,2,7,0,4,3,2,2]=true := by decide +kernel
def node6189 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r800))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r569)) (.bad r571)))) (.branch 6 1 (.branch 5 3 .skip (.bad r570)) (.bad r2746))) (.bad r1003))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r800)) (.bad r1002)))) (.branch 7 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r569)) (.bad r5372))) (.bad r571))) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r570)) (.bad r5373))) (.bad r2746))) (.bad r1003))))
theorem valid6189 : node6189.valid ![2,2,7,0,0,0,0,0] ![5,2,7,0,0,3,2,2]=true := by decide +kernel
def node6190 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573))) (.bad r575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r2681))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r580)) (.bad r804)) (.bad r2680))) (.bad r803)) (.bad r1004))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r574)) (.bad r802)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r527)) (.bad r573)) (.bad r5375))) (.bad r575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r6532))) (.bad r2681))) (.branch 4 3 (.branch 7 1 .skip (.bad r577)) (.bad r1005))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r580)) (.bad r5239))) (.bad r804)) (.bad r2680))) (.bad r803)) (.bad r1004)))) (.bad r2679)) (.bad r2747))
theorem valid6190 : node6190.valid ![2,2,7,0,1,0,0,0] ![5,2,7,0,4,3,2,2]=true := by decide +kernel
def node6191 : Tree := .branch 4 1 node6189 node6190
theorem valid6191 : node6191.valid ![2,2,7,0,0,0,0,0] ![5,2,7,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6189,valid6190⟩
def node6192 : Tree := .branch 0 2 node6188 node6191
theorem valid6192 : node6192.valid ![1,2,7,0,0,0,0,0] ![5,2,7,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6188,valid6191⟩
def node6193 : Tree := (.bad r2745)
theorem valid6193 : node6193.valid ![1,2,7,0,0,0,3,0] ![5,2,7,0,4,3,3,2]=true := by decide +kernel
def node6194 : Tree := .branch 6 3 node6192 node6193
theorem valid6194 : node6194.valid ![1,2,7,0,0,0,0,0] ![5,2,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6192,valid6193⟩
def node6195 : Tree := .branch 0 1 node6187 node6194
theorem valid6195 : node6195.valid ![0,2,7,0,0,0,0,0] ![5,2,7,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6187,valid6194⟩
def node6196 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r583)) (.bad r584)) (.bad r806))) (.bad r805))) (.branch 7 2 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1007))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r587))) (.branch 5 1 (.branch 6 1 .skip (.bad r590)) (.bad r997))) (.bad r544)) (.bad r588))) (.branch 4 2 (.branch 6 1 (.branch 5 2 .skip (.bad r541)) (.bad r807)) (.bad r1008))) (.bad r585)))
theorem valid6196 : node6196.valid ![0,2,7,1,0,0,0,0] ![0,2,7,1,3,2,2,2]=true := by decide +kernel
def node6197 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r591))) (.bad r1010))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595)) (.bad r810))) (.bad r998))) (.branch 5 2 (.branch 4 3 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1001))) (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r810)) (.bad r599)) (.bad r1000))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r799))) (.branch 3 5 (.branch 6 1 .skip (.bad r565)) (.bad r601))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 3 6 (.row 4) (.bad r567))) (.bad r812)) (.bad r798))) (.bad r600)) (.bad r813))) (.bad r797)) (.bad r811))) (.bad r809)) (.bad r1009))
theorem valid6197 : node6197.valid ![0,2,7,2,0,0,0,0] ![0,2,7,6,3,2,2,2]=true := by decide +kernel
def node6198 : Tree := .branch 3 2 node6196 node6197
theorem valid6198 : node6198.valid ![0,2,7,1,0,0,0,0] ![0,2,7,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6196,valid6197⟩
def node6199 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r583)) (.bad r584)) (.bad r806))) (.bad r805))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r997)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2684)) (.bad r1008))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r807)) (.bad r1007))) (.bad r585)) (.bad r2683)))
theorem valid6199 : node6199.valid ![1,2,7,1,0,0,0,0] ![1,2,7,1,3,2,2,2]=true := by decide +kernel
def node6200 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r591))) (.bad r1010))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r596))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r594)) (.bad r595)) (.bad r810))) (.bad r998))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r600)) (.bad r2748)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r813))) (.branch 4 1 (.branch 7 1 (.branch 3 5 .skip (.bad r799)) (.bad r597)) (.bad r812))) (.branch 6 1 (.branch 7 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r810)) (.bad r798))) (.bad r601)) (.bad r599)) (.bad r1000))) (.bad r797)) (.bad r811))) (.bad r809)) (.bad r1009))
theorem valid6200 : node6200.valid ![1,2,7,2,0,0,0,0] ![1,2,7,5,3,2,2,2]=true := by decide +kernel
def node6201 : Tree := .branch 3 2 node6199 node6200
theorem valid6201 : node6201.valid ![1,2,7,1,0,0,0,0] ![1,2,7,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6199,valid6200⟩
def node6202 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r584))) (.branch 6 1 (.branch 7 1 .skip (.bad r806)) (.bad r2682))) (.bad r583)) (.bad r805))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r588)) (.bad r997)))) (.branch 4 2 (.branch 5 1 .skip (.bad r2684)) (.bad r1008))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r590)) (.bad r807)) (.bad r1007))) (.bad r585)) (.bad r2683)))
theorem valid6202 : node6202.valid ![2,2,7,1,0,0,0,0] ![2,2,7,1,3,2,2,2]=true := by decide +kernel
def node6203 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r581)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r584))) (.branch 6 1 (.branch 7 1 .skip (.bad r806)) (.bad r2682))) (.bad r583)) (.bad r805))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r805)) (.bad r2682)))) (.branch 6 1 (.branch 5 2 .skip (.bad r806)) (.bad r5379))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2682))) (.bad r6671))) (.bad r6670))) (.bad r5378))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5240))) (.branch 5 2 (.branch 0 5 .skip (.bad r6534)) (.bad r588))) (.bad r997))) (.branch 4 2 (.branch 5 1 .skip (.bad r2684)) (.bad r1008))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r590)) (.bad r5241))) (.bad r807)) (.bad r1007))) (.bad r585)) (.bad r2683)))
theorem valid6203 : node6203.valid ![3,2,7,1,0,0,0,0] ![5,2,7,1,3,2,2,2]=true := by decide +kernel
def node6204 : Tree := .branch 0 3 node6202 node6203
theorem valid6204 : node6204.valid ![2,2,7,1,0,0,0,0] ![5,2,7,1,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6202,valid6203⟩
def node6205 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r998)) (.bad r810)))) (.branch 5 1 (.branch 4 2 .skip (.bad r596)) (.bad r1010))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r591)) (.bad r595))) (.bad r999)) (.bad r2685))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r600)) (.bad r2748)))) (.branch 3 4 (.branch 4 1 .skip (.bad r1001)) (.bad r813))) (.branch 3 4 (.branch 4 1 (.branch 7 1 .skip (.bad r597)) (.bad r812)) (.bad r3756))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.bad r601)) (.bad r599)) (.bad r1000)) (.bad r3755))) (.bad r811)))
theorem valid6205 : node6205.valid ![2,2,7,2,0,0,0,0] ![2,2,7,5,2,2,1,1]=true := by decide +kernel
def node6206 : Tree := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 4 1 (.branch 0 5 .skip (.bad r6535)) (.bad r998))) (.bad r810))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r596)) (.bad r5243))) (.bad r1010))) (.branch 7 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 .skip (.bad r5242))) (.branch 5 1 (.branch 0 5 .skip (.bad r6536)) (.bad r595))) (.bad r591)) (.bad r999)) (.bad r2685))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 5 .skip (.bad r6672))) (.branch 3 4 (.branch 0 5 .skip (.bad r6537)) (.bad r813))) (.branch 0 4 (.branch 3 4 (.branch 7 1 .skip (.bad r597)) (.bad r3756)) (.bad r5382))) (.branch 3 4 (.branch 6 1 (.branch 7 1 .skip (.bad r599)) (.bad r1000)) (.bad r4575))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r2748)) (.bad r5244))) (.bad r1001)) (.bad r812)) (.bad r3755))) (.bad r811)) (.bad r4574)))
theorem valid6206 : node6206.valid ![3,2,7,2,0,0,0,0] ![5,2,7,5,2,2,1,1]=true := by decide +kernel
def node6207 : Tree := .branch 0 3 node6205 node6206
theorem valid6207 : node6207.valid ![2,2,7,2,0,0,0,0] ![5,2,7,5,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6205,valid6206⟩
def node6208 : Tree := (.bad r3754)
theorem valid6208 : node6208.valid ![2,2,7,2,3,0,0,0] ![5,2,7,5,3,2,1,1]=true := by decide +kernel
def node6209 : Tree := .branch 4 3 node6207 node6208
theorem valid6209 : node6209.valid ![2,2,7,2,0,0,0,0] ![5,2,7,5,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6207,valid6208⟩

end
end Profile61

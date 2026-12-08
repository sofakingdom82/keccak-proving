import Profile60Boxes23
import Profile60Boxes24
import Profile60Rows0
import Profile60Rows1
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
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
def node2250 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r985)) (.bad r1108)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1443))) (.bad r1351))) (.bad r1349))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r986)) (.bad r1350))) (.bad r1229))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 1 9 .skip (.bad r1353))) (.branch 1 9 (.branch 3 3 .skip (.bad r1233)) (.bad r1352))) (.branch 3 3 (.branch 6 1 (.branch 1 10 .skip (.bad r1444)) (.bad r988)) (.bad r1234))) (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.bad r1110)) (.bad r1231)) (.bad r1235))) (.bad r1109)) (.bad r1232))) (.bad r1230)) (.bad r1228))
theorem valid2250 : node2250.valid ![0,8,5,1,0,0,0] ![0,10,5,4,3,2,2]=true := by decide +kernel
def node2251 : Tree := .branch 1 8 node2249 node2250
theorem valid2251 : node2251.valid ![0,7,5,1,0,0,0] ![0,10,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2249,valid2250⟩
def node2252 : Tree := (.bad r1112)
theorem valid2252 : node2252.valid ![0,7,5,5,0,0,0] ![0,10,5,5,3,2,2]=true := by decide +kernel
def node2253 : Tree := .branch 3 5 node2251 node2252
theorem valid2253 : node2253.valid ![0,7,5,1,0,0,0] ![0,10,5,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2251,valid2252⟩
def node2254 : Tree := .branch 1 7 node2248 node2253
theorem valid2254 : node2254.valid ![0,6,5,1,0,0,0] ![0,10,5,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2248,valid2253⟩
def node2255 : Tree := (.bad r865)
theorem valid2255 : node2255.valid ![0,6,5,1,4,0,0] ![0,10,5,5,4,2,2]=true := by decide +kernel
def node2256 : Tree := .branch 4 4 node2254 node2255
theorem valid2256 : node2256.valid ![0,6,5,1,0,0,0] ![0,10,5,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2254,valid2255⟩
def node2257 : Tree := (.bad r983)
theorem valid2257 : node2257.valid ![0,6,5,1,0,3,0] ![0,10,5,5,4,3,2]=true := by decide +kernel
def node2258 : Tree := .branch 5 3 node2256 node2257
theorem valid2258 : node2258.valid ![0,6,5,1,0,0,0] ![0,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2256,valid2257⟩
def node2259 : Tree := .branch 3 1 node2247 node2258
theorem valid2259 : node2259.valid ![0,6,5,0,0,0,0] ![0,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2247,valid2258⟩
def node2260 : Tree := .branch 1 6 node2244 node2259
theorem valid2260 : node2260.valid ![0,5,5,0,0,0,0] ![0,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2244,valid2259⟩
def node2261 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r521)) (.bad r638)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r524))) (.branch 6 1 (.branch 4 4 .skip (.bad r747)) (.bad r755))) (.bad r858)) (.bad r1685))) (.bad r754)))
theorem valid2261 : node2261.valid ![1,5,5,0,0,0,0] ![1,5,5,0,4,3,2]=true := by decide +kernel
def node2262 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 0 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r521))) (.branch 6 2 (.branch 0 5 .skip (.branch 5 2 .skip (.bad r3397))) (.bad r2733))) (.bad r638)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1686))) (.branch 4 3 (.branch 6 1 .skip (.bad r755)) (.bad r2307))) (.bad r858)) (.bad r1685))) (.branch 4 4 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r755))) (.branch 5 1 (.branch 6 1 .skip (.bad r1686)) (.bad r2307))) (.bad r858)) (.bad r1685))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r2307)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1686)) (.bad r3400))) (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1685)) (.bad r2307)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1686)) (.bad r3400)))) (.bad r3399))) (.bad r2734))) (.bad r754)))
theorem valid2262 : node2262.valid ![2,5,5,0,0,0,0] ![5,5,5,0,4,3,2]=true := by decide +kernel
def node2263 : Tree := .branch 0 2 node2261 node2262
theorem valid2263 : node2263.valid ![1,5,5,0,0,0,0] ![5,5,5,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2261,valid2262⟩
def node2264 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r749)) (.bad r1688))) (.bad r757))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r866)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r527)) (.bad r751))) (.bad r644))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1693))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r1694))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r869)) (.bad r868)) (.bad r1691))) (.bad r867)) (.bad r1692))) (.bad r1690)) (.bad r1689)))
theorem valid2264 : node2264.valid ![1,5,5,1,0,0,0] ![1,5,5,5,3,2,2]=true := by decide +kernel
def node2265 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r749))) (.branch 6 1 (.branch 4 3 .skip (.bad r642)) (.bad r1688))) (.bad r757)) (.bad r2308))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3402))) (.bad r2309))) (.branch 4 2 (.branch 6 1 .skip (.bad r1688)) (.bad r2735))) (.bad r757)) (.bad r2308))))
theorem valid2265 : node2265.valid ![2,5,5,1,0,0,0] ![5,5,5,1,3,2,2]=true := by decide +kernel
def node2266 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r866)))) (.branch 5 1 (.branch 4 2 .skip (.bad r644)) (.bad r2310))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1693))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r1694))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r868)) (.bad r1691)) (.bad r2311))) (.bad r867)) (.bad r1692))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2737))) (.branch 6 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r866)) (.bad r3403))) (.bad r2310))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 .skip (.bad r3405))) (.branch 0 4 (.branch 3 4 .skip (.bad r1693)) (.bad r3404))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r1694))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r868)) (.bad r1691)) (.bad r2311))) (.bad r1692))) (.bad r2736))) (.bad r1690)) (.bad r1689))
theorem valid2266 : node2266.valid ![2,5,5,2,0,0,0] ![5,5,5,5,3,2,2]=true := by decide +kernel
def node2267 : Tree := .branch 3 2 node2265 node2266
theorem valid2267 : node2267.valid ![2,5,5,1,0,0,0] ![5,5,5,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2265,valid2266⟩
def node2268 : Tree := .branch 0 2 node2264 node2267
theorem valid2268 : node2268.valid ![1,5,5,1,0,0,0] ![5,5,5,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2264,valid2267⟩
def node2269 : Tree := (.bad r865)
theorem valid2269 : node2269.valid ![1,5,5,1,4,0,0] ![5,5,5,5,4,2,2]=true := by decide +kernel
def node2270 : Tree := .branch 4 4 node2268 node2269
theorem valid2270 : node2270.valid ![1,5,5,1,0,0,0] ![5,5,5,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2268,valid2269⟩
def node2271 : Tree := (.bad r1687)
theorem valid2271 : node2271.valid ![1,5,5,1,0,3,0] ![5,5,5,5,4,3,2]=true := by decide +kernel
def node2272 : Tree := .branch 5 3 node2270 node2271
theorem valid2272 : node2272.valid ![1,5,5,1,0,0,0] ![5,5,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2270,valid2271⟩
def node2273 : Tree := .branch 3 1 node2263 node2272
theorem valid2273 : node2273.valid ![1,5,5,0,0,0,0] ![5,5,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2263,valid2272⟩
def node2274 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r521)) (.bad r638)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r755))) (.branch 5 1 (.branch 6 1 .skip (.bad r981)) (.bad r982))) (.bad r858)) (.bad r980))) (.bad r754))) (.branch 5 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r986))) (.branch 4 2 (.branch 6 1 .skip (.bad r984)) (.bad r1771))) (.bad r757)) (.bad r985))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r991)) (.bad r1774)))) (.branch 4 1 (.branch 3 4 .skip (.bad r992)) (.bad r1773))) (.branch 6 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r866)) (.bad r990))) (.bad r993)) (.bad r988))) (.bad r989)) (.bad r987)) (.bad r1772))) (.bad r983)))
theorem valid2274 : node2274.valid ![1,6,5,0,0,0,0] ![1,6,5,4,3,3,2]=true := by decide +kernel
def node2275 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1104)) (.bad r1105)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r980)) (.bad r982)))) (.branch 5 1 (.branch 4 3 .skip (.bad r981)) (.bad r1845))) (.bad r1106))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1441))) (.branch 6 2 (.branch 1 10 .skip (.bad r1442)) (.bad r1104))) (.bad r1105))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r1348))) (.bad r1227))) (.branch 4 2 (.branch 6 1 .skip (.bad r1225)) (.bad r1909))) (.bad r1106)) (.bad r1226))))
theorem valid2275 : node2275.valid ![1,7,5,0,0,0,0] ![1,10,5,0,3,2,2]=true := by decide +kernel
def node2276 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r985)) (.bad r1108)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r756)) (.bad r984))) (.bad r986))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 3 .skip (.bad r1850))) (.branch 3 3 (.branch 6 1 .skip (.bad r988)) (.bad r1851))) (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.bad r1111)) (.bad r1110)) (.bad r1848))) (.bad r1109)) (.bad r1849))) (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 3 (.branch 3 2 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1443))) (.branch 4 2 (.branch 1 10 .skip (.bad r1445)) (.bad r1232))) (.bad r1235))) (.branch 4 1 (.branch 3 2 .skip (.branch 1 9 (.branch 3 3 .skip (.bad r1233)) (.bad r1352))) (.bad r1911))) (.branch 6 1 (.branch 3 3 (.branch 4 2 (.branch 3 2 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r1351))) (.branch 1 9 (.branch 4 1 .skip (.bad r1231)) (.bad r1960))) (.bad r1108)) (.bad r1234)) (.bad r1229))) (.bad r1912)) (.bad r1910))) (.bad r1847)) (.bad r1846))
theorem valid2276 : node2276.valid ![1,7,5,1,0,0,0] ![1,10,5,4,3,2,2]=true := by decide +kernel
def node2277 : Tree := .branch 3 1 node2275 node2276
theorem valid2277 : node2277.valid ![1,7,5,0,0,0,0] ![1,10,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2275,valid2276⟩
def node2278 : Tree := (.bad r1844)
theorem valid2278 : node2278.valid ![1,7,5,0,0,3,0] ![1,10,5,4,3,3,2]=true := by decide +kernel
def node2279 : Tree := .branch 5 3 node2277 node2278
theorem valid2279 : node2279.valid ![1,7,5,0,0,0,0] ![1,10,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2277,valid2278⟩
def node2280 : Tree := .branch 1 7 node2274 node2279
theorem valid2280 : node2280.valid ![1,6,5,0,0,0,0] ![1,10,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2274,valid2279⟩
def node2281 : Tree := (.branch 1 7 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1769))) (.bad r2349))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r980)) (.bad r982)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r857)) (.bad r755))) (.bad r981))) (.bad r754)) (.bad r2350))) (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 9 .skip (.bad r1958)) (.bad r1104))) (.bad r1105))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r1348))) (.bad r2392))) (.branch 6 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r982)) (.bad r1909))) (.bad r1845))) (.bad r1106)) (.bad r2391))) (.bad r1844)))
theorem valid2281 : node2281.valid ![2,6,5,0,0,0,0] ![2,9,5,0,3,3,2]=true := by decide +kernel
def node2282 : Tree := (.branch 1 9 (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 6 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1769))) (.bad r2349))) (.branch 6 2 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r980)) (.bad r982)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 3 .skip (.bad r2437))) (.bad r2844))) (.bad r2391))) (.branch 1 8 (.branch 5 2 (.branch 4 2 .skip (.branch 0 5 (.branch 5 1 .skip (.branch 1 7 (.branch 4 3 .skip (.bad r982)) (.bad r2844))) (.branch 1 7 (.branch 5 1 .skip (.bad r4066)) .skip))) (.bad r3505)) .skip)) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r981)) (.bad r2392)) (.bad r3506))) (.bad r2786))) (.bad r2350))) (.bad r2785)) .skip)
theorem valid2282 : node2282.valid ![3,6,5,0,0,0,0] ![5,9,5,0,3,3,2]=true := by decide +kernel
def node2283 : Tree := .branch 0 3 node2281 node2282
theorem valid2283 : node2283.valid ![2,6,5,0,0,0,0] ![5,9,5,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2281,valid2282⟩
def node2284 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r984))) (.branch 5 1 (.branch 6 1 .skip (.bad r986)) (.bad r1771))) (.bad r757)) (.bad r985))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r991)) (.bad r1774)))) (.branch 3 3 (.branch 4 1 .skip (.bad r1773)) (.bad r2353))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.bad r993)) (.bad r988)) (.bad r2352))) (.bad r987)) (.bad r1772)))
theorem valid2284 : node2284.valid ![2,6,5,1,0,0,0] ![2,6,5,4,2,2,2]=true := by decide +kernel
def node2285 : Tree := (.branch 6 2 (.branch 3 2 (.branch 6 1 (.branch 1 8 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r985)) (.bad r1108)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r1959))) (.bad r2438))) (.bad r1910))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r986)) (.bad r1911))) (.bad r2393))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 1 8 .skip (.bad r1912))) (.branch 1 8 (.branch 3 3 .skip (.bad r1850)) (.bad r2439))) (.branch 3 3 (.branch 6 1 (.branch 1 9 .skip (.bad r1960)) (.bad r988)) (.bad r1851))) (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 3 3 .skip (.branch 1 8 (.branch 3 4 .skip (.bad r1111)) (.bad r1235))) (.bad r2482)) (.bad r1110)) (.bad r1848))) (.bad r1109)) (.bad r1849))) (.bad r1846))
theorem valid2285 : node2285.valid ![2,7,5,1,0,0,0] ![2,9,5,4,2,2,2]=true := by decide +kernel
def node2286 : Tree := .branch 1 7 node2284 node2285
theorem valid2286 : node2286.valid ![2,6,5,1,0,0,0] ![2,9,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2284,valid2285⟩
def node2287 : Tree := (.branch 6 2 (.branch 1 9 (.branch 3 2 (.branch 6 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r1910))) (.branch 5 2 (.branch 1 8 .skip (.bad r2438)) (.bad r985))) (.bad r1771))) (.branch 1 8 (.branch 5 1 .skip (.branch 4 2 (.branch 0 5 (.branch 5 2 .skip (.branch 1 7 (.branch 4 1 .skip (.bad r985)) (.bad r2845))) (.branch 1 7 (.branch 5 2 .skip (.bad r4067)) .skip)) (.bad r1771))) .skip)) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2393)) (.bad r3507))) (.branch 1 7 (.branch 5 1 .skip (.bad r984)) (.bad r2846))) (.bad r756)) (.bad r986))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r1912)) (.bad r3589))) (.bad r4069))) (.branch 3 3 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2439)) (.bad r3588))) (.bad r2353))) (.branch 3 3 (.branch 6 1 (.branch 1 8 .skip (.bad r2896)) (.bad r988)) (.bad r2789))) (.branch 5 1 (.branch 6 1 (.branch 3 4 (.branch 3 3 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2847)) (.bad r3508))) (.bad r1774)) (.bad r1773)) (.bad r2352))) (.bad r1772)) (.bad r2788))) .skip) (.bad r2787))
theorem valid2287 : node2287.valid ![3,6,5,1,0,0,0] ![5,9,5,4,2,2,2]=true := by decide +kernel
def node2288 : Tree := .branch 0 3 node2286 node2287
theorem valid2288 : node2288.valid ![2,6,5,1,0,0,0] ![5,9,5,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2286,valid2287⟩
def node2289 : Tree := (.bad r983)
theorem valid2289 : node2289.valid ![2,6,5,1,0,3,0] ![5,9,5,4,2,3,2]=true := by decide +kernel
def node2290 : Tree := .branch 5 3 node2288 node2289
theorem valid2290 : node2290.valid ![2,6,5,1,0,0,0] ![5,9,5,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2288,valid2289⟩
def node2291 : Tree := (.bad r2351)
theorem valid2291 : node2291.valid ![2,6,5,1,3,0,0] ![5,9,5,4,3,3,2]=true := by decide +kernel
def node2292 : Tree := .branch 4 3 node2290 node2291
theorem valid2292 : node2292.valid ![2,6,5,1,0,0,0] ![5,9,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2290,valid2291⟩
def node2293 : Tree := .branch 3 1 node2283 node2292
theorem valid2293 : node2293.valid ![2,6,5,0,0,0,0] ![5,9,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2283,valid2292⟩
def node2294 : Tree := .skip
theorem valid2294 : node2294.valid ![2,10,5,0,0,0,0] ![5,10,5,4,3,3,2]=true := by decide +kernel
def node2295 : Tree := .branch 1 10 node2293 node2294
theorem valid2295 : node2295.valid ![2,6,5,0,0,0,0] ![5,10,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2293,valid2294⟩
def node2296 : Tree := .branch 0 2 node2280 node2295
theorem valid2296 : node2296.valid ![1,6,5,0,0,0,0] ![5,10,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2280,valid2295⟩
def node2297 : Tree := (.bad r1775)
theorem valid2297 : node2297.valid ![1,6,5,5,0,0,0] ![5,10,5,5,3,3,2]=true := by decide +kernel
def node2298 : Tree := .branch 3 5 node2296 node2297
theorem valid2298 : node2298.valid ![1,6,5,0,0,0,0] ![5,10,5,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2296,valid2297⟩
def node2299 : Tree := (.bad r1770)
theorem valid2299 : node2299.valid ![1,6,5,0,4,0,0] ![5,10,5,5,4,3,2]=true := by decide +kernel
def node2300 : Tree := .branch 4 4 node2298 node2299
theorem valid2300 : node2300.valid ![1,6,5,0,0,0,0] ![5,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2298,valid2299⟩
def node2301 : Tree := .branch 1 6 node2273 node2300
theorem valid2301 : node2301.valid ![1,5,5,0,0,0,0] ![5,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2273,valid2300⟩
def node2302 : Tree := .branch 0 1 node2260 node2301
theorem valid2302 : node2302.valid ![0,5,5,0,0,0,0] ![5,10,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2260,valid2301⟩
def node2303 : Tree := (.bad r870)
theorem valid2303 : node2303.valid ![0,5,5,6,0,0,0] ![5,10,5,6,4,3,2]=true := by decide +kernel
def node2304 : Tree := .branch 3 6 node2302 node2303
theorem valid2304 : node2304.valid ![0,5,5,0,0,0,0] ![5,10,5,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2302,valid2303⟩
def node2305 : Tree := (.bad r856)
theorem valid2305 : node2305.valid ![0,5,5,0,0,4,0] ![5,10,5,6,4,4,2]=true := by decide +kernel
def node2306 : Tree := .branch 5 4 node2304 node2305
theorem valid2306 : node2306.valid ![0,5,5,0,0,0,0] ![5,10,5,6,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2304,valid2305⟩
def node2307 : Tree := (.bad r864)
theorem valid2307 : node2307.valid ![0,5,5,0,0,0,3] ![5,10,5,6,4,4,3]=true := by decide +kernel
def node2308 : Tree := .branch 6 3 node2306 node2307
theorem valid2308 : node2308.valid ![0,5,5,0,0,0,0] ![5,10,5,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2306,valid2307⟩
def node2309 : Tree := .branch 1 5 node2241 node2308
theorem valid2309 : node2309.valid ![0,4,5,0,0,0,0] ![5,10,5,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2241,valid2308⟩
def node2310 : Tree := (.bad r760)
theorem valid2310 : node2310.valid ![0,4,5,7,0,0,0] ![5,10,5,7,4,4,3]=true := by decide +kernel
def node2311 : Tree := .branch 3 7 node2309 node2310
theorem valid2311 : node2311.valid ![0,4,5,0,0,0,0] ![5,10,5,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2309,valid2310⟩
def node2312 : Tree := .branch 1 4 node2212 node2311
theorem valid2312 : node2312.valid ![0,3,5,0,0,0,0] ![5,10,5,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2212,valid2311⟩
def node2313 : Tree := (.bad r640)
theorem valid2313 : node2313.valid ![0,3,5,0,5,0,0] ![5,10,5,7,5,4,3]=true := by decide +kernel
def node2314 : Tree := .branch 4 5 node2312 node2313
theorem valid2314 : node2314.valid ![0,3,5,0,0,0,0] ![5,10,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2312,valid2313⟩
def node2315 : Tree := .branch 1 3 node2181 node2314
theorem valid2315 : node2315.valid ![0,2,5,0,0,0,0] ![5,10,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2181,valid2314⟩
def node2316 : Tree := .branch 1 2 node2150 node2315
theorem valid2316 : node2316.valid ![0,1,5,0,0,0,0] ![5,10,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2150,valid2315⟩
def node2317 : Tree := (.bad r398)
theorem valid2317 : node2317.valid ![0,1,5,8,0,0,0] ![5,10,5,8,5,4,3]=true := by decide +kernel
def node2318 : Tree := .branch 3 8 node2316 node2317
theorem valid2318 : node2318.valid ![0,1,5,0,0,0,0] ![5,10,5,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2316,valid2317⟩
def node2319 : Tree := (.bad r398)
theorem valid2319 : node2319.valid ![0,1,5,9,0,0,0] ![5,10,5,9,5,4,3]=true := by decide +kernel
def node2320 : Tree := .branch 3 9 node2318 node2319
theorem valid2320 : node2320.valid ![0,1,5,0,0,0,0] ![5,10,5,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2318,valid2319⟩
def node2321 : Tree := .branch 1 1 node2121 node2320
theorem valid2321 : node2321.valid ![0,0,5,0,0,0,0] ![5,10,5,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2121,valid2320⟩
def node2322 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r260))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r170))) (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r236))) (.bad r265))) (.bad r235)) (.bad r264))) (.bad r262))) (.bad r233)) (.bad r261)))
theorem valid2322 : node2322.valid ![0,0,6,0,0,0,0] ![0,0,6,0,5,4,3]=true := by decide +kernel
def node2323 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 0 3 (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r169)) (.bad r2518))) (.bad r232))))
theorem valid2323 : node2323.valid ![1,0,6,0,0,0,0] ![5,0,6,0,0,4,3]=true := by decide +kernel
def node2324 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r204))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r236))) (.bad r265))) (.bad r235)) (.bad r264))) (.bad r262))) (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r265)) (.bad r2020))) (.bad r235)) (.bad r264))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r265))) (.branch 4 4 (.branch 6 1 .skip (.bad r263)) (.bad r2020))) (.bad r235)) (.bad r264)))) (.bad r262)))) (.bad r233)) (.bad r261))
theorem valid2324 : node2324.valid ![1,0,6,0,1,0,0] ![5,0,6,0,5,4,3]=true := by decide +kernel
def node2325 : Tree := .branch 4 1 node2323 node2324
theorem valid2325 : node2325.valid ![1,0,6,0,0,0,0] ![5,0,6,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2323,valid2324⟩
def node2326 : Tree := .branch 0 1 node2322 node2325
theorem valid2326 : node2326.valid ![0,0,6,0,0,0,0] ![5,0,6,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2322,valid2325⟩
def node2327 : Tree := (.branch 3 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r267))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r240))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r270))) (.bad r269))) (.bad r208)) (.bad r268))) (.branch 6 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 3 (.branch 5 3 (.branch 6 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r245))) (.bad r244)) (.bad r275))) (.bad r274))) (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r278)) (.bad r279))) (.bad r250)) (.bad r277))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 3 6 .skip (.branch 4 2 .skip (.bad r229))) (.bad r282))) (.branch 6 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r254)) (.bad r258))) (.bad r280))) (.bad r255)) (.bad r253)) (.bad r281))) (.bad r249))) (.bad r276)) (.bad r243)))
theorem valid2327 : node2327.valid ![0,0,6,1,0,0,0] ![0,0,6,6,4,3,3]=true := by decide +kernel
def node2328 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r267))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r240)) (.bad r242)))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r270))) (.bad r269))) (.bad r208)) (.bad r268))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r238)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r239))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r242))) (.bad r2022))) (.bad r269)) (.bad r2021))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r267)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2022))) (.branch 6 1 (.branch 4 4 .skip (.bad r242)) (.bad r270))) (.bad r269)) (.bad r2021)))) (.bad r208)) (.bad r268))))
theorem valid2328 : node2328.valid ![1,0,6,1,0,0,0] ![5,0,6,1,4,3,3]=true := by decide +kernel
def node2329 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r246))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r245))) (.bad r247))) (.bad r244)) (.bad r274))) (.branch 4 3 (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r250)) (.bad r251)) (.bad r278))) (.bad r277))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 5 .skip (.bad r1456))) (.branch 3 5 (.branch 4 1 .skip (.bad r282)) (.bad r1460))) (.branch 4 1 (.branch 6 1 .skip (.bad r280)) (.bad r1459))) (.bad r253)) (.bad r281))) (.bad r249)) (.bad r1458)))
theorem valid2329 : node2329.valid ![1,0,6,2,0,0,0] ![1,0,6,6,3,3,2]=true := by decide +kernel
def node2330 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r273))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r275)))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r2024))) (.bad r274))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r272)) (.bad r273)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r275)))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r2024))) (.bad r274))))
theorem valid2330 : node2330.valid ![2,0,6,2,0,0,0] ![5,0,6,2,3,2,2]=true := by decide +kernel
def node2331 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r277))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r248)) (.bad r251))) (.bad r278))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 3 5 .skip (.bad r1456))) (.branch 3 5 (.branch 4 1 .skip (.bad r282)) (.bad r1460))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r1457)) (.bad r280)) (.bad r1459))) (.bad r281))) (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r277)) (.bad r279)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r248)) (.bad r251)) (.bad r2916))) (.bad r278))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.branch 3 5 (.branch 0 5 .skip (.bad r3644)) (.bad r1456))) (.bad r2026))) (.branch 3 5 (.branch 4 1 .skip (.bad r282)) (.bad r1460))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r1457)) (.bad r280)) (.bad r1459))) (.bad r281)))) (.bad r1458)) (.bad r2025))
theorem valid2331 : node2331.valid ![2,0,6,3,0,0,0] ![5,0,6,6,3,2,2]=true := by decide +kernel
def node2332 : Tree := .branch 3 3 node2330 node2331
theorem valid2332 : node2332.valid ![2,0,6,2,0,0,0] ![5,0,6,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2330,valid2331⟩
def node2333 : Tree := (.bad r2023)
theorem valid2333 : node2333.valid ![2,0,6,2,0,3,0] ![5,0,6,6,3,3,2]=true := by decide +kernel
def node2334 : Tree := .branch 5 3 node2332 node2333
theorem valid2334 : node2334.valid ![2,0,6,2,0,0,0] ![5,0,6,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2332,valid2333⟩
def node2335 : Tree := .branch 0 2 node2329 node2334
theorem valid2335 : node2335.valid ![1,0,6,2,0,0,0] ![5,0,6,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2329,valid2334⟩
def node2336 : Tree := (.bad r276)
theorem valid2336 : node2336.valid ![1,0,6,2,4,0,0] ![5,0,6,6,4,3,2]=true := by decide +kernel
def node2337 : Tree := .branch 4 4 node2335 node2336
theorem valid2337 : node2337.valid ![1,0,6,2,0,0,0] ![5,0,6,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2335,valid2336⟩
def node2338 : Tree := (.bad r243)
theorem valid2338 : node2338.valid ![1,0,6,2,0,0,3] ![5,0,6,6,4,3,3]=true := by decide +kernel
def node2339 : Tree := .branch 6 3 node2337 node2338
theorem valid2339 : node2339.valid ![1,0,6,2,0,0,0] ![5,0,6,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2337,valid2338⟩

end
end Profile60

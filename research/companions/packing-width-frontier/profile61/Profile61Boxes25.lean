import Profile61Boxes24
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows25
import Profile61Rows27
import Profile61Rows28
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2250 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r241))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r2937))) (.bad r1295)) (.bad r2936))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r2938))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1298))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r2844))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1075)) (.bad r1297)) (.bad r1517))) (.bad r1074)) (.bad r2843))) (.bad r1296)) (.bad r1516)))
theorem valid2250 : node2250.valid ![1,5,1,2,1,0,0,0] ![1,5,1,2,5,3,2,2]=true := by decide +kernel
def node2251 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r242))) (.bad r2937))) (.bad r1295)) (.bad r2936))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2937))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r242)) (.bad r5824))) (.bad r1515))) (.bad r1295)) (.bad r2936))))
theorem valid2251 : node2251.valid ![2,5,1,2,1,0,0,0] ![5,5,1,2,1,3,2,2]=true := by decide +kernel
def node2252 : Tree := (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 6 1 (.branch 5 2 .skip (.bad r244)) (.bad r2938))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1298))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r2844))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1075)) (.bad r1297)) (.bad r1517))) (.bad r1074)) (.bad r2843)))
theorem valid2252 : node2252.valid ![2,5,1,2,2,0,0,0] ![2,5,1,2,5,2,2,1]=true := by decide +kernel
def node2253 : Tree := (.branch 4 5 (.branch 7 1 (.branch 0 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1297))) (.branch 5 1 (.branch 6 1 .skip (.bad r2844)) (.bad r1517))) (.bad r1074)) (.bad r2843))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r2843)) (.bad r1517)))) (.branch 5 1 (.branch 4 4 .skip (.bad r2844)) (.bad r5828))) (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1517))) (.bad r6999))) (.bad r6998))) (.bad r5826))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r244)) (.bad r1075)) (.bad r5827))) (.bad r1298)) (.bad r2938))) (.bad r4774))
theorem valid2253 : node2253.valid ![3,5,1,2,2,0,0,0] ![5,5,1,2,5,2,2,1]=true := by decide +kernel
def node2254 : Tree := .branch 0 3 node2252 node2253
theorem valid2254 : node2254.valid ![2,5,1,2,2,0,0,0] ![5,5,1,2,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2252,valid2253⟩
def node2255 : Tree := (.bad r1296)
theorem valid2255 : node2255.valid ![2,5,1,2,2,3,0,0] ![5,5,1,2,5,3,2,1]=true := by decide +kernel
def node2256 : Tree := .branch 5 3 node2254 node2255
theorem valid2256 : node2256.valid ![2,5,1,2,2,0,0,0] ![5,5,1,2,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2254,valid2255⟩
def node2257 : Tree := (.bad r1516)
theorem valid2257 : node2257.valid ![2,5,1,2,2,0,0,2] ![5,5,1,2,5,3,2,2]=true := by decide +kernel
def node2258 : Tree := .branch 7 2 node2256 node2257
theorem valid2258 : node2258.valid ![2,5,1,2,2,0,0,0] ![5,5,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2256,valid2257⟩
def node2259 : Tree := .branch 4 2 node2251 node2258
theorem valid2259 : node2259.valid ![2,5,1,2,1,0,0,0] ![5,5,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2251,valid2258⟩
def node2260 : Tree := .branch 0 2 node2250 node2259
theorem valid2260 : node2260.valid ![1,5,1,2,1,0,0,0] ![5,5,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2250,valid2259⟩
def node2261 : Tree := (.bad r1072)
theorem valid2261 : node2261.valid ![1,5,1,2,1,4,0,0] ![5,5,1,2,5,4,2,2]=true := by decide +kernel
def node2262 : Tree := .branch 5 4 node2260 node2261
theorem valid2262 : node2262.valid ![1,5,1,2,1,0,0,0] ![5,5,1,2,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2260,valid2261⟩
def node2263 : Tree := (.bad r105)
theorem valid2263 : node2263.valid ![1,5,1,2,1,0,0,3] ![5,5,1,2,5,4,2,3]=true := by decide +kernel
def node2264 : Tree := .branch 7 3 node2262 node2263
theorem valid2264 : node2264.valid ![1,5,1,2,1,0,0,0] ![5,5,1,2,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2262,valid2263⟩
def node2265 : Tree := (.bad r1514)
theorem valid2265 : node2265.valid ![1,5,1,2,1,0,3,0] ![5,5,1,2,5,4,3,3]=true := by decide +kernel
def node2266 : Tree := .branch 6 3 node2264 node2265
theorem valid2266 : node2266.valid ![1,5,1,2,1,0,0,0] ![5,5,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2264,valid2265⟩
def node2267 : Tree := .branch 4 1 node2249 node2266
theorem valid2267 : node2267.valid ![1,5,1,2,0,0,0,0] ![5,5,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2249,valid2266⟩
def node2268 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r1293)) (.bad r1513))) (.bad r1512))) (.bad r1292))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 5 2 (.branch 7 1 .skip (.bad r1515)) (.bad r1714))) (.bad r1295)) (.bad r2936))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r1517)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1298)) (.bad r1716))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1073)) (.bad r1297))) (.bad r1675)) (.bad r2938))) (.bad r1296)) (.bad r1516)) (.bad r1715))) (.bad r1514)))
theorem valid2268 : node2268.valid ![1,6,1,2,0,0,0,0] ![1,6,1,2,4,3,3,2]=true := by decide +kernel
def node2269 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1927))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1512)) (.bad r1888)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r1293))) (.bad r1513))) (.bad r1292)) (.bad r1928))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r2076)) (.bad r1927)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1512)) (.bad r1888)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2514))) (.bad r3424))) (.bad r2336))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1513)) (.bad r2337))) (.bad r3331))) (.bad r1928))) (.bad r3330)))
theorem valid2269 : node2269.valid ![1,7,1,2,0,0,0,0] ![1,10,1,2,0,3,3,2]=true := by decide +kernel
def node2270 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1515))) (.branch 6 1 (.branch 7 1 .skip (.bad r1890)) (.bad r1714))) (.bad r1295)) (.bad r1889))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r1517)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1716)) (.bad r3209))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1675)) (.bad r1891)) (.bad r3208))) (.bad r1516)) (.bad r1715)))
theorem valid2270 : node2270.valid ![1,7,1,2,1,0,0,0] ![1,7,1,2,4,2,2,2]=true := by decide +kernel
def node2271 : Tree := (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2515))) (.branch 6 2 (.branch 1 10 .skip (.bad r2517)) (.bad r1889))) (.bad r1714))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2339))) (.branch 1 9 (.branch 6 1 .skip (.bad r1515)) (.bad r3426))) (.bad r1294)) (.bad r1890))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 9 .skip (.bad r2341))) (.branch 4 3 (.branch 1 10 .skip (.bad r2518)) (.bad r2114))) (.branch 4 3 (.branch 7 1 .skip (.bad r1891)) (.bad r2115))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1716)) (.bad r2112)) (.bad r3333))) (.bad r1715)) (.bad r2113))) (.bad r3332))
theorem valid2271 : node2271.valid ![1,8,1,2,1,0,0,0] ![1,10,1,2,4,2,2,2]=true := by decide +kernel
def node2272 : Tree := .branch 1 8 node2270 node2271
theorem valid2272 : node2272.valid ![1,7,1,2,1,0,0,0] ![1,10,1,2,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2270,valid2271⟩
def node2273 : Tree := (.bad r1514)
theorem valid2273 : node2273.valid ![1,7,1,2,1,0,3,0] ![1,10,1,2,4,2,3,2]=true := by decide +kernel
def node2274 : Tree := .branch 6 3 node2272 node2273
theorem valid2274 : node2274.valid ![1,7,1,2,1,0,0,0] ![1,10,1,2,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2272,valid2273⟩
def node2275 : Tree := (.bad r3207)
theorem valid2275 : node2275.valid ![1,7,1,2,1,3,0,0] ![1,10,1,2,4,3,3,2]=true := by decide +kernel
def node2276 : Tree := .branch 5 3 node2274 node2275
theorem valid2276 : node2276.valid ![1,7,1,2,1,0,0,0] ![1,10,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2274,valid2275⟩
def node2277 : Tree := .branch 4 1 node2269 node2276
theorem valid2277 : node2277.valid ![1,7,1,2,0,0,0,0] ![1,10,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2269,valid2276⟩
def node2278 : Tree := .branch 1 7 node2268 node2277
theorem valid2278 : node2278.valid ![1,6,1,2,0,0,0,0] ![1,10,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2268,valid2277⟩
def node2279 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1293))) (.branch 6 1 (.branch 7 1 .skip (.bad r1513)) (.bad r2935))) (.bad r239)) (.bad r1512))) (.bad r1292))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 8 .skip (.bad r3330))) (.bad r1927))) (.bad r3087))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2336))) (.branch 6 2 (.branch 1 9 .skip (.bad r3424)) (.bad r1512))) (.bad r1888))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3331))) (.branch 1 8 (.branch 6 1 .skip (.bad r1293)) (.bad r4232))) (.bad r238)) (.bad r1513))) (.bad r1292)) (.bad r1928))))
theorem valid2279 : node2279.valid ![2,6,1,2,0,0,0,0] ![2,9,1,2,0,3,3,2]=true := by decide +kernel
def node2280 : Tree := (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1927)) (.bad r6044))) (.branch 0 4 (.branch 1 7 (.branch 7 1 .skip (.bad r99)) (.bad r4955)) (.bad r6045)))) (.bad r3087)))
theorem valid2280 : node2280.valid ![3,6,1,2,0,0,0,0] ![5,8,1,2,0,0,3,2]=true := by decide +kernel
def node2281 : Tree := (.branch 6 3 (.branch 0 4 (.branch 1 7 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1293))) (.branch 6 1 (.branch 7 1 .skip (.bad r1513)) (.bad r2935))) (.bad r239)) (.bad r1512))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1512)) (.bad r1888)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1513)) (.bad r4956))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r4232))) (.branch 5 2 (.branch 7 1 .skip (.bad r3331)) (.bad r5054))) (.bad r4231))) (.bad r1928))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1512)) (.bad r2935)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1513)) (.bad r6047))) (.branch 6 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r1513))) (.branch 5 2 (.branch 7 1 .skip (.bad r4956)) (.bad r6222))) (.bad r6220))) (.branch 1 7 (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r2935))) (.bad r7089))) (.bad r7088)) .skip)) (.bad r6046)) .skip)) (.bad r1292))
theorem valid2281 : node2281.valid ![3,6,1,2,0,1,0,0] ![5,8,1,2,0,3,3,2]=true := by decide +kernel
def node2282 : Tree := .branch 5 1 node2280 node2281
theorem valid2282 : node2282.valid ![3,6,1,2,0,0,0,0] ![5,8,1,2,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2280,valid2281⟩
def node2283 : Tree := .skip
theorem valid2283 : node2283.valid ![3,9,1,2,0,0,0,0] ![5,9,1,2,0,3,3,2]=true := by decide +kernel
def node2284 : Tree := .branch 1 9 node2282 node2283
theorem valid2284 : node2284.valid ![3,6,1,2,0,0,0,0] ![5,9,1,2,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2282,valid2283⟩
def node2285 : Tree := .branch 0 3 node2279 node2284
theorem valid2285 : node2285.valid ![2,6,1,2,0,0,0,0] ![5,9,1,2,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2279,valid2284⟩
def node2286 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2937))) (.branch 5 2 (.branch 7 1 .skip (.bad r1515)) (.bad r1714))) (.bad r1295)) (.bad r2936))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r1517)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1298)) (.bad r1716))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1073)) (.bad r1297))) (.bad r1675)) (.bad r2938))) (.bad r1296)) (.bad r1516)) (.bad r1715)))
theorem valid2286 : node2286.valid ![2,6,1,2,1,0,0,0] ![2,6,1,2,4,3,2,2]=true := by decide +kernel
def node2287 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1515))) (.branch 6 1 (.branch 7 1 .skip (.bad r1890)) (.bad r1714))) (.bad r1295)) (.bad r1889))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1889)) (.bad r1714)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1890)) (.bad r4233))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r3426))) (.branch 5 1 (.branch 7 1 .skip (.bad r2339)) (.bad r4314))) (.bad r3425))) (.bad r3332))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 4 4 .skip (.bad r2341))) (.bad r3209))) (.branch 4 3 (.branch 7 1 .skip (.bad r1891)) (.bad r4158))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 8 (.branch 4 4 .skip (.bad r1517)) (.bad r3333))) (.bad r1716)) (.bad r3208))) (.bad r1516)) (.bad r1715)) (.bad r4157))) (.bad r3207))
theorem valid2287 : node2287.valid ![2,7,1,2,1,0,0,0] ![2,9,1,2,4,3,2,2]=true := by decide +kernel
def node2288 : Tree := .branch 1 7 node2286 node2287
theorem valid2288 : node2288.valid ![2,6,1,2,1,0,0,0] ![2,9,1,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2286,valid2287⟩
def node2289 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1515))) (.branch 6 1 (.branch 7 1 .skip (.bad r2937)) (.bad r1714))) (.bad r1295)) (.bad r2936))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1889)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1294)) (.bad r1515))) (.bad r1890))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1890))) (.branch 7 1 (.branch 5 2 .skip (.bad r1714)) (.bad r4233))) (.bad r5055))) (.bad r4957)))
theorem valid2289 : node2289.valid ![3,6,1,2,1,0,0,0] ![3,8,1,2,1,2,2,2]=true := by decide +kernel
def node2290 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2936)) (.bad r1714)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1294)) (.bad r1515))) (.bad r2937))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1714))) (.bad r6225))) (.bad r6224))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2936)) (.bad r1714)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2937)) (.bad r7090))) .skip)) (.bad r6048)) .skip)
theorem valid2290 : node2290.valid ![4,6,1,2,1,0,0,0] ![5,8,1,2,1,2,2,2]=true := by decide +kernel
def node2291 : Tree := .branch 0 4 node2289 node2290
theorem valid2291 : node2291.valid ![3,6,1,2,1,0,0,0] ![5,8,1,2,1,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2289,valid2290⟩
def node2292 : Tree := (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r1517)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 4 .skip (.bad r4234))) (.bad r4958))) (.bad r4157))) (.branch 1 8 (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6051))) (.bad r6049)) .skip)) (.branch 4 3 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1716)) (.bad r4854))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r1675)) (.bad r4158)) (.bad r6050))) (.bad r2938)) (.bad r4853))) (.bad r1516)) (.bad r1715))
theorem valid2292 : node2292.valid ![3,6,1,2,2,0,0,0] ![5,8,1,2,4,2,2,2]=true := by decide +kernel
def node2293 : Tree := .branch 4 2 node2291 node2292
theorem valid2293 : node2293.valid ![3,6,1,2,1,0,0,0] ![5,8,1,2,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2291,valid2292⟩
def node2294 : Tree := (.bad r4852)
theorem valid2294 : node2294.valid ![3,6,1,2,1,3,0,0] ![5,8,1,2,4,3,2,2]=true := by decide +kernel
def node2295 : Tree := .branch 5 3 node2293 node2294
theorem valid2295 : node2295.valid ![3,6,1,2,1,0,0,0] ![5,8,1,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2293,valid2294⟩
def node2296 : Tree := .skip
theorem valid2296 : node2296.valid ![3,9,1,2,1,0,0,0] ![5,9,1,2,4,3,2,2]=true := by decide +kernel
def node2297 : Tree := .branch 1 9 node2295 node2296
theorem valid2297 : node2297.valid ![3,6,1,2,1,0,0,0] ![5,9,1,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2295,valid2296⟩
def node2298 : Tree := .branch 0 3 node2288 node2297
theorem valid2298 : node2298.valid ![2,6,1,2,1,0,0,0] ![5,9,1,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2288,valid2297⟩
def node2299 : Tree := (.bad r1514)
theorem valid2299 : node2299.valid ![2,6,1,2,1,0,3,0] ![5,9,1,2,4,3,3,2]=true := by decide +kernel
def node2300 : Tree := .branch 6 3 node2298 node2299
theorem valid2300 : node2300.valid ![2,6,1,2,1,0,0,0] ![5,9,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2298,valid2299⟩
def node2301 : Tree := .branch 4 1 node2285 node2300
theorem valid2301 : node2301.valid ![2,6,1,2,0,0,0,0] ![5,9,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2285,valid2300⟩
def node2302 : Tree := .skip
theorem valid2302 : node2302.valid ![2,10,1,2,0,0,0,0] ![5,10,1,2,4,3,3,2]=true := by decide +kernel
def node2303 : Tree := .branch 1 10 node2301 node2302
theorem valid2303 : node2303.valid ![2,6,1,2,0,0,0,0] ![5,10,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2301,valid2302⟩
def node2304 : Tree := .branch 0 2 node2278 node2303
theorem valid2304 : node2304.valid ![1,6,1,2,0,0,0,0] ![5,10,1,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2278,valid2303⟩
def node2305 : Tree := (.bad r3088)
theorem valid2305 : node2305.valid ![1,6,1,2,5,0,0,0] ![5,10,1,2,5,3,3,2]=true := by decide +kernel
def node2306 : Tree := .branch 4 5 node2304 node2305
theorem valid2306 : node2306.valid ![1,6,1,2,0,0,0,0] ![5,10,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2304,valid2305⟩
def node2307 : Tree := (.bad r1713)
theorem valid2307 : node2307.valid ![1,6,1,2,0,4,0,0] ![5,10,1,2,5,4,3,2]=true := by decide +kernel
def node2308 : Tree := .branch 5 4 node2306 node2307
theorem valid2308 : node2308.valid ![1,6,1,2,0,0,0,0] ![5,10,1,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2306,valid2307⟩
def node2309 : Tree := (.bad r1712)
theorem valid2309 : node2309.valid ![1,6,1,2,0,0,0,3] ![5,10,1,2,5,4,3,3]=true := by decide +kernel
def node2310 : Tree := .branch 7 3 node2308 node2309
theorem valid2310 : node2310.valid ![1,6,1,2,0,0,0,0] ![5,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2308,valid2309⟩
def node2311 : Tree := .branch 1 6 node2267 node2310
theorem valid2311 : node2311.valid ![1,5,1,2,0,0,0,0] ![5,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2267,valid2310⟩
def node2312 : Tree := .branch 0 1 node2248 node2311
theorem valid2312 : node2312.valid ![0,5,1,2,0,0,0,0] ![5,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2248,valid2311⟩
def node2313 : Tree := .branch 1 5 node2227 node2312
theorem valid2313 : node2313.valid ![0,4,1,2,0,0,0,0] ![5,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2227,valid2312⟩
def node2314 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1079)) (.bad r1301))) (.bad r132)) (.bad r1078))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r137))) (.bad r1303))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r256))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r882))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r255)) (.bad r1081))) (.bad r881))) (.bad r254)) (.bad r253)) (.bad r1302))) (.bad r251)))
theorem valid2314 : node2314.valid ![0,4,1,3,0,0,0,0] ![0,4,1,3,5,3,3,2]=true := by decide +kernel
def node2315 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r1079))) (.bad r1078))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r881)) (.bad r1081)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1303)) (.bad r2847))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r882)) (.bad r1080)) (.bad r2846))) (.bad r253)) (.bad r1302))) (.bad r251)) (.bad r2845)))
theorem valid2315 : node2315.valid ![1,4,1,3,0,0,0,0] ![1,4,1,3,4,3,3,2]=true := by decide +kernel
def node2316 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3918))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r3919))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1299))) (.bad r3918))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128)) (.bad r5613))) (.bad r250))) (.bad r126)) (.bad r3919))))
theorem valid2316 : node2316.valid ![2,4,1,3,0,0,0,0] ![5,4,1,3,0,3,3,2]=true := by decide +kernel
def node2317 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r1079))) (.bad r1078))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r881)) (.bad r1081)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1303)) (.bad r2847))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r882)) (.bad r1080)) (.bad r2846))) (.bad r253)) (.bad r1302)))
theorem valid2317 : node2317.valid ![2,4,1,3,1,0,0,0] ![2,4,1,3,4,2,2,2]=true := by decide +kernel
def node2318 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r252))) (.branch 6 1 (.branch 7 1 .skip (.bad r1079)) (.bad r1301))) (.bad r132)) (.bad r1078))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r1079))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1078)) (.bad r1301)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1079)) (.bad r6870)))) (.bad r5614))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r881)) (.bad r5615))) (.bad r1081))) (.branch 4 3 (.branch 5 1 .skip (.bad r1303)) (.bad r2847))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r882)) (.bad r5616))) (.bad r1080)) (.bad r2846))) (.bad r253)) (.bad r1302)))
theorem valid2318 : node2318.valid ![3,4,1,3,1,0,0,0] ![5,4,1,3,4,2,2,2]=true := by decide +kernel
def node2319 : Tree := .branch 0 3 node2317 node2318
theorem valid2319 : node2319.valid ![2,4,1,3,1,0,0,0] ![5,4,1,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2317,valid2318⟩
def node2320 : Tree := (.bad r251)
theorem valid2320 : node2320.valid ![2,4,1,3,1,0,3,0] ![5,4,1,3,4,2,3,2]=true := by decide +kernel
def node2321 : Tree := .branch 6 3 node2319 node2320
theorem valid2321 : node2321.valid ![2,4,1,3,1,0,0,0] ![5,4,1,3,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2319,valid2320⟩
def node2322 : Tree := (.bad r2845)
theorem valid2322 : node2322.valid ![2,4,1,3,1,3,0,0] ![5,4,1,3,4,3,3,2]=true := by decide +kernel
def node2323 : Tree := .branch 5 3 node2321 node2322
theorem valid2323 : node2323.valid ![2,4,1,3,1,0,0,0] ![5,4,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2321,valid2322⟩
def node2324 : Tree := .branch 4 1 node2316 node2323
theorem valid2324 : node2324.valid ![2,4,1,3,0,0,0,0] ![5,4,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2316,valid2323⟩
def node2325 : Tree := .branch 0 2 node2315 node2324
theorem valid2325 : node2325.valid ![1,4,1,3,0,0,0,0] ![5,4,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2315,valid2324⟩
def node2326 : Tree := (.bad r2768)
theorem valid2326 : node2326.valid ![1,4,1,3,5,0,0,0] ![5,4,1,3,5,3,3,2]=true := by decide +kernel
def node2327 : Tree := .branch 4 5 node2325 node2326
theorem valid2327 : node2327.valid ![1,4,1,3,0,0,0,0] ![5,4,1,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2325,valid2326⟩
def node2328 : Tree := .branch 0 1 node2314 node2327
theorem valid2328 : node2328.valid ![0,4,1,3,0,0,0,0] ![5,4,1,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2314,valid2327⟩
def node2329 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r1305))) (.bad r259)) (.bad r1304))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r262)) (.bad r884)) (.bad r1086))) (.bad r1085))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r263))) (.bad r885)) (.bad r1306))) (.bad r883)) (.bad r1084)))
theorem valid2329 : node2329.valid ![0,4,1,4,0,0,0,0] ![0,4,1,4,3,3,2,2]=true := by decide +kernel
def node2330 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r1309))) (.branch 4 2 (.branch 5 1 .skip (.bad r888)) (.bad r1089))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r1088))) (.bad r887))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r890)) (.bad r1311))) (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r272)) (.bad r891))) (.bad r1091))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r1275))) (.branch 3 8 (.branch 6 1 .skip (.bad r706)) (.bad r1093))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r1066)) (.bad r893)) (.bad r1274))) (.bad r1092)) (.bad r1312))) (.bad r1273)) (.bad r1090)) (.bad r1310))) (.bad r1087)) (.bad r1308))
theorem valid2330 : node2330.valid ![0,4,1,5,0,0,0,0] ![0,4,1,9,3,3,2,2]=true := by decide +kernel
def node2331 : Tree := .branch 3 5 node2329 node2330
theorem valid2331 : node2331.valid ![0,4,1,4,0,0,0,0] ![0,4,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2329,valid2330⟩
def node2332 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1305)) (.bad r2848))) (.bad r259)) (.bad r1304))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r1085))) (.branch 5 1 (.branch 4 3 .skip (.bad r885)) (.bad r2850))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r884))) (.bad r1086)) (.bad r1306))) (.bad r883)) (.bad r1084)) (.bad r2849)))
theorem valid2332 : node2332.valid ![1,4,1,4,0,0,0,0] ![1,4,1,4,3,3,2,2]=true := by decide +kernel
def node2333 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r147))) (.branch 5 2 (.branch 7 1 .skip (.bad r1083)) (.bad r2848))) (.bad r259)) (.bad r1304))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1085)) (.bad r2769)))) (.branch 5 1 (.branch 4 3 .skip (.bad r885)) (.bad r2850))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r884))) (.bad r1086)) (.bad r1306))) (.bad r883)) (.bad r1084)) (.bad r2849)))
theorem valid2333 : node2333.valid ![2,4,1,4,0,0,0,0] ![2,4,1,4,3,3,2,2]=true := by decide +kernel
def node2334 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5618))) (.bad r1305))) (.branch 5 2 (.branch 7 1 .skip (.bad r1083)) (.bad r2848))) (.bad r259)) (.bad r1304))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1085)) (.bad r2769)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r885)) (.bad r5621))) (.bad r2850))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r884)) (.bad r5619))) (.bad r1086)) (.bad r1306))) (.bad r883)) (.bad r1084)) (.bad r2849)))
theorem valid2334 : node2334.valid ![3,4,1,4,0,0,0,0] ![5,4,1,4,3,3,2,2]=true := by decide +kernel
def node2335 : Tree := .branch 0 3 node2333 node2334
theorem valid2335 : node2335.valid ![2,4,1,4,0,0,0,0] ![5,4,1,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2333,valid2334⟩
def node2336 : Tree := .branch 0 2 node2332 node2335
theorem valid2336 : node2336.valid ![1,4,1,4,0,0,0,0] ![5,4,1,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2332,valid2335⟩
def node2337 : Tree := (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r2851))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1089))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r2771))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r888)) (.bad r1088)) (.bad r1309))) (.bad r887)) (.bad r2770))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r890)) (.bad r1311))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r891)) (.bad r1091)) (.bad r2772))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r1275))) (.branch 3 8 (.branch 6 1 .skip (.bad r706)) (.bad r1093))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r1066)) (.bad r893)) (.bad r1274))) (.bad r1092)) (.bad r1312))) (.bad r1273)) (.bad r1090)) (.bad r1310)))
theorem valid2337 : node2337.valid ![1,4,1,5,0,0,0,0] ![1,4,1,9,3,2,2,1]=true := by decide +kernel
def node2338 : Tree := (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r2851))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1089))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r2771))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r888)) (.bad r1088)) (.bad r1309))) (.bad r887)) (.bad r2770))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r1092)) (.bad r3920)))) (.branch 3 7 (.branch 4 1 .skip (.bad r2773)) (.bad r1312))) (.branch 4 1 (.branch 7 1 (.branch 3 8 .skip (.bad r1275)) (.bad r890)) (.bad r1311))) (.branch 6 1 (.branch 7 1 (.branch 3 8 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r891)) (.bad r1274))) (.bad r1093)) (.bad r1091)) (.bad r2772))) (.bad r1273)) (.bad r1090)) (.bad r1310)))
theorem valid2338 : node2338.valid ![2,4,1,5,0,0,0,0] ![2,4,1,8,3,2,2,1]=true := by decide +kernel
def node2339 : Tree := (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1088))) (.branch 5 1 (.branch 6 1 .skip (.bad r2771)) (.bad r1309))) (.bad r887)) (.bad r2770))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2770)) (.bad r1309)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2771)) (.bad r5625))) (.branch 5 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r1309))) (.bad r6875))) (.bad r6874))) (.bad r5623))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r266)) (.bad r888)) (.bad r5624))) (.bad r1089)) (.bad r2851)))
theorem valid2339 : node2339.valid ![3,4,1,5,0,0,0,0] ![5,4,1,5,2,2,2,1]=true := by decide +kernel

end
end Profile61

import Profile61Boxes23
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
import Profile61Rows24
import Profile61Rows25
import Profile61Rows26
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows35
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
def node2160 : Tree := (.bad r3793)
theorem valid2160 : node2160.valid ![2,3,1,3,0,4,0,0] ![5,3,1,3,4,4,3,2]=true := by decide +kernel
def node2161 : Tree := .branch 5 4 node2159 node2160
theorem valid2161 : node2161.valid ![2,3,1,3,0,0,0,0] ![5,3,1,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2159,valid2160⟩
def node2162 : Tree := .branch 0 2 node2150 node2161
theorem valid2162 : node2162.valid ![1,3,1,3,0,0,0,0] ![5,3,1,3,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2150,valid2161⟩
def node2163 : Tree := (.bad r2768)
theorem valid2163 : node2163.valid ![1,3,1,3,5,0,0,0] ![5,3,1,3,5,4,3,2]=true := by decide +kernel
def node2164 : Tree := .branch 4 5 node2162 node2163
theorem valid2164 : node2164.valid ![1,3,1,3,0,0,0,0] ![5,3,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2162,valid2163⟩
def node2165 : Tree := .branch 0 1 node2149 node2164
theorem valid2165 : node2165.valid ![0,3,1,3,0,0,0,0] ![5,3,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2149,valid2164⟩
def node2166 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r1083))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r1086))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r884))) (.bad r262)) (.bad r1085))) (.bad r883)) (.bad r1084)))
theorem valid2166 : node2166.valid ![0,3,1,4,0,0,0,0] ![0,3,1,4,4,3,2,2]=true := by decide +kernel
def node2167 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r703)))) (.branch 4 2 (.branch 5 1 .skip (.bad r888)) (.bad r1089))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r1088))) (.bad r166)) (.bad r887)))
theorem valid2167 : node2167.valid ![0,3,1,5,0,0,0,0] ![0,3,1,5,3,2,2,2]=true := by decide +kernel
def node2168 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 7 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.bad r1091))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r273))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r705))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r180)) (.bad r272)) (.bad r891))) (.bad r704))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 7 1 .skip (.bad r282))) (.branch 7 1 (.branch 3 9 .skip (.bad r283)) (.bad r185))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r706)) (.bad r1093))) (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 3 9 (.branch 5 1 .skip (.bad r281)) (.bad r1066))) (.bad r707)) (.bad r893))) (.bad r892)) (.bad r1092))) (.bad r270)) (.bad r1090))
theorem valid2168 : node2168.valid ![0,3,1,6,0,0,0,0] ![0,3,1,9,3,2,2,2]=true := by decide +kernel
def node2169 : Tree := .branch 3 6 node2167 node2168
theorem valid2169 : node2169.valid ![0,3,1,5,0,0,0,0] ![0,3,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2167,valid2168⟩
def node2170 : Tree := (.bad r889)
theorem valid2170 : node2170.valid ![0,3,1,5,4,0,0,0] ![0,3,1,9,4,2,2,2]=true := by decide +kernel
def node2171 : Tree := .branch 4 4 node2169 node2170
theorem valid2171 : node2171.valid ![0,3,1,5,0,0,0,0] ![0,3,1,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2169,valid2170⟩
def node2172 : Tree := (.bad r1087)
theorem valid2172 : node2172.valid ![0,3,1,5,0,3,0,0] ![0,3,1,9,4,3,2,2]=true := by decide +kernel
def node2173 : Tree := .branch 5 3 node2171 node2172
theorem valid2173 : node2173.valid ![0,3,1,5,0,0,0,0] ![0,3,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2171,valid2172⟩
def node2174 : Tree := .branch 3 5 node2166 node2173
theorem valid2174 : node2174.valid ![0,3,1,4,0,0,0,0] ![0,3,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2166,valid2173⟩
def node2175 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r1083))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r1086))) (.branch 4 3 (.branch 7 1 .skip (.bad r263)) (.bad r2769))) (.bad r262)) (.bad r1085))) (.bad r883)) (.bad r1084)))
theorem valid2175 : node2175.valid ![1,3,1,4,0,0,0,0] ![1,3,1,4,4,3,2,2]=true := by decide +kernel
def node2176 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r3798))) (.bad r259)) (.bad r3797))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3798))) (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r1083))) (.bad r259)) (.bad r3797))))
theorem valid2176 : node2176.valid ![2,3,1,4,0,0,0,0] ![5,3,1,4,0,3,2,2]=true := by decide +kernel
def node2177 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r3799))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r885))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r1086))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r263)) (.bad r884)) (.bad r2769))) (.bad r262)) (.bad r1085))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r3799))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r5418))) (.bad r885))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r1086))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r263)) (.bad r884)) (.bad r2769))) (.bad r262)) (.bad r1085)))) (.bad r883)) (.bad r1084))
theorem valid2177 : node2177.valid ![2,3,1,4,1,0,0,0] ![5,3,1,4,4,3,2,2]=true := by decide +kernel
def node2178 : Tree := .branch 4 1 node2176 node2177
theorem valid2178 : node2178.valid ![2,3,1,4,0,0,0,0] ![5,3,1,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2176,valid2177⟩
def node2179 : Tree := .branch 0 2 node2175 node2178
theorem valid2179 : node2179.valid ![1,3,1,4,0,0,0,0] ![5,3,1,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2175,valid2178⟩
def node2180 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r2771))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r703)) (.bad r888)) (.bad r1088))) (.bad r166)) (.bad r887)) (.bad r2770)))
theorem valid2180 : node2180.valid ![1,3,1,5,0,0,0,0] ![1,3,1,5,3,2,2,2]=true := by decide +kernel
def node2181 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r704)) (.bad r891)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1091)) (.bad r2773))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r705)) (.bad r890)) (.bad r2772))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r894))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r2706))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r706)) (.bad r1093))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r1066)) (.bad r707)) (.bad r893)) (.bad r2705))) (.bad r892)) (.bad r1092))) (.bad r2704)) (.bad r270)) (.bad r1090))
theorem valid2181 : node2181.valid ![1,3,1,6,0,0,0,0] ![1,3,1,9,3,2,2,2]=true := by decide +kernel
def node2182 : Tree := .branch 3 6 node2180 node2181
theorem valid2182 : node2182.valid ![1,3,1,5,0,0,0,0] ![1,3,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2180,valid2181⟩
def node2183 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r2771))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r703)) (.bad r888)) (.bad r1088))) (.bad r887)) (.bad r2770))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164)) (.bad r5419))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1089))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r2771))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r703)) (.bad r5420))) (.bad r888)) (.bad r1088))) (.bad r887)) (.bad r2770))))
theorem valid2183 : node2183.valid ![2,3,1,5,0,0,0,0] ![5,3,1,5,3,2,2,1]=true := by decide +kernel
def node2184 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r704)) (.bad r891)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1091)) (.bad r2773))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r705)) (.bad r890)) (.bad r2772))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r894))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r2706))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r706)) (.bad r1093))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r1066)) (.bad r707)) (.bad r893)) (.bad r2705))) (.bad r892)) (.bad r1092)))
theorem valid2184 : node2184.valid ![2,3,1,6,0,0,0,0] ![2,3,1,9,2,2,1,1]=true := by decide +kernel
def node2185 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r704)) (.bad r5422))) (.bad r891))) (.branch 4 1 (.branch 5 1 .skip (.bad r1091)) (.bad r2773))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r705)) (.bad r5423))) (.bad r890)) (.bad r2772))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 3 9 .skip (.bad r5427))) (.branch 0 4 (.branch 3 8 .skip (.bad r894)) (.bad r5425))) (.branch 0 4 (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r2706)) (.bad r5426))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r706)) (.bad r1093))) (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r707)) (.bad r893)) (.bad r2705)) (.bad r4628))) (.bad r892)) (.bad r1092)))
theorem valid2185 : node2185.valid ![3,3,1,6,0,0,0,0] ![5,3,1,9,2,2,1,1]=true := by decide +kernel
def node2186 : Tree := .branch 0 3 node2184 node2185
theorem valid2186 : node2186.valid ![2,3,1,6,0,0,0,0] ![5,3,1,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2184,valid2185⟩
def node2187 : Tree := (.bad r2704)
theorem valid2187 : node2187.valid ![2,3,1,6,3,0,0,0] ![5,3,1,9,3,2,1,1]=true := by decide +kernel
def node2188 : Tree := .branch 4 3 node2186 node2187
theorem valid2188 : node2188.valid ![2,3,1,6,0,0,0,0] ![5,3,1,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2186,valid2187⟩
def node2189 : Tree := (.bad r1090)
theorem valid2189 : node2189.valid ![2,3,1,6,0,0,2,0] ![5,3,1,9,3,2,2,1]=true := by decide +kernel
def node2190 : Tree := .branch 6 2 node2188 node2189
theorem valid2190 : node2190.valid ![2,3,1,6,0,0,0,0] ![5,3,1,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2188,valid2189⟩
def node2191 : Tree := .branch 3 6 node2183 node2190
theorem valid2191 : node2191.valid ![2,3,1,5,0,0,0,0] ![5,3,1,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2183,valid2190⟩
def node2192 : Tree := (.bad r3800)
theorem valid2192 : node2192.valid ![2,3,1,5,0,0,0,2] ![5,3,1,9,3,2,2,2]=true := by decide +kernel
def node2193 : Tree := .branch 7 2 node2191 node2192
theorem valid2193 : node2193.valid ![2,3,1,5,0,0,0,0] ![5,3,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2191,valid2192⟩
def node2194 : Tree := .branch 0 2 node2182 node2193
theorem valid2194 : node2194.valid ![1,3,1,5,0,0,0,0] ![5,3,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2182,valid2193⟩
def node2195 : Tree := (.bad r889)
theorem valid2195 : node2195.valid ![1,3,1,5,4,0,0,0] ![5,3,1,9,4,2,2,2]=true := by decide +kernel
def node2196 : Tree := .branch 4 4 node2194 node2195
theorem valid2196 : node2196.valid ![1,3,1,5,0,0,0,0] ![5,3,1,9,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2194,valid2195⟩
def node2197 : Tree := (.bad r1087)
theorem valid2197 : node2197.valid ![1,3,1,5,0,3,0,0] ![5,3,1,9,4,3,2,2]=true := by decide +kernel
def node2198 : Tree := .branch 5 3 node2196 node2197
theorem valid2198 : node2198.valid ![1,3,1,5,0,0,0,0] ![5,3,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2196,valid2197⟩
def node2199 : Tree := .branch 3 5 node2179 node2198
theorem valid2199 : node2199.valid ![1,3,1,4,0,0,0,0] ![5,3,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2179,valid2198⟩
def node2200 : Tree := .branch 0 1 node2174 node2199
theorem valid2200 : node2200.valid ![0,3,1,4,0,0,0,0] ![5,3,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2174,valid2199⟩
def node2201 : Tree := (.bad r702)
theorem valid2201 : node2201.valid ![0,3,1,4,5,0,0,0] ![5,3,1,9,5,3,2,2]=true := by decide +kernel
def node2202 : Tree := .branch 4 5 node2200 node2201
theorem valid2202 : node2202.valid ![0,3,1,4,0,0,0,0] ![5,3,1,9,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2200,valid2201⟩
def node2203 : Tree := (.bad r260)
theorem valid2203 : node2203.valid ![0,3,1,4,0,4,0,0] ![5,3,1,9,5,4,2,2]=true := by decide +kernel
def node2204 : Tree := .branch 5 4 node2202 node2203
theorem valid2204 : node2204.valid ![0,3,1,4,0,0,0,0] ![5,3,1,9,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2202,valid2203⟩
def node2205 : Tree := (.bad r1082)
theorem valid2205 : node2205.valid ![0,3,1,4,0,0,3,0] ![5,3,1,9,5,4,3,2]=true := by decide +kernel
def node2206 : Tree := .branch 6 3 node2204 node2205
theorem valid2206 : node2206.valid ![0,3,1,4,0,0,0,0] ![5,3,1,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2204,valid2205⟩
def node2207 : Tree := .branch 3 4 node2165 node2206
theorem valid2207 : node2207.valid ![0,3,1,3,0,0,0,0] ![5,3,1,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2165,valid2206⟩
def node2208 : Tree := (.bad r248)
theorem valid2208 : node2208.valid ![0,3,1,3,0,0,0,3] ![5,3,1,9,5,4,3,3]=true := by decide +kernel
def node2209 : Tree := .branch 7 3 node2207 node2208
theorem valid2209 : node2209.valid ![0,3,1,3,0,0,0,0] ![5,3,1,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2207,valid2208⟩
def node2210 : Tree := .branch 3 3 node2148 node2209
theorem valid2210 : node2210.valid ![0,3,1,2,0,0,0,0] ![5,3,1,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2148,valid2209⟩
def node2211 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r1293))) (.bad r239))) (.bad r100)) (.bad r1292)))
theorem valid2211 : node2211.valid ![0,4,1,2,0,0,0,0] ![0,4,1,2,0,4,3,3]=true := by decide +kernel
def node2212 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1294))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r1295))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r880)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1075)) (.bad r1298))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r1297))) (.bad r115)) (.bad r1074))) (.bad r111)) (.bad r1296))) (.bad r1072)) (.bad r105))
theorem valid2212 : node2212.valid ![0,4,1,2,1,0,0,0] ![0,4,1,2,5,4,3,3]=true := by decide +kernel
def node2213 : Tree := .branch 4 1 node2211 node2212
theorem valid2213 : node2213.valid ![0,4,1,2,0,0,0,0] ![0,4,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2211,valid2212⟩
def node2214 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r1293))) (.bad r239))) (.bad r100)) (.bad r1292))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r3914))) (.bad r239)) (.bad r3913))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r3914))) (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r1293))) (.bad r239)) (.bad r3913)))) (.bad r100)) (.bad r1292))))
theorem valid2214 : node2214.valid ![1,4,1,2,0,0,0,0] ![5,4,1,2,0,4,3,3]=true := by decide +kernel
def node2215 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1294))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r1295))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r2844))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r880)) (.bad r1075)) (.bad r1297))) (.bad r115)) (.bad r1074)) (.bad r2843))) (.bad r111)) (.bad r1296)))
theorem valid2215 : node2215.valid ![1,4,1,2,1,0,0,0] ![1,4,1,2,5,3,3,2]=true := by decide +kernel
def node2216 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1294))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r3916))) (.bad r1295))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r3916))) (.bad r1295))))
theorem valid2216 : node2216.valid ![2,4,1,2,1,0,0,0] ![5,4,1,2,1,3,2,2]=true := by decide +kernel
def node2217 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r2844))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r880)) (.bad r1075)) (.bad r1297))) (.bad r1074)) (.bad r2843))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113)) (.bad r5609))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1298))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r2844))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r880)) (.bad r5610))) (.bad r1075)) (.bad r1297))) (.bad r1074)) (.bad r2843)))) (.bad r1296)) (.bad r3917))
theorem valid2217 : node2217.valid ![2,4,1,2,2,0,0,0] ![5,4,1,2,5,3,2,2]=true := by decide +kernel
def node2218 : Tree := .branch 4 2 node2216 node2217
theorem valid2218 : node2218.valid ![2,4,1,2,1,0,0,0] ![5,4,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2216,valid2217⟩
def node2219 : Tree := (.bad r3915)
theorem valid2219 : node2219.valid ![2,4,1,2,1,0,3,0] ![5,4,1,2,5,3,3,2]=true := by decide +kernel
def node2220 : Tree := .branch 6 3 node2218 node2219
theorem valid2220 : node2220.valid ![2,4,1,2,1,0,0,0] ![5,4,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2218,valid2219⟩
def node2221 : Tree := .branch 0 2 node2215 node2220
theorem valid2221 : node2221.valid ![1,4,1,2,1,0,0,0] ![5,4,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2215,valid2220⟩
def node2222 : Tree := (.bad r1072)
theorem valid2222 : node2222.valid ![1,4,1,2,1,4,0,0] ![5,4,1,2,5,4,3,2]=true := by decide +kernel
def node2223 : Tree := .branch 5 4 node2221 node2222
theorem valid2223 : node2223.valid ![1,4,1,2,1,0,0,0] ![5,4,1,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2221,valid2222⟩
def node2224 : Tree := (.bad r105)
theorem valid2224 : node2224.valid ![1,4,1,2,1,0,0,3] ![5,4,1,2,5,4,3,3]=true := by decide +kernel
def node2225 : Tree := .branch 7 3 node2223 node2224
theorem valid2225 : node2225.valid ![1,4,1,2,1,0,0,0] ![5,4,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2223,valid2224⟩
def node2226 : Tree := .branch 4 1 node2214 node2225
theorem valid2226 : node2226.valid ![1,4,1,2,0,0,0,0] ![5,4,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2214,valid2225⟩
def node2227 : Tree := .branch 0 1 node2213 node2226
theorem valid2227 : node2227.valid ![0,4,1,2,0,0,0,0] ![5,4,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2213,valid2226⟩
def node2228 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r1513))) (.bad r239)) (.bad r1512))) (.bad r100)) (.bad r1292)))
theorem valid2228 : node2228.valid ![0,5,1,2,0,0,0,0] ![0,5,1,2,0,4,3,3]=true := by decide +kernel
def node2229 : Tree := (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1294))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1515))) (.bad r1295))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1517))) (.branch 4 4 (.branch 5 1 .skip (.bad r1075)) (.bad r1298))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r1297))) (.bad r1074))) (.bad r1296)) (.bad r1516))) (.bad r1072)) (.bad r105)) (.bad r1514))
theorem valid2229 : node2229.valid ![0,5,1,2,1,0,0,0] ![0,5,1,2,5,4,3,3]=true := by decide +kernel
def node2230 : Tree := .branch 4 1 node2228 node2229
theorem valid2230 : node2230.valid ![0,5,1,2,0,0,0,0] ![0,5,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2228,valid2229⟩
def node2231 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r1293)) (.bad r1513))) (.bad r1512))) (.bad r1292)))
theorem valid2231 : node2231.valid ![0,6,1,2,0,0,0,0] ![0,6,1,2,0,3,3,2]=true := by decide +kernel
def node2232 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1927))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1512)) (.bad r1888)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r1293))) (.bad r1513))) (.bad r1292)) (.bad r1928))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 1 9 .skip (.bad r2334))) (.bad r1927))) (.bad r2076))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2336))) (.branch 6 2 (.branch 1 10 .skip (.bad r2513)) (.bad r1512))) (.bad r1888))) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2335))) (.branch 1 9 (.branch 6 1 .skip (.bad r1293)) (.bad r2337))) (.bad r238)) (.bad r1513))) (.bad r1292)) (.bad r1928))))
theorem valid2232 : node2232.valid ![0,7,1,2,0,0,0,0] ![0,10,1,2,0,3,3,2]=true := by decide +kernel
def node2233 : Tree := .branch 1 7 node2231 node2232
theorem valid2233 : node2233.valid ![0,6,1,2,0,0,0,0] ![0,10,1,2,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2231,valid2232⟩
def node2234 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1714))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1515))) (.bad r1295))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1073))) (.bad r1716))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1298))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r1675))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1075)) (.bad r1297)) (.bad r1517))) (.bad r1674))) (.bad r1296)) (.bad r1516)) (.bad r1715)))
theorem valid2234 : node2234.valid ![0,6,1,2,1,0,0,0] ![0,6,1,2,5,3,2,2]=true := by decide +kernel
def node2235 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1890))) (.branch 5 2 (.branch 7 1 .skip (.bad r1515)) (.bad r1714))) (.bad r1295)) (.bad r1889))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r1517)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1298)) (.bad r1716))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1073)) (.bad r1297))) (.bad r1675)) (.bad r1891))) (.bad r1296)) (.bad r1516)) (.bad r1715)))
theorem valid2235 : node2235.valid ![0,7,1,2,1,0,0,0] ![0,7,1,2,4,3,2,2]=true := by decide +kernel
def node2236 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r1294)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1515))) (.branch 6 1 (.branch 7 1 .skip (.bad r1890)) (.bad r1714))) (.bad r1295)) (.bad r1889))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1889)) (.bad r1714)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1890)) (.bad r2339))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2516))) (.branch 5 1 (.branch 7 1 .skip (.bad r2339)) (.bad r2517))) (.bad r2515))) (.bad r2338))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r2341))) (.bad r2114))) (.branch 4 3 (.branch 7 1 .skip (.bad r1891)) (.bad r2115))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1517)) (.bad r2340))) (.bad r1716)) (.bad r2112))) (.bad r1516)) (.bad r1715)) (.bad r2113))) (.bad r2111))
theorem valid2236 : node2236.valid ![0,8,1,2,1,0,0,0] ![0,10,1,2,4,3,2,2]=true := by decide +kernel
def node2237 : Tree := .branch 1 8 node2235 node2236
theorem valid2237 : node2237.valid ![0,7,1,2,1,0,0,0] ![0,10,1,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2235,valid2236⟩
def node2238 : Tree := (.bad r1929)
theorem valid2238 : node2238.valid ![0,7,1,2,5,0,0,0] ![0,10,1,2,5,3,2,2]=true := by decide +kernel
def node2239 : Tree := .branch 4 5 node2237 node2238
theorem valid2239 : node2239.valid ![0,7,1,2,1,0,0,0] ![0,10,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2237,valid2238⟩
def node2240 : Tree := .branch 1 7 node2234 node2239
theorem valid2240 : node2240.valid ![0,6,1,2,1,0,0,0] ![0,10,1,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2234,valid2239⟩
def node2241 : Tree := (.bad r1514)
theorem valid2241 : node2241.valid ![0,6,1,2,1,0,3,0] ![0,10,1,2,5,3,3,2]=true := by decide +kernel
def node2242 : Tree := .branch 6 3 node2240 node2241
theorem valid2242 : node2242.valid ![0,6,1,2,1,0,0,0] ![0,10,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2240,valid2241⟩
def node2243 : Tree := .branch 4 1 node2233 node2242
theorem valid2243 : node2243.valid ![0,6,1,2,0,0,0,0] ![0,10,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2233,valid2242⟩
def node2244 : Tree := (.bad r1713)
theorem valid2244 : node2244.valid ![0,6,1,2,0,4,0,0] ![0,10,1,2,5,4,3,2]=true := by decide +kernel
def node2245 : Tree := .branch 5 4 node2243 node2244
theorem valid2245 : node2245.valid ![0,6,1,2,0,0,0,0] ![0,10,1,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2243,valid2244⟩
def node2246 : Tree := (.bad r1712)
theorem valid2246 : node2246.valid ![0,6,1,2,0,0,0,3] ![0,10,1,2,5,4,3,3]=true := by decide +kernel
def node2247 : Tree := .branch 7 3 node2245 node2246
theorem valid2247 : node2247.valid ![0,6,1,2,0,0,0,0] ![0,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2245,valid2246⟩
def node2248 : Tree := .branch 1 6 node2230 node2247
theorem valid2248 : node2248.valid ![0,5,1,2,0,0,0,0] ![0,10,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2230,valid2247⟩
def node2249 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1513)) (.bad r2935))) (.bad r239)) (.bad r1512))) (.bad r100)) (.bad r1292))) (.branch 7 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 5 3 (.branch 7 1 .skip (.bad r1293)) (.bad r2935))) (.bad r239)) (.bad r1512))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r5823))) (.bad r1513))) (.branch 5 3 (.branch 7 1 .skip (.bad r1293)) (.bad r2935))) (.bad r239)) (.bad r1512)))) (.bad r1292))) (.bad r4034)))
theorem valid2249 : node2249.valid ![1,5,1,2,0,0,0,0] ![5,5,1,2,0,4,3,3]=true := by decide +kernel

end
end Profile61

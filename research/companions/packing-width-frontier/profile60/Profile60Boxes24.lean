import Profile60Boxes23
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows14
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
def node2160 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r527))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r406)))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r1534))) (.bad r528))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r405))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r406)))) (.branch 5 1 (.branch 4 3 .skip (.bad r247)) (.bad r1534))) (.bad r528))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r246)) (.bad r3050))) (.bad r406))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r247)) (.bad r3051))) (.bad r1534))) (.bad r528)))))
theorem valid2160 : node2160.valid ![1,2,5,2,0,0,0] ![5,2,5,2,3,2,2]=true := by decide +kernel
def node2161 : Tree := (.branch 3 4 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r407))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r248)) (.bad r251))) (.bad r408))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r224))) (.branch 4 1 (.branch 6 1 .skip (.bad r409)) (.bad r530))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 6 .skip (.bad r520))) (.branch 3 6 (.branch 5 1 .skip (.bad r258)) (.bad r410))) (.bad r519)) (.bad r531))) (.bad r1494)))
theorem valid2161 : node2161.valid ![1,2,5,3,0,0,0] ![1,2,5,7,2,2,1]=true := by decide +kernel
def node2162 : Tree := (.branch 3 7 (.branch 0 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r1493)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r248)) (.bad r251))) (.bad r408))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r519)) (.bad r410)))) (.branch 3 5 (.branch 4 1 .skip (.bad r1495)) (.bad r531))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r520)) (.bad r409)) (.bad r530))) (.bad r1494))) (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r1493)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r248)) (.bad r251)) (.bad r3053))) (.bad r408))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 6 (.branch 3 5 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r2975))) (.branch 4 2 (.branch 0 5 .skip (.bad r3731)) (.bad r519))) (.bad r410))) (.branch 3 5 (.branch 4 1 .skip (.bad r1495)) (.bad r531))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r520)) (.bad r2976))) (.bad r409)) (.bad r530))) (.bad r1494)))) (.bad r2131))
theorem valid2162 : node2162.valid ![2,2,5,3,0,0,0] ![5,2,5,7,2,2,1]=true := by decide +kernel
def node2163 : Tree := .branch 0 2 node2161 node2162
theorem valid2163 : node2163.valid ![1,2,5,3,0,0,0] ![5,2,5,7,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2161,valid2162⟩
def node2164 : Tree := (.bad r529)
theorem valid2164 : node2164.valid ![1,2,5,3,3,0,0] ![5,2,5,7,3,2,1]=true := by decide +kernel
def node2165 : Tree := .branch 4 3 node2163 node2164
theorem valid2165 : node2165.valid ![1,2,5,3,0,0,0] ![5,2,5,7,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2163,valid2164⟩
def node2166 : Tree := (.bad r1535)
theorem valid2166 : node2166.valid ![1,2,5,3,0,0,2] ![5,2,5,7,3,2,2]=true := by decide +kernel
def node2167 : Tree := .branch 6 2 node2165 node2166
theorem valid2167 : node2167.valid ![1,2,5,3,0,0,0] ![5,2,5,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2165,valid2166⟩
def node2168 : Tree := .branch 3 3 node2160 node2167
theorem valid2168 : node2168.valid ![1,2,5,2,0,0,0] ![5,2,5,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2160,valid2167⟩
def node2169 : Tree := (.bad r1492)
theorem valid2169 : node2169.valid ![1,2,5,2,4,0,0] ![5,2,5,7,4,2,2]=true := by decide +kernel
def node2170 : Tree := .branch 4 4 node2168 node2169
theorem valid2170 : node2170.valid ![1,2,5,2,0,0,0] ![5,2,5,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2168,valid2169⟩
def node2171 : Tree := (.bad r1533)
theorem valid2171 : node2171.valid ![1,2,5,2,0,3,0] ![5,2,5,7,4,3,2]=true := by decide +kernel
def node2172 : Tree := .branch 5 3 node2170 node2171
theorem valid2172 : node2172.valid ![1,2,5,2,0,0,0] ![5,2,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2170,valid2171⟩
def node2173 : Tree := .branch 0 1 node2159 node2172
theorem valid2173 : node2173.valid ![0,2,5,2,0,0,0] ![5,2,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2159,valid2172⟩
def node2174 : Tree := (.bad r243)
theorem valid2174 : node2174.valid ![0,2,5,2,0,0,3] ![5,2,5,7,4,3,3]=true := by decide +kernel
def node2175 : Tree := .branch 6 3 node2173 node2174
theorem valid2175 : node2175.valid ![0,2,5,2,0,0,0] ![5,2,5,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2173,valid2174⟩
def node2176 : Tree := .branch 3 2 node2158 node2175
theorem valid2176 : node2176.valid ![0,2,5,1,0,0,0] ![5,2,5,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2158,valid2175⟩
def node2177 : Tree := (.bad r404)
theorem valid2177 : node2177.valid ![0,2,5,1,5,0,0] ![5,2,5,7,5,3,3]=true := by decide +kernel
def node2178 : Tree := .branch 4 5 node2176 node2177
theorem valid2178 : node2178.valid ![0,2,5,1,0,0,0] ![5,2,5,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2176,valid2177⟩
def node2179 : Tree := (.bad r401)
theorem valid2179 : node2179.valid ![0,2,5,1,0,4,0] ![5,2,5,7,5,4,3]=true := by decide +kernel
def node2180 : Tree := .branch 5 4 node2178 node2179
theorem valid2180 : node2180.valid ![0,2,5,1,0,0,0] ![5,2,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2178,valid2179⟩
def node2181 : Tree := .branch 3 1 node2155 node2180
theorem valid2181 : node2181.valid ![0,2,5,0,0,0,0] ![5,2,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2155,valid2180⟩
def node2182 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r521))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r235)) (.bad r400)) (.bad r524))) (.bad r523))) (.bad r399))) (.bad r233)) (.bad r522)))
theorem valid2182 : node2182.valid ![0,3,5,0,0,0,0] ![0,3,5,0,4,4,3]=true := by decide +kernel
def node2183 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r232))) (.bad r521))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1576))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r523))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r400))) (.bad r524))) (.bad r399)) (.bad r1577))) (.bad r522)))
theorem valid2183 : node2183.valid ![1,3,5,0,0,0,0] ![1,3,5,0,4,3,3]=true := by decide +kernel
def node2184 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r521))) (.bad r638)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1576))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r523)) (.bad r1530)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r400))) (.bad r524))) (.bad r399)) (.bad r1577))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3151))) (.bad r1576))) (.bad r639))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r523)) (.bad r1530)))) (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r234)) (.bad r400)) (.bad r3152))) (.bad r524))) (.bad r399)) (.bad r1577)))) (.bad r522)))
theorem valid2184 : node2184.valid ![2,3,5,0,0,0,0] ![5,3,5,0,4,3,3]=true := by decide +kernel
def node2185 : Tree := .branch 0 2 node2183 node2184
theorem valid2185 : node2185.valid ![1,3,5,0,0,0,0] ![5,3,5,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2183,valid2184⟩
def node2186 : Tree := (.bad r1575)
theorem valid2186 : node2186.valid ![1,3,5,0,0,4,0] ![5,3,5,0,4,4,3]=true := by decide +kernel
def node2187 : Tree := .branch 5 4 node2185 node2186
theorem valid2187 : node2187.valid ![1,3,5,0,0,0,0] ![5,3,5,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2185,valid2186⟩
def node2188 : Tree := .branch 0 1 node2182 node2187
theorem valid2188 : node2188.valid ![0,3,5,0,0,0,0] ![5,3,5,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2182,valid2187⟩
def node2189 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r642))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r526))) (.bad r403))) (.bad r525)))
theorem valid2189 : node2189.valid ![0,3,5,1,0,0,0] ![0,3,5,1,4,3,2]=true := by decide +kernel
def node2190 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r241))) (.branch 4 3 (.branch 6 1 .skip (.bad r526)) (.bad r642))) (.bad r403)) (.bad r1531))) (.bad r525)))
theorem valid2190 : node2190.valid ![1,3,5,1,0,0,0] ![1,3,5,1,4,3,2]=true := by decide +kernel
def node2191 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r238)) (.bad r3155))) (.bad r1578)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1532))) (.branch 4 3 (.branch 6 1 .skip (.bad r526)) (.bad r642))) (.bad r403)) (.bad r1531))) (.branch 4 4 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r526))) (.branch 5 1 (.branch 6 1 .skip (.bad r1532)) (.bad r642))) (.bad r403)) (.bad r1531))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1531)) (.bad r642)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1532)) (.bad r3158))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r642))) (.bad r3892))) (.bad r3891))) (.bad r3157))) (.bad r2645))) (.bad r525)))
theorem valid2191 : node2191.valid ![2,3,5,1,0,0,0] ![5,3,5,1,4,3,2]=true := by decide +kernel
def node2192 : Tree := .branch 0 2 node2190 node2191
theorem valid2192 : node2192.valid ![1,3,5,1,0,0,0] ![5,3,5,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2190,valid2191⟩
def node2193 : Tree := .branch 0 1 node2189 node2192
theorem valid2193 : node2193.valid ![0,3,5,1,0,0,0] ![5,3,5,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2189,valid2192⟩
def node2194 : Tree := (.branch 3 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r405))) (.bad r527))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r406))) (.bad r644))) (.bad r528)) (.bad r643))) (.branch 4 3 (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r645))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r251))) (.branch 5 1 (.branch 6 1 .skip (.bad r408)) (.bad r635))) (.bad r250)) (.bad r407))) (.branch 5 2 (.branch 6 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r637))) (.branch 4 1 (.branch 6 1 .skip (.bad r409)) (.bad r530))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 3 6 .skip (.branch 5 1 (.branch 3 7 .skip (.row 2)) (.bad r520))) (.branch 3 6 (.branch 5 1 .skip (.bad r258)) (.bad r410))) (.bad r519)) (.bad r531))) (.bad r253)) (.bad r636))) (.bad r249)) (.bad r529)))
theorem valid2194 : node2194.valid ![0,3,5,2,0,0,0] ![0,3,5,7,3,3,2]=true := by decide +kernel
def node2195 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r406))) (.bad r644))) (.bad r528)) (.bad r643))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r408)) (.bad r645))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r519)) (.bad r410)))) (.branch 3 5 (.branch 4 1 .skip (.bad r637)) (.bad r531))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r520)) (.bad r409)) (.bad r530))) (.bad r636))) (.bad r529)) (.bad r1535)))
theorem valid2195 : node2195.valid ![1,3,5,2,0,0,0] ![1,3,5,6,3,2,2]=true := by decide +kernel
def node2196 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r247))) (.branch 6 1 (.branch 4 3 .skip (.bad r406)) (.bad r1534))) (.bad r528)) (.bad r643))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3160))) (.bad r644))) (.branch 4 2 (.branch 6 1 .skip (.bad r1534)) (.bad r2646))) (.bad r528)) (.bad r643))))
theorem valid2196 : node2196.valid ![2,3,5,2,0,0,0] ![5,3,5,2,3,2,2]=true := by decide +kernel
def node2197 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r408)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r409)) (.bad r2183))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r530)) (.bad r2184))) (.bad r636)) (.bad r2182))) (.branch 5 2 (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r2648))) (.branch 6 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r635)) (.bad r3161))) (.bad r645))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 0 4 .skip (.bad r3056))) (.branch 0 4 (.branch 3 5 .skip (.bad r531)) (.bad r3163))) (.branch 0 4 (.branch 3 5 (.branch 6 1 .skip (.bad r409)) (.bad r2183)) (.bad r3164))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r530)) (.bad r2184))) (.bad r2182))) (.bad r2647))) (.bad r529)) (.bad r1535))
theorem valid2197 : node2197.valid ![2,3,5,3,0,0,0] ![5,3,5,6,3,2,2]=true := by decide +kernel
def node2198 : Tree := .branch 3 3 node2196 node2197
theorem valid2198 : node2198.valid ![2,3,5,2,0,0,0] ![5,3,5,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2196,valid2197⟩
def node2199 : Tree := .branch 0 2 node2195 node2198
theorem valid2199 : node2199.valid ![1,3,5,2,0,0,0] ![5,3,5,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2195,valid2198⟩
def node2200 : Tree := (.bad r1579)
theorem valid2200 : node2200.valid ![1,3,5,7,0,0,0] ![5,3,5,7,3,2,2]=true := by decide +kernel
def node2201 : Tree := .branch 3 7 node2199 node2200
theorem valid2201 : node2201.valid ![1,3,5,2,0,0,0] ![5,3,5,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2199,valid2200⟩
def node2202 : Tree := (.bad r1533)
theorem valid2202 : node2202.valid ![1,3,5,2,0,3,0] ![5,3,5,7,3,3,2]=true := by decide +kernel
def node2203 : Tree := .branch 5 3 node2201 node2202
theorem valid2203 : node2203.valid ![1,3,5,2,0,0,0] ![5,3,5,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2201,valid2202⟩
def node2204 : Tree := .branch 0 1 node2194 node2203
theorem valid2204 : node2204.valid ![0,3,5,2,0,0,0] ![5,3,5,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2194,valid2203⟩
def node2205 : Tree := (.bad r634)
theorem valid2205 : node2205.valid ![0,3,5,2,4,0,0] ![5,3,5,7,4,3,2]=true := by decide +kernel
def node2206 : Tree := .branch 4 4 node2204 node2205
theorem valid2206 : node2206.valid ![0,3,5,2,0,0,0] ![5,3,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2204,valid2205⟩
def node2207 : Tree := .branch 3 2 node2193 node2206
theorem valid2207 : node2207.valid ![0,3,5,1,0,0,0] ![5,3,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2193,valid2206⟩
def node2208 : Tree := (.bad r401)
theorem valid2208 : node2208.valid ![0,3,5,1,0,4,0] ![5,3,5,7,4,4,2]=true := by decide +kernel
def node2209 : Tree := .branch 5 4 node2207 node2208
theorem valid2209 : node2209.valid ![0,3,5,1,0,0,0] ![5,3,5,7,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2207,valid2208⟩
def node2210 : Tree := (.bad r641)
theorem valid2210 : node2210.valid ![0,3,5,1,0,0,3] ![5,3,5,7,4,4,3]=true := by decide +kernel
def node2211 : Tree := .branch 6 3 node2209 node2210
theorem valid2211 : node2211.valid ![0,3,5,1,0,0,0] ![5,3,5,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2209,valid2210⟩
def node2212 : Tree := .branch 3 1 node2188 node2211
theorem valid2212 : node2212.valid ![0,3,5,0,0,0,0] ![5,3,5,7,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2188,valid2211⟩
def node2213 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r521))) (.bad r638)))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r170))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r755))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r400))) (.branch 5 1 (.branch 6 1 .skip (.bad r524)) (.bad r747))) (.bad r235)) (.bad r523)))) (.bad r754)) (.bad r233)) (.bad r522)))
theorem valid2213 : node2213.valid ![0,4,5,0,0,0,0] ![0,4,5,0,4,4,3]=true := by decide +kernel
def node2214 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r232)) (.bad r521))) (.bad r638)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r639))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r523)) (.bad r747)))) (.branch 5 1 (.branch 4 4 .skip (.bad r524)) (.bad r755))) (.bad r1577))) (.bad r522)) (.bad r754)))
theorem valid2214 : node2214.valid ![1,4,5,0,0,0,0] ![1,4,5,0,4,3,3]=true := by decide +kernel
def node2215 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r232)) (.bad r3277))) (.bad r521))) (.bad r638))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r1576)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r523)) (.bad r747)))) (.branch 5 1 (.branch 4 4 .skip (.bad r524)) (.bad r755))) (.bad r1577))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r1576)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2688))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r747)) (.bad r3279))) (.bad r755))) (.bad r1577)) (.bad r2687)))) (.bad r522)) (.bad r754)))
theorem valid2215 : node2215.valid ![2,4,5,0,0,0,0] ![5,4,5,0,4,3,3]=true := by decide +kernel
def node2216 : Tree := .branch 0 2 node2214 node2215
theorem valid2216 : node2216.valid ![1,4,5,0,0,0,0] ![5,4,5,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2214,valid2215⟩
def node2217 : Tree := (.bad r1575)
theorem valid2217 : node2217.valid ![1,4,5,0,0,4,0] ![5,4,5,0,4,4,3]=true := by decide +kernel
def node2218 : Tree := .branch 5 4 node2216 node2217
theorem valid2218 : node2218.valid ![1,4,5,0,0,0,0] ![5,4,5,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2216,valid2217⟩
def node2219 : Tree := .branch 0 1 node2213 node2218
theorem valid2219 : node2219.valid ![0,4,5,0,0,0,0] ![5,4,5,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2213,valid2218⟩
def node2220 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r756))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r749))) (.branch 4 3 (.branch 6 1 .skip (.bad r526)) (.bad r642))) (.bad r748))) (.bad r525)) (.bad r757))) (.branch 5 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r247))) (.branch 6 1 (.branch 4 3 .skip (.bad r406)) (.bad r751))) (.bad r528)) (.bad r643))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r408)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r409)) (.bad r759))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r410)) (.bad r637)) (.bad r530))) (.bad r636)) (.bad r758))) (.bad r529)) (.bad r752))) (.bad r634)) (.bad r750)))
theorem valid2220 : node2220.valid ![0,4,5,1,0,0,0] ![0,4,5,6,4,3,2]=true := by decide +kernel
def node2221 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r756))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r749))) (.branch 4 3 (.branch 6 1 .skip (.bad r526)) (.bad r642))) (.bad r748))) (.bad r525)) (.bad r757))) (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1578))) (.bad r756))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r642)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r402)) (.bad r526))) (.bad r749))) (.bad r525)) (.bad r757))) (.branch 5 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1578)) (.bad r756)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r748)) (.bad r3281))) (.bad r642))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r749)) (.bad r3282))) (.bad r2690))) (.bad r757))) (.bad r2689))) (.bad r2247)))
theorem valid2221 : node2221.valid ![1,4,5,1,0,0,0] ![5,4,5,1,4,3,2]=true := by decide +kernel
def node2222 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r644))) (.branch 6 1 (.branch 4 3 .skip (.bad r406)) (.bad r751))) (.bad r528)) (.bad r643))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r407)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r408)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r531))) (.branch 3 5 (.branch 6 1 .skip (.bad r409)) (.bad r759))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r530)) (.bad r1624))) (.bad r636)) (.bad r758))) (.bad r529)) (.bad r752)))
theorem valid2222 : node2222.valid ![1,4,5,2,0,0,0] ![1,4,5,6,3,2,2]=true := by decide +kernel
def node2223 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r751))) (.branch 5 1 (.branch 6 1 .skip (.bad r644)) (.bad r2248))) (.bad r528)) (.bad r643))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r758)) (.bad r1624)))) (.branch 3 4 (.branch 4 1 .skip (.bad r2251)) (.bad r2253))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r759)) (.bad r645)) (.bad r2252))) (.bad r752)) (.bad r2250)))
theorem valid2223 : node2223.valid ![2,4,5,2,0,0,0] ![2,4,5,5,2,2,2]=true := by decide +kernel
def node2224 : Tree := (.branch 6 2 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r2248)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r527)) (.bad r751)) (.bad r3284))) (.bad r644))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 5 (.branch 3 4 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r3162))) (.branch 4 2 (.branch 0 5 .skip (.bad r3963)) (.bad r758))) (.bad r1624))) (.branch 3 4 (.branch 4 1 .skip (.bad r2251)) (.bad r2253))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r759)) (.bad r3164))) (.bad r645)) (.bad r2252))) (.bad r2250))) (.bad r2691))
theorem valid2224 : node2224.valid ![3,4,5,2,0,0,0] ![5,4,5,5,2,2,2]=true := by decide +kernel
def node2225 : Tree := .branch 0 3 node2223 node2224
theorem valid2225 : node2225.valid ![2,4,5,2,0,0,0] ![5,4,5,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2223,valid2224⟩
def node2226 : Tree := (.bad r2254)
theorem valid2226 : node2226.valid ![2,4,5,6,0,0,0] ![5,4,5,6,2,2,2]=true := by decide +kernel
def node2227 : Tree := .branch 3 6 node2225 node2226
theorem valid2227 : node2227.valid ![2,4,5,2,0,0,0] ![5,4,5,6,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2225,valid2226⟩
def node2228 : Tree := (.bad r2249)
theorem valid2228 : node2228.valid ![2,4,5,2,3,0,0] ![5,4,5,6,3,2,2]=true := by decide +kernel
def node2229 : Tree := .branch 4 3 node2227 node2228
theorem valid2229 : node2229.valid ![2,4,5,2,0,0,0] ![5,4,5,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2227,valid2228⟩
def node2230 : Tree := .branch 0 2 node2222 node2229
theorem valid2230 : node2230.valid ![1,4,5,2,0,0,0] ![5,4,5,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2222,valid2229⟩
def node2231 : Tree := (.bad r634)
theorem valid2231 : node2231.valid ![1,4,5,2,4,0,0] ![5,4,5,6,4,2,2]=true := by decide +kernel
def node2232 : Tree := .branch 4 4 node2230 node2231
theorem valid2232 : node2232.valid ![1,4,5,2,0,0,0] ![5,4,5,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2230,valid2231⟩
def node2233 : Tree := (.bad r750)
theorem valid2233 : node2233.valid ![1,4,5,2,0,3,0] ![5,4,5,6,4,3,2]=true := by decide +kernel
def node2234 : Tree := .branch 5 3 node2232 node2233
theorem valid2234 : node2234.valid ![1,4,5,2,0,0,0] ![5,4,5,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2232,valid2233⟩
def node2235 : Tree := .branch 3 2 node2221 node2234
theorem valid2235 : node2235.valid ![1,4,5,1,0,0,0] ![5,4,5,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2221,valid2234⟩
def node2236 : Tree := .branch 0 1 node2220 node2235
theorem valid2236 : node2236.valid ![0,4,5,1,0,0,0] ![5,4,5,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2220,valid2235⟩
def node2237 : Tree := (.bad r401)
theorem valid2237 : node2237.valid ![0,4,5,1,0,4,0] ![5,4,5,6,4,4,2]=true := by decide +kernel
def node2238 : Tree := .branch 5 4 node2236 node2237
theorem valid2238 : node2238.valid ![0,4,5,1,0,0,0] ![5,4,5,6,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2236,valid2237⟩
def node2239 : Tree := (.bad r641)
theorem valid2239 : node2239.valid ![0,4,5,1,0,0,3] ![5,4,5,6,4,4,3]=true := by decide +kernel
def node2240 : Tree := .branch 6 3 node2238 node2239
theorem valid2240 : node2240.valid ![0,4,5,1,0,0,0] ![5,4,5,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2238,valid2239⟩
def node2241 : Tree := .branch 3 1 node2219 node2240
theorem valid2241 : node2241.valid ![0,4,5,0,0,0,0] ![5,4,5,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2219,valid2240⟩
def node2242 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r521)) (.bad r638)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r523)) (.bad r747)))) (.branch 5 1 (.branch 4 4 .skip (.bad r524)) (.bad r755))) (.bad r858))) (.bad r754)))
theorem valid2242 : node2242.valid ![0,5,5,0,0,0,0] ![0,5,5,0,4,3,2]=true := by decide +kernel
def node2243 : Tree := (.branch 4 4 (.branch 3 2 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r859))) (.bad r756))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r642)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r402)) (.bad r526))) (.bad r749))) (.bad r525)) (.bad r757))) (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r405)) (.bad r527)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r644))) (.branch 4 2 (.branch 6 1 .skip (.bad r751)) (.bad r866))) (.bad r528)) (.bad r643))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r758)) (.bad r869)))) (.branch 4 1 (.branch 3 5 .skip (.bad r531)) (.bad r868))) (.branch 6 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r635)) (.bad r530))) (.bad r759)) (.bad r645))) (.bad r529)) (.bad r752)) (.bad r867))) (.bad r750))) (.bad r865))
theorem valid2243 : node2243.valid ![0,5,5,1,0,0,0] ![0,5,5,5,4,3,2]=true := by decide +kernel
def node2244 : Tree := .branch 3 1 node2242 node2243
theorem valid2244 : node2244.valid ![0,5,5,0,0,0,0] ![0,5,5,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2242,valid2243⟩
def node2245 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r521)) (.bad r638)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r639)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r981))) (.branch 4 3 (.branch 6 1 .skip (.bad r755)) (.bad r982))) (.bad r858)) (.bad r980))) (.bad r754)))
theorem valid2245 : node2245.valid ![0,6,5,0,0,0,0] ![0,6,5,0,4,3,2]=true := by decide +kernel
def node2246 : Tree := (.branch 4 4 (.branch 1 8 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1104))) (.bad r1105))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r980)) (.bad r982)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r857)) (.bad r755))) (.bad r981))) (.bad r754)) (.bad r1106))) (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1441)) (.bad r1104))) (.bad r1105))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r1348))) (.bad r1227))) (.branch 6 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r982)) (.bad r1347))) (.bad r1225))) (.bad r1106)) (.bad r1226))) (.bad r1224))) (.bad r1107))
theorem valid2246 : node2246.valid ![0,7,5,0,0,0,0] ![0,10,5,0,4,3,2]=true := by decide +kernel
def node2247 : Tree := .branch 1 7 node2245 node2246
theorem valid2247 : node2247.valid ![0,6,5,0,0,0,0] ![0,10,5,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2245,valid2246⟩
def node2248 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r749))) (.branch 6 1 (.branch 4 3 .skip (.bad r642)) (.bad r984))) (.bad r757)) (.bad r985))) (.branch 6 2 (.branch 4 3 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r643)) (.bad r866)))) (.branch 5 1 (.branch 4 2 .skip (.bad r644)) (.bad r988))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r992))) (.branch 3 4 (.branch 6 1 .skip (.bad r645)) (.bad r993))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r869)) (.bad r868)) (.bad r990))) (.bad r867)) (.bad r991))) (.bad r989)) (.bad r987)))
theorem valid2248 : node2248.valid ![0,6,5,1,0,0,0] ![0,6,5,5,3,2,2]=true := by decide +kernel
def node2249 : Tree := (.branch 3 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r756)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r986))) (.branch 4 2 (.branch 6 1 .skip (.bad r984)) (.bad r1108))) (.bad r757)) (.bad r985))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r991)) (.bad r1111)))) (.branch 4 1 (.branch 3 4 .skip (.bad r992)) (.bad r1110))) (.branch 6 1 (.branch 3 4 (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r866)) (.bad r990))) (.bad r993)) (.bad r988))) (.bad r989)) (.bad r987)) (.bad r1109)))
theorem valid2249 : node2249.valid ![0,7,5,1,0,0,0] ![0,7,5,4,3,2,2]=true := by decide +kernel

end
end Profile60

import Profile61Boxes22
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows24
import Profile61Rows27
import Profile61Rows29
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows5
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2070 : Tree := (.branch 1 9 (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1504))) (.bad r1706))) (.branch 7 2 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 4 .skip (.bad r4227))) (.bad r4950))) (.bad r1922))) (.branch 1 8 (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6035))) (.bad r6033)) .skip)) (.branch 6 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 (.branch 5 4 .skip (.bad r227)) (.bad r1923)) (.bad r6034))) (.bad r3084))) (.bad r1707))) .skip)
theorem valid2070 : node2070.valid ![3,6,1,1,0,1,0,0] ![5,9,1,1,0,4,2,2]=true := by decide +kernel
def node2071 : Tree := .branch 0 3 node2069 node2070
theorem valid2071 : node2071.valid ![2,6,1,1,0,1,0,0] ![5,9,1,1,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2069,valid2070⟩
def node2072 : Tree := (.bad r225)
theorem valid2072 : node2072.valid ![2,6,1,1,0,1,0,3] ![5,9,1,1,0,4,2,3]=true := by decide +kernel
def node2073 : Tree := .branch 7 3 node2071 node2072
theorem valid2073 : node2073.valid ![2,6,1,1,0,1,0,0] ![5,9,1,1,0,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2071,valid2072⟩
def node2074 : Tree := (.bad r3083)
theorem valid2074 : node2074.valid ![2,6,1,1,0,1,3,0] ![5,9,1,1,0,4,3,3]=true := by decide +kernel
def node2075 : Tree := .branch 6 3 node2073 node2074
theorem valid2075 : node2075.valid ![2,6,1,1,0,1,0,0] ![5,9,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2073,valid2074⟩
def node2076 : Tree := .branch 5 1 node2068 node2075
theorem valid2076 : node2076.valid ![2,6,1,1,0,0,0,0] ![5,9,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2068,valid2075⟩
def node2077 : Tree := .skip
theorem valid2077 : node2077.valid ![2,10,1,1,0,0,0,0] ![5,10,1,1,0,4,3,3]=true := by decide +kernel
def node2078 : Tree := .branch 1 10 node2076 node2077
theorem valid2078 : node2078.valid ![2,6,1,1,0,0,0,0] ![5,10,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2076,valid2077⟩
def node2079 : Tree := .branch 0 2 node2067 node2078
theorem valid2079 : node2079.valid ![1,6,1,1,0,0,0,0] ![5,10,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2067,valid2078⟩
def node2080 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3085))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r1286))) (.bad r228)) (.bad r3086))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r1288)) (.bad r1509))) (.bad r1508))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1290)) (.bad r1669)))) (.branch 4 4 (.branch 5 1 .skip (.bad r2934)) (.bad r1711))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1291)) (.bad r1510)) (.bad r1710))) (.bad r1289)) (.bad r2933))) (.bad r1287)) (.bad r1709)))
theorem valid2080 : node2080.valid ![1,6,1,1,1,0,0,0] ![1,6,1,1,5,3,3,2]=true := by decide +kernel
def node2081 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1708))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1286)) (.bad r1925))) (.bad r3086))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1708)) (.bad r2069)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2508))) (.bad r3327))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1507)) (.bad r2329))) (.bad r1925))) (.bad r2070)) (.bad r3326))))
theorem valid2081 : node2081.valid ![1,7,1,1,1,0,0,0] ![1,10,1,1,1,3,2,2]=true := by decide +kernel
def node2082 : Tree := (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1508)) (.bad r1883)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r1288))) (.bad r1509))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1711))) (.branch 4 4 (.branch 7 1 .skip (.bad r1510)) (.bad r3206))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1669)) (.bad r1885)) (.bad r1710))) (.bad r1884)) (.bad r3205)))
theorem valid2082 : node2082.valid ![1,7,1,1,2,0,0,0] ![1,7,1,1,5,2,2,1]=true := by decide +kernel
def node2083 : Tree := (.branch 4 5 (.branch 7 1 (.branch 1 9 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1508)) (.bad r1883)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1710))) (.branch 5 1 (.branch 6 1 .skip (.bad r2109)) (.bad r2110))) (.bad r1884)) (.bad r2108))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r2108)) (.bad r2110)))) (.branch 5 1 (.branch 4 4 .skip (.bad r2109)) (.bad r3422))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2512))) (.branch 4 3 (.branch 6 1 .skip (.bad r2509)) (.bad r3502))) (.bad r2510))) (.bad r2331))) (.branch 6 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2332))) (.branch 1 9 (.branch 5 1 .skip (.bad r1885)) (.bad r3423))) (.bad r1509)) (.bad r1711)) (.bad r3328))) (.bad r3329))
theorem valid2083 : node2083.valid ![1,8,1,1,2,0,0,0] ![1,10,1,1,5,2,2,1]=true := by decide +kernel
def node2084 : Tree := .branch 1 8 node2082 node2083
theorem valid2084 : node2084.valid ![1,7,1,1,2,0,0,0] ![1,10,1,1,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2082,valid2083⟩
def node2085 : Tree := (.bad r1709)
theorem valid2085 : node2085.valid ![1,7,1,1,2,3,0,0] ![1,10,1,1,5,3,2,1]=true := by decide +kernel
def node2086 : Tree := .branch 5 3 node2084 node2085
theorem valid2086 : node2086.valid ![1,7,1,1,2,0,0,0] ![1,10,1,1,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2084,valid2085⟩
def node2087 : Tree := (.bad r1926)
theorem valid2087 : node2087.valid ![1,7,1,1,2,0,0,2] ![1,10,1,1,5,3,2,2]=true := by decide +kernel
def node2088 : Tree := .branch 7 2 node2086 node2087
theorem valid2088 : node2088.valid ![1,7,1,1,2,0,0,0] ![1,10,1,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2086,valid2087⟩
def node2089 : Tree := .branch 4 2 node2081 node2088
theorem valid2089 : node2089.valid ![1,7,1,1,1,0,0,0] ![1,10,1,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2081,valid2088⟩
def node2090 : Tree := (.bad r1924)
theorem valid2090 : node2090.valid ![1,7,1,1,1,0,3,0] ![1,10,1,1,5,3,3,2]=true := by decide +kernel
def node2091 : Tree := .branch 6 3 node2089 node2090
theorem valid2091 : node2091.valid ![1,7,1,1,1,0,0,0] ![1,10,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2089,valid2090⟩
def node2092 : Tree := .branch 1 7 node2080 node2091
theorem valid2092 : node2092.valid ![1,6,1,1,1,0,0,0] ![1,10,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2080,valid2091⟩
def node2093 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3085))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r1286))) (.bad r228)) (.bad r3086))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1708)) (.bad r3085)))) (.branch 7 2 (.branch 7 1 (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r3421))) (.bad r4228))) (.bad r3326))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1286)) (.bad r3327))) (.bad r1925))) (.bad r3086))) (.bad r1924)))
theorem valid2093 : node2093.valid ![2,6,1,1,1,0,0,0] ![2,9,1,1,1,3,3,2]=true := by decide +kernel
def node2094 : Tree := (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1924)) (.bad r6036))) (.bad r3085))) (.bad r1708))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3326))) (.branch 6 2 (.branch 1 8 .skip (.bad r4228)) (.bad r1285))) (.bad r1507))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 5 (.branch 5 3 .skip (.bad r1507)) (.bad r7085))) (.bad r6038))) .skip)) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1925)) (.bad r6037))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r229)) (.bad r4952)) (.bad r6039))) (.bad r77)) (.bad r1286))) (.bad r228)) (.bad r3086))) .skip)
theorem valid2094 : node2094.valid ![3,6,1,1,1,0,0,0] ![5,9,1,1,1,3,3,2]=true := by decide +kernel
def node2095 : Tree := .branch 0 3 node2093 node2094
theorem valid2095 : node2095.valid ![2,6,1,1,1,0,0,0] ![5,9,1,1,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2093,valid2094⟩
def node2096 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1288))) (.branch 6 1 (.branch 7 1 .skip (.bad r1509)) (.bad r2932))) (.bad r231)) (.bad r1508))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1290)) (.bad r1669)))) (.branch 4 4 (.branch 5 1 .skip (.bad r2934)) (.bad r1711))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1291)) (.bad r1510)) (.bad r1710))) (.bad r1289)) (.bad r2933)))
theorem valid2096 : node2096.valid ![2,6,1,1,2,0,0,0] ![2,6,1,1,5,2,2,2]=true := by decide +kernel
def node2097 : Tree := (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2331))) (.branch 6 2 (.branch 1 9 .skip (.bad r3422)) (.bad r1508))) (.bad r1883))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3328))) (.branch 1 8 (.branch 6 1 .skip (.bad r1288)) (.bad r4230))) (.bad r230)) (.bad r1509))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 8 .skip (.bad r3329))) (.branch 4 4 (.branch 1 9 .skip (.bad r3423)) (.bad r1711))) (.branch 4 4 (.branch 7 1 .skip (.bad r1510)) (.bad r3206))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1885)) (.bad r1710)) (.bad r4156))) (.bad r1884)) (.bad r3205))) (.bad r1926))
theorem valid2097 : node2097.valid ![2,7,1,1,2,0,0,0] ![2,9,1,1,5,2,2,2]=true := by decide +kernel
def node2098 : Tree := .branch 1 7 node2096 node2097
theorem valid2098 : node2098.valid ![2,6,1,1,2,0,0,0] ![2,9,1,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2096,valid2097⟩
def node2099 : Tree := (.branch 0 4 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1288))) (.branch 6 1 (.branch 7 1 .skip (.bad r1509)) (.bad r2932))) (.bad r231)) (.bad r1508))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1508)) (.bad r1883)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1509)) (.bad r4953))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r4230))) (.branch 5 1 (.branch 7 1 .skip (.bad r3328)) (.bad r5052))) (.bad r4229))) (.bad r1926))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1508)) (.bad r2932)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1509)) (.bad r6041))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1509))) (.branch 5 1 (.branch 7 1 .skip (.bad r4953)) (.bad r6218))) (.bad r6216))) (.branch 1 7 (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2932))) (.bad r7087))) (.bad r7086)) .skip)) (.bad r6040)) .skip))
theorem valid2099 : node2099.valid ![3,6,1,1,2,0,0,0] ![5,8,1,1,2,2,2,2]=true := by decide +kernel
def node2100 : Tree := (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 7 .skip (.bad r4954))) (.branch 4 4 (.branch 1 8 .skip (.bad r5053)) (.bad r1711))) (.branch 4 4 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1510)) (.bad r4851))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 (.branch 4 5 .skip (.bad r1669)) (.bad r4156)) (.bad r6042))) (.bad r2934)) (.bad r1710))) (.bad r1289)) (.bad r2933)) (.bad r4850))
theorem valid2100 : node2100.valid ![3,6,1,1,3,0,0,0] ![5,8,1,1,5,2,2,2]=true := by decide +kernel
def node2101 : Tree := .branch 4 3 node2099 node2100
theorem valid2101 : node2101.valid ![3,6,1,1,2,0,0,0] ![5,8,1,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2099,valid2100⟩
def node2102 : Tree := .skip
theorem valid2102 : node2102.valid ![3,9,1,1,2,0,0,0] ![5,9,1,1,5,2,2,2]=true := by decide +kernel
def node2103 : Tree := .branch 1 9 node2101 node2102
theorem valid2103 : node2103.valid ![3,6,1,1,2,0,0,0] ![5,9,1,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2101,valid2102⟩
def node2104 : Tree := .branch 0 3 node2098 node2103
theorem valid2104 : node2104.valid ![2,6,1,1,2,0,0,0] ![5,9,1,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2098,valid2103⟩
def node2105 : Tree := (.bad r1287)
theorem valid2105 : node2105.valid ![2,6,1,1,2,0,3,0] ![5,9,1,1,5,2,3,2]=true := by decide +kernel
def node2106 : Tree := .branch 6 3 node2104 node2105
theorem valid2106 : node2106.valid ![2,6,1,1,2,0,0,0] ![5,9,1,1,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2104,valid2105⟩
def node2107 : Tree := (.bad r1709)
theorem valid2107 : node2107.valid ![2,6,1,1,2,3,0,0] ![5,9,1,1,5,3,3,2]=true := by decide +kernel
def node2108 : Tree := .branch 5 3 node2106 node2107
theorem valid2108 : node2108.valid ![2,6,1,1,2,0,0,0] ![5,9,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2106,valid2107⟩
def node2109 : Tree := .branch 4 2 node2095 node2108
theorem valid2109 : node2109.valid ![2,6,1,1,1,0,0,0] ![5,9,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2095,valid2108⟩
def node2110 : Tree := .skip
theorem valid2110 : node2110.valid ![2,10,1,1,1,0,0,0] ![5,10,1,1,5,3,3,2]=true := by decide +kernel
def node2111 : Tree := .branch 1 10 node2109 node2110
theorem valid2111 : node2111.valid ![2,6,1,1,1,0,0,0] ![5,10,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2109,valid2110⟩
def node2112 : Tree := .branch 0 2 node2092 node2111
theorem valid2112 : node2112.valid ![1,6,1,1,1,0,0,0] ![5,10,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2092,valid2111⟩
def node2113 : Tree := (.bad r2931)
theorem valid2113 : node2113.valid ![1,6,1,1,1,4,0,0] ![5,10,1,1,5,4,3,2]=true := by decide +kernel
def node2114 : Tree := .branch 5 4 node2112 node2113
theorem valid2114 : node2114.valid ![1,6,1,1,1,0,0,0] ![5,10,1,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2112,valid2113⟩
def node2115 : Tree := (.bad r1506)
theorem valid2115 : node2115.valid ![1,6,1,1,1,0,0,3] ![5,10,1,1,5,4,3,3]=true := by decide +kernel
def node2116 : Tree := .branch 7 3 node2114 node2115
theorem valid2116 : node2116.valid ![1,6,1,1,1,0,0,0] ![5,10,1,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2114,valid2115⟩
def node2117 : Tree := .branch 4 1 node2079 node2116
theorem valid2117 : node2117.valid ![1,6,1,1,0,0,0,0] ![5,10,1,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2079,valid2116⟩
def node2118 : Tree := (.bad r1705)
theorem valid2118 : node2118.valid ![1,6,1,1,0,0,4,0] ![5,10,1,1,5,4,4,3]=true := by decide +kernel
def node2119 : Tree := .branch 6 4 node2117 node2118
theorem valid2119 : node2119.valid ![1,6,1,1,0,0,0,0] ![5,10,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2117,valid2118⟩
def node2120 : Tree := .branch 1 6 node2064 node2119
theorem valid2120 : node2120.valid ![1,5,1,1,0,0,0,0] ![5,10,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2064,valid2119⟩
def node2121 : Tree := .branch 0 1 node2045 node2120
theorem valid2121 : node2121.valid ![0,5,1,1,0,0,0,0] ![5,10,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2045,valid2120⟩
def node2122 : Tree := (.bad r1511)
theorem valid2122 : node2122.valid ![0,5,1,1,6,0,0,0] ![5,10,1,1,6,4,4,3]=true := by decide +kernel
def node2123 : Tree := .branch 4 6 node2121 node2122
theorem valid2123 : node2123.valid ![0,5,1,1,0,0,0,0] ![5,10,1,1,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2121,valid2122⟩
def node2124 : Tree := (.bad r1505)
theorem valid2124 : node2124.valid ![0,5,1,1,0,5,0,0] ![5,10,1,1,6,5,4,3]=true := by decide +kernel
def node2125 : Tree := .branch 5 5 node2123 node2124
theorem valid2125 : node2125.valid ![0,5,1,1,0,0,0,0] ![5,10,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2123,valid2124⟩
def node2126 : Tree := .branch 1 5 node2022 node2125
theorem valid2126 : node2126.valid ![0,4,1,1,0,0,0,0] ![5,10,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2022,valid2125⟩
def node2127 : Tree := .branch 1 4 node1987 node2126
theorem valid2127 : node2127.valid ![0,3,1,1,0,0,0,0] ![5,10,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1987,valid2126⟩
def node2128 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r70)) (.bad r104))) (.bad r239))) (.bad r100)))
theorem valid2128 : node2128.valid ![0,3,1,2,0,0,0,0] ![0,3,1,2,0,4,3,3]=true := by decide +kernel
def node2129 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r78)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r1073))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r880))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r1075))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r1074))) (.bad r111))) (.bad r1072)) (.bad r105))
theorem valid2129 : node2129.valid ![0,3,1,2,1,0,0,0] ![0,3,1,2,5,4,3,3]=true := by decide +kernel
def node2130 : Tree := .branch 4 1 node2128 node2129
theorem valid2130 : node2130.valid ![0,3,1,2,0,0,0,0] ![0,3,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2128,valid2129⟩
def node2131 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r239))) (.bad r100))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r103))) (.bad r70)) (.bad r239))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r4624))) (.bad r239))) (.bad r4623))) (.bad r100))))
theorem valid2131 : node2131.valid ![1,3,1,2,0,0,0,0] ![5,3,1,2,0,4,3,3]=true := by decide +kernel
def node2132 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r1073))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r246))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r1075))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r1074))) (.bad r111)))
theorem valid2132 : node2132.valid ![1,3,1,2,1,0,0,0] ![1,3,1,2,5,3,3,2]=true := by decide +kernel
def node2133 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r241)))) (.bad r4625))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r4626))))
theorem valid2133 : node2133.valid ![2,3,1,2,1,0,0,0] ![5,3,1,2,1,3,3,2]=true := by decide +kernel
def node2134 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r880)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1075)) (.bad r3792))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r3791))) (.bad r115)) (.bad r1074)))
theorem valid2134 : node2134.valid ![2,3,1,2,2,0,0,0] ![2,3,1,2,5,2,2,2]=true := by decide +kernel
def node2135 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r113))) (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r1073))) (.bad r112)) (.bad r243))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r1073)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.bad r6719)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r880)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1075)) (.bad r3792))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r3791))) (.bad r115)) (.bad r1074)))
theorem valid2135 : node2135.valid ![3,3,1,2,2,0,0,0] ![5,3,1,2,5,2,2,2]=true := by decide +kernel
def node2136 : Tree := .branch 0 3 node2134 node2135
theorem valid2136 : node2136.valid ![2,3,1,2,2,0,0,0] ![5,3,1,2,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2134,valid2135⟩
def node2137 : Tree := (.bad r111)
theorem valid2137 : node2137.valid ![2,3,1,2,2,0,3,0] ![5,3,1,2,5,2,3,2]=true := by decide +kernel
def node2138 : Tree := .branch 6 3 node2136 node2137
theorem valid2138 : node2138.valid ![2,3,1,2,2,0,0,0] ![5,3,1,2,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2136,valid2137⟩
def node2139 : Tree := (.bad r3790)
theorem valid2139 : node2139.valid ![2,3,1,2,2,3,0,0] ![5,3,1,2,5,3,3,2]=true := by decide +kernel
def node2140 : Tree := .branch 5 3 node2138 node2139
theorem valid2140 : node2140.valid ![2,3,1,2,2,0,0,0] ![5,3,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2138,valid2139⟩
def node2141 : Tree := .branch 4 2 node2133 node2140
theorem valid2141 : node2141.valid ![2,3,1,2,1,0,0,0] ![5,3,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2133,valid2140⟩
def node2142 : Tree := .branch 0 2 node2132 node2141
theorem valid2142 : node2142.valid ![1,3,1,2,1,0,0,0] ![5,3,1,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2132,valid2141⟩
def node2143 : Tree := (.bad r1072)
theorem valid2143 : node2143.valid ![1,3,1,2,1,4,0,0] ![5,3,1,2,5,4,3,2]=true := by decide +kernel
def node2144 : Tree := .branch 5 4 node2142 node2143
theorem valid2144 : node2144.valid ![1,3,1,2,1,0,0,0] ![5,3,1,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2142,valid2143⟩
def node2145 : Tree := (.bad r105)
theorem valid2145 : node2145.valid ![1,3,1,2,1,0,0,3] ![5,3,1,2,5,4,3,3]=true := by decide +kernel
def node2146 : Tree := .branch 7 3 node2144 node2145
theorem valid2146 : node2146.valid ![1,3,1,2,1,0,0,0] ![5,3,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2144,valid2145⟩
def node2147 : Tree := .branch 4 1 node2131 node2146
theorem valid2147 : node2147.valid ![1,3,1,2,0,0,0,0] ![5,3,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2131,valid2146⟩
def node2148 : Tree := .branch 0 1 node2130 node2147
theorem valid2148 : node2148.valid ![0,3,1,2,0,0,0,0] ![5,3,1,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2130,valid2147⟩
def node2149 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r1077))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r1079))) (.bad r132)) (.bad r1078))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r1080))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r882))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r1081))) (.bad r139)) (.bad r881))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid2149 : node2149.valid ![0,3,1,3,0,0,0,0] ![0,3,1,3,5,4,3,2]=true := by decide +kernel
def node2150 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r1077))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r1079))) (.bad r132)) (.bad r1078))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r139)) (.bad r255)) (.bad r882))) (.bad r881))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r136)) (.bad r140))) (.bad r256)) (.bad r1080))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid2150 : node2150.valid ![1,3,1,3,0,0,0,0] ![1,3,1,3,4,4,3,2]=true := by decide +kernel
def node2151 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126)))
theorem valid2151 : node2151.valid ![2,3,1,3,0,0,0,0] ![2,3,1,3,0,3,3,2]=true := by decide +kernel
def node2152 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r128))) (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r1077))) (.bad r127)) (.bad r249))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r1077)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r6722)))) (.bad r126)))
theorem valid2152 : node2152.valid ![3,3,1,3,0,0,0,0] ![5,3,1,3,0,3,3,2]=true := by decide +kernel
def node2153 : Tree := .branch 0 3 node2151 node2152
theorem valid2153 : node2153.valid ![2,3,1,3,0,0,0,0] ![5,3,1,3,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2151,valid2152⟩
def node2154 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1079)) (.bad r3794))) (.bad r132)) (.bad r1078))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r881))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r3796))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r882)) (.bad r1080))) (.bad r254)) (.bad r253)) (.bad r3795)))
theorem valid2154 : node2154.valid ![2,3,1,3,1,0,0,0] ![2,3,1,3,4,3,2,2]=true := by decide +kernel
def node2155 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1079))) (.branch 5 2 (.branch 7 1 .skip (.bad r252)) (.bad r3794))) (.bad r132)) (.bad r1078))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r881)) (.bad r1081)))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r3796))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255)) (.bad r5413))) (.bad r882)) (.bad r1080))) (.bad r254)) (.bad r253)) (.bad r3795)))
theorem valid2155 : node2155.valid ![3,3,1,3,1,0,0,0] ![5,3,1,3,4,3,2,2]=true := by decide +kernel
def node2156 : Tree := .branch 0 3 node2154 node2155
theorem valid2156 : node2156.valid ![2,3,1,3,1,0,0,0] ![5,3,1,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2154,valid2155⟩
def node2157 : Tree := (.bad r251)
theorem valid2157 : node2157.valid ![2,3,1,3,1,0,3,0] ![5,3,1,3,4,3,3,2]=true := by decide +kernel
def node2158 : Tree := .branch 6 3 node2156 node2157
theorem valid2158 : node2158.valid ![2,3,1,3,1,0,0,0] ![5,3,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2156,valid2157⟩
def node2159 : Tree := .branch 4 1 node2153 node2158
theorem valid2159 : node2159.valid ![2,3,1,3,0,0,0,0] ![5,3,1,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2153,valid2158⟩

end
end Profile61

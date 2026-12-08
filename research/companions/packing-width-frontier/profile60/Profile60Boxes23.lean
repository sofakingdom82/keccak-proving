import Profile60Boxes20
import Profile60Boxes21
import Profile60Boxes22
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows13
import Profile60Rows16
import Profile60Rows18
import Profile60Rows2
import Profile60Rows20
import Profile60Rows3
import Profile60Rows4
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2070 : Tree := (.bad r630)
theorem valid2070 : node2070.valid ![0,4,4,1,0,4,0] ![5,10,4,7,5,4,3]=true := by decide +kernel
def node2071 : Tree := .branch 5 4 node2069 node2070
theorem valid2071 : node2071.valid ![0,4,4,1,0,0,0] ![5,10,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2069,valid2070⟩
def node2072 : Tree := .branch 3 1 node1984 node2071
theorem valid2072 : node2072.valid ![0,4,4,0,0,0,0] ![5,10,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1984,valid2071⟩
def node2073 : Tree := .branch 1 4 node1939 node2072
theorem valid2073 : node2073.valid ![0,3,4,0,0,0,0] ![5,10,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1939,valid2072⟩
def node2074 : Tree := .branch 1 3 node1904 node2073
theorem valid2074 : node2074.valid ![0,2,4,0,0,0,0] ![5,10,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1904,valid2073⟩
def node2075 : Tree := (.bad r509)
theorem valid2075 : node2075.valid ![0,2,4,0,6,0,0] ![5,10,4,7,6,4,3]=true := by decide +kernel
def node2076 : Tree := .branch 4 6 node2074 node2075
theorem valid2076 : node2076.valid ![0,2,4,0,0,0,0] ![5,10,4,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2074,valid2075⟩
def node2077 : Tree := .branch 1 2 node1871 node2076
theorem valid2077 : node2077.valid ![0,1,4,0,0,0,0] ![5,10,4,7,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1871,valid2076⟩
def node2078 : Tree := (.bad r398)
theorem valid2078 : node2078.valid ![0,1,4,8,0,0,0] ![5,10,4,8,6,4,3]=true := by decide +kernel
def node2079 : Tree := .branch 3 8 node2077 node2078
theorem valid2079 : node2079.valid ![0,1,4,0,0,0,0] ![5,10,4,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2077,valid2078⟩
def node2080 : Tree := (.bad r398)
theorem valid2080 : node2080.valid ![0,1,4,9,0,0,0] ![5,10,4,9,6,4,3]=true := by decide +kernel
def node2081 : Tree := .branch 3 9 node2079 node2080
theorem valid2081 : node2081.valid ![0,1,4,0,0,0,0] ![5,10,4,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2079,valid2080⟩
def node2082 : Tree := .branch 1 1 node1836 node2081
theorem valid2082 : node2082.valid ![0,0,4,0,0,0,0] ![5,10,4,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1836,valid2081⟩
def node2083 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r133)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r170))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r136)) (.bad r205))) (.bad r236))) (.bad r235))) (.bad r171))) (.bad r233)))
theorem valid2083 : node2083.valid ![0,0,5,0,0,0,0] ![0,0,5,0,5,4,3]=true := by decide +kernel
def node2084 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169))))
theorem valid2084 : node2084.valid ![1,0,5,0,0,0,0] ![5,0,5,0,0,4,3]=true := by decide +kernel
def node2085 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r170))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r172)) (.bad r236))) (.bad r235))) (.bad r171))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r203)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r205))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r206))) (.bad r172)) (.bad r235))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r236)))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r2513))) (.bad r235))) (.bad r2512))) (.bad r171)))) (.bad r233))
theorem valid2085 : node2085.valid ![1,0,5,0,1,0,0] ![5,0,5,0,5,4,3]=true := by decide +kernel
def node2086 : Tree := .branch 4 1 node2084 node2085
theorem valid2086 : node2086.valid ![1,0,5,0,0,0,0] ![5,0,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2084,valid2085⟩
def node2087 : Tree := .branch 0 1 node2083 node2086
theorem valid2087 : node2087.valid ![0,0,5,0,0,0,0] ![5,0,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2083,valid2086⟩
def node2088 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r207))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r241)) (.bad r242))) (.bad r178)) (.bad r240))) (.bad r209))) (.bad r176)) (.bad r208)))
theorem valid2088 : node2088.valid ![0,0,5,1,0,0,0] ![0,0,5,1,5,4,3]=true := by decide +kernel
def node2089 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r238))))
theorem valid2089 : node2089.valid ![1,0,5,1,0,0,0] ![5,0,5,1,0,4,3]=true := by decide +kernel
def node2090 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r241)) (.bad r242))) (.bad r178)) (.bad r240))) (.bad r209))) (.branch 4 5 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r141)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r178)) (.bad r210)) (.bad r241))) (.bad r240))) (.bad r209))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r239)))) (.bad r2515))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r240)) (.bad r242)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r210))) (.bad r241))) (.bad r209)) (.bad r2516)))) (.bad r2014))) (.bad r176)) (.bad r208))
theorem valid2090 : node2090.valid ![1,0,5,1,1,0,0] ![5,0,5,1,5,4,3]=true := by decide +kernel
def node2091 : Tree := .branch 4 1 node2089 node2090
theorem valid2091 : node2091.valid ![1,0,5,1,0,0,0] ![5,0,5,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2089,valid2090⟩
def node2092 : Tree := .branch 0 1 node2088 node2091
theorem valid2092 : node2092.valid ![0,0,5,1,0,0,0] ![5,0,5,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2088,valid2091⟩
def node2093 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r145))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r215))) (.bad r247))) (.bad r214)) (.bad r246))) (.bad r244)))
theorem valid2093 : node2093.valid ![0,0,5,2,0,0,0] ![0,0,5,2,4,3,2]=true := by decide +kernel
def node2094 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r181))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r215))) (.bad r247))) (.bad r214)) (.bad r246))) (.bad r244))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r247)) (.bad r2015))) (.bad r214)) (.bad r246))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r247))) (.branch 4 3 (.branch 6 1 .skip (.bad r245)) (.bad r2015))) (.bad r214)) (.bad r246)))) (.bad r244))))
theorem valid2094 : node2094.valid ![1,0,5,2,0,0,0] ![5,0,5,2,4,3,2]=true := by decide +kernel
def node2095 : Tree := .branch 0 1 node2093 node2094
theorem valid2095 : node2095.valid ![0,0,5,2,0,0,0] ![5,0,5,2,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2093,valid2094⟩
def node2096 : Tree := (.branch 0 1 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r248))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r218))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r251))) (.bad r250))) (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r248))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r218)) (.bad r220)))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r251))) (.bad r250))) (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r217))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r220))) (.bad r2017))) (.bad r250)) (.bad r2016))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2017))) (.branch 6 1 (.branch 4 3 .skip (.bad r220)) (.bad r251))) (.bad r250)) (.bad r2016))))))
theorem valid2096 : node2096.valid ![0,0,5,3,0,0,0] ![5,0,5,3,3,2,2]=true := by decide +kernel
def node2097 : Tree := (.branch 3 5 (.branch 5 1 .skip (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r222))) (.bad r254))) (.branch 5 2 (.branch 3 6 (.branch 4 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r257)) (.bad r258))) (.branch 6 1 (.branch 4 2 (.branch 3 7 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r228))) (.branch 5 1 (.branch 3 8 .skip (.branch 4 1 (.branch 3 9 .skip (.row 0)) (.bad r200))) (.bad r231))) (.bad r229)) (.bad r259))) (.bad r256)))
theorem valid2097 : node2097.valid ![0,0,5,4,0,0,0] ![0,0,5,9,2,2,1]=true := by decide +kernel
def node2098 : Tree := (.branch 3 5 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r223))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r188)) (.bad r222))) (.bad r224))) (.branch 4 2 (.branch 5 2 (.branch 3 6 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r226))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 4 1 .skip (.bad r200))) (.bad r259)) (.bad r1457))) (.bad r256)) (.bad r1456)))
theorem valid2098 : node2098.valid ![1,0,5,4,0,0,0] ![1,0,5,8,2,2,1]=true := by decide +kernel
def node2099 : Tree := (.branch 3 8 (.branch 0 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r254)))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r2018))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 7 .skip (.branch 6 1 .skip (.bad r230))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r1457))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r1455)) (.bad r257)) (.bad r258))) (.bad r256)) (.bad r1456))) (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r254)))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r2018))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r259))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r1457))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r1455)) (.bad r257)) (.bad r258))) (.bad r256)) (.bad r1456)))) (.bad r2019))
theorem valid2099 : node2099.valid ![2,0,5,4,0,0,0] ![5,0,5,8,2,2,1]=true := by decide +kernel
def node2100 : Tree := .branch 0 2 node2098 node2099
theorem valid2100 : node2100.valid ![1,0,5,4,0,0,0] ![5,0,5,8,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2098,valid2099⟩
def node2101 : Tree := (.bad r1454)
theorem valid2101 : node2101.valid ![1,0,5,9,0,0,0] ![5,0,5,9,2,2,1]=true := by decide +kernel
def node2102 : Tree := .branch 3 9 node2100 node2101
theorem valid2102 : node2102.valid ![1,0,5,4,0,0,0] ![5,0,5,9,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2100,valid2101⟩
def node2103 : Tree := .branch 0 1 node2097 node2102
theorem valid2103 : node2103.valid ![0,0,5,4,0,0,0] ![5,0,5,9,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2097,valid2102⟩
def node2104 : Tree := (.bad r255)
theorem valid2104 : node2104.valid ![0,0,5,4,3,0,0] ![5,0,5,9,3,2,1]=true := by decide +kernel
def node2105 : Tree := .branch 4 3 node2103 node2104
theorem valid2105 : node2105.valid ![0,0,5,4,0,0,0] ![5,0,5,9,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2103,valid2104⟩
def node2106 : Tree := (.bad r253)
theorem valid2106 : node2106.valid ![0,0,5,4,0,0,2] ![5,0,5,9,3,2,2]=true := by decide +kernel
def node2107 : Tree := .branch 6 2 node2105 node2106
theorem valid2107 : node2107.valid ![0,0,5,4,0,0,0] ![5,0,5,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2105,valid2106⟩
def node2108 : Tree := .branch 3 4 node2096 node2107
theorem valid2108 : node2108.valid ![0,0,5,3,0,0,0] ![5,0,5,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2096,valid2107⟩
def node2109 : Tree := (.bad r252)
theorem valid2109 : node2109.valid ![0,0,5,3,4,0,0] ![5,0,5,9,4,2,2]=true := by decide +kernel
def node2110 : Tree := .branch 4 4 node2108 node2109
theorem valid2110 : node2110.valid ![0,0,5,3,0,0,0] ![5,0,5,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2108,valid2109⟩
def node2111 : Tree := (.bad r249)
theorem valid2111 : node2111.valid ![0,0,5,3,0,3,0] ![5,0,5,9,4,3,2]=true := by decide +kernel
def node2112 : Tree := .branch 5 3 node2110 node2111
theorem valid2112 : node2112.valid ![0,0,5,3,0,0,0] ![5,0,5,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2110,valid2111⟩
def node2113 : Tree := .branch 3 3 node2095 node2112
theorem valid2113 : node2113.valid ![0,0,5,2,0,0,0] ![5,0,5,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2095,valid2112⟩
def node2114 : Tree := (.bad r216)
theorem valid2114 : node2114.valid ![0,0,5,2,5,0,0] ![5,0,5,9,5,3,2]=true := by decide +kernel
def node2115 : Tree := .branch 4 5 node2113 node2114
theorem valid2115 : node2115.valid ![0,0,5,2,0,0,0] ![5,0,5,9,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2113,valid2114⟩
def node2116 : Tree := (.bad r212)
theorem valid2116 : node2116.valid ![0,0,5,2,0,4,0] ![5,0,5,9,5,4,2]=true := by decide +kernel
def node2117 : Tree := .branch 5 4 node2115 node2116
theorem valid2117 : node2117.valid ![0,0,5,2,0,0,0] ![5,0,5,9,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2115,valid2116⟩
def node2118 : Tree := (.bad r243)
theorem valid2118 : node2118.valid ![0,0,5,2,0,0,3] ![5,0,5,9,5,4,3]=true := by decide +kernel
def node2119 : Tree := .branch 6 3 node2117 node2118
theorem valid2119 : node2119.valid ![0,0,5,2,0,0,0] ![5,0,5,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2117,valid2118⟩
def node2120 : Tree := .branch 3 2 node2092 node2119
theorem valid2120 : node2120.valid ![0,0,5,1,0,0,0] ![5,0,5,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2092,valid2119⟩
def node2121 : Tree := .branch 3 1 node2087 node2120
theorem valid2121 : node2121.valid ![0,0,5,0,0,0,0] ![5,0,5,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2087,valid2120⟩
def node2122 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r205))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r400))) (.bad r235))) (.bad r171)) (.bad r399))) (.bad r233)))
theorem valid2122 : node2122.valid ![0,1,5,0,0,0,0] ![0,1,5,0,5,4,3]=true := by decide +kernel
def node2123 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r133)) (.bad r169))) (.bad r232))))
theorem valid2123 : node2123.valid ![1,1,5,0,0,0,0] ![5,1,5,0,0,4,3]=true := by decide +kernel
def node2124 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r234))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r236)))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r400))) (.bad r235))) (.bad r171)) (.bad r399))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r203)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r204))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r236))) (.bad r2076))) (.bad r235)) (.bad r2075))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r2076))) (.branch 6 1 (.branch 4 5 .skip (.bad r236)) (.bad r400))) (.bad r235)) (.bad r2075)))) (.bad r171)) (.bad r399)))) (.bad r233))
theorem valid2124 : node2124.valid ![1,1,5,0,1,0,0] ![5,1,5,0,5,4,3]=true := by decide +kernel
def node2125 : Tree := .branch 4 1 node2123 node2124
theorem valid2125 : node2125.valid ![1,1,5,0,0,0,0] ![5,1,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2123,valid2124⟩
def node2126 : Tree := .branch 0 1 node2122 node2125
theorem valid2126 : node2126.valid ![0,1,5,0,0,0,0] ![5,1,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2122,valid2125⟩
def node2127 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r207))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r210))) (.bad r209)) (.bad r242))) (.bad r403))) (.bad r208)))
theorem valid2127 : node2127.valid ![0,1,5,1,0,0,0] ![0,1,5,1,4,3,3]=true := by decide +kernel
def node2128 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r240))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r177)) (.bad r210))) (.bad r241))) (.bad r209)) (.bad r403))) (.bad r208))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r238)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r240)) (.bad r242)))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r2078))) (.bad r403))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r240)) (.bad r242)))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r2078))) (.bad r403)))) (.bad r208)) (.bad r2077))))
theorem valid2128 : node2128.valid ![1,1,5,1,0,0,0] ![5,1,5,1,4,3,3]=true := by decide +kernel
def node2129 : Tree := .branch 0 1 node2127 node2128
theorem valid2129 : node2129.valid ![0,1,5,1,0,0,0] ![5,1,5,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2127,valid2128⟩
def node2130 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r247)) (.bad r406))) (.bad r214)) (.bad r246))) (.bad r244))) (.branch 5 3 (.branch 4 4 (.branch 3 4 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r217))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r220))) (.bad r408))) (.bad r250)) (.bad r407))) (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r223)) (.bad r254)))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r409))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.bad r410))) (.branch 3 6 (.branch 4 1 .skip (.bad r257)) (.bad r259))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r231)) (.bad r226)) (.bad r258))) (.bad r256))) (.bad r255)) (.bad r253))) (.bad r252)) (.bad r249)))
theorem valid2130 : node2130.valid ![0,1,5,2,0,0,0] ![0,1,5,7,4,3,2]=true := by decide +kernel
def node2131 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r214)) (.bad r245)) (.bad r247))) (.bad r246))) (.bad r244))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2079))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r246))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r245))) (.bad r247))) (.bad r244)) (.bad r2080))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r405))) (.bad r2079))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r246)) (.bad r406)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r245)) (.bad r2973))) (.bad r247))) (.bad r244)) (.bad r2080)))))
theorem valid2131 : node2131.valid ![1,1,5,2,0,0,0] ![5,1,5,2,3,3,2]=true := by decide +kernel
def node2132 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r408)) (.bad r1493))) (.bad r250)) (.bad r407))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r254))) (.bad r1495))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r259))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r1457))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r257)) (.bad r258)) (.bad r410))) (.bad r1456))) (.bad r255)) (.bad r253)) (.bad r1494)))
theorem valid2132 : node2132.valid ![1,1,5,3,0,0,0] ![1,1,5,7,3,2,2]=true := by decide +kernel
def node2133 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r219))) (.branch 4 2 (.branch 6 1 .skip (.bad r251)) (.bad r1493))) (.bad r250)) (.bad r407))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3632))) (.bad r408))) (.branch 4 2 (.branch 6 1 .skip (.bad r251)) (.bad r1493))) (.bad r250)) (.bad r407))))
theorem valid2133 : node2133.valid ![2,1,5,3,0,0,0] ![5,1,5,3,3,2,2]=true := by decide +kernel
def node2134 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 5 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r254))) (.bad r1495))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r259))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r1457))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r257)) (.bad r258)) (.bad r410))) (.bad r1456))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1495))) (.branch 6 1 (.branch 4 1 .skip (.branch 4 2 (.branch 0 5 .skip (.bad r3633)) (.bad r254))) (.bad r409))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 5 .skip (.branch 3 7 .skip (.bad r2911))) (.branch 3 6 (.branch 0 5 .skip (.bad r3634)) (.bad r259))) (.branch 0 4 (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r1457)) (.bad r2976))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r257)) (.bad r258)) (.bad r410))) (.bad r1456)))) (.bad r255)) (.bad r253)) (.bad r1494))
theorem valid2134 : node2134.valid ![2,1,5,4,0,0,0] ![5,1,5,7,3,2,2]=true := by decide +kernel
def node2135 : Tree := .branch 3 4 node2133 node2134
theorem valid2135 : node2135.valid ![2,1,5,3,0,0,0] ![5,1,5,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2133,valid2134⟩
def node2136 : Tree := .branch 0 2 node2132 node2135
theorem valid2136 : node2136.valid ![1,1,5,3,0,0,0] ![5,1,5,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2132,valid2135⟩
def node2137 : Tree := (.bad r249)
theorem valid2137 : node2137.valid ![1,1,5,3,0,3,0] ![5,1,5,7,3,3,2]=true := by decide +kernel
def node2138 : Tree := .branch 5 3 node2136 node2137
theorem valid2138 : node2138.valid ![1,1,5,3,0,0,0] ![5,1,5,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2136,valid2137⟩
def node2139 : Tree := .branch 3 3 node2131 node2138
theorem valid2139 : node2139.valid ![1,1,5,2,0,0,0] ![5,1,5,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2131,valid2138⟩
def node2140 : Tree := (.bad r1492)
theorem valid2140 : node2140.valid ![1,1,5,2,4,0,0] ![5,1,5,7,4,3,2]=true := by decide +kernel
def node2141 : Tree := .branch 4 4 node2139 node2140
theorem valid2141 : node2141.valid ![1,1,5,2,0,0,0] ![5,1,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2139,valid2140⟩
def node2142 : Tree := .branch 0 1 node2130 node2141
theorem valid2142 : node2142.valid ![0,1,5,2,0,0,0] ![5,1,5,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2130,valid2141⟩
def node2143 : Tree := (.bad r243)
theorem valid2143 : node2143.valid ![0,1,5,2,0,0,3] ![5,1,5,7,4,3,3]=true := by decide +kernel
def node2144 : Tree := .branch 6 3 node2142 node2143
theorem valid2144 : node2144.valid ![0,1,5,2,0,0,0] ![5,1,5,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2142,valid2143⟩
def node2145 : Tree := .branch 3 2 node2129 node2144
theorem valid2145 : node2145.valid ![0,1,5,1,0,0,0] ![5,1,5,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2129,valid2144⟩
def node2146 : Tree := (.bad r404)
theorem valid2146 : node2146.valid ![0,1,5,1,5,0,0] ![5,1,5,7,5,3,3]=true := by decide +kernel
def node2147 : Tree := .branch 4 5 node2145 node2146
theorem valid2147 : node2147.valid ![0,1,5,1,0,0,0] ![5,1,5,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2145,valid2146⟩
def node2148 : Tree := (.bad r401)
theorem valid2148 : node2148.valid ![0,1,5,1,0,4,0] ![5,1,5,7,5,4,3]=true := by decide +kernel
def node2149 : Tree := .branch 5 4 node2147 node2148
theorem valid2149 : node2149.valid ![0,1,5,1,0,0,0] ![5,1,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2147,valid2148⟩
def node2150 : Tree := .branch 3 1 node2126 node2149
theorem valid2150 : node2150.valid ![0,1,5,0,0,0,0] ![5,1,5,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2126,valid2149⟩
def node2151 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r521))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r204))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r236))) (.bad r524))) (.bad r235)) (.bad r523))) (.bad r399))) (.bad r233)) (.bad r522)))
theorem valid2151 : node2151.valid ![0,2,5,0,0,0,0] ![0,2,5,0,5,4,3]=true := by decide +kernel
def node2152 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 0 2 (.branch 5 4 .skip (.bad r169)) (.bad r2128))) (.bad r521))) (.bad r232))))
theorem valid2152 : node2152.valid ![1,2,5,0,0,0,0] ![5,2,5,0,0,4,3]=true := by decide +kernel
def node2153 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r524)) (.bad r1530))) (.bad r235)) (.bad r523))) (.bad r399))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.bad r203)) (.bad r2129)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r206))) (.branch 4 4 (.branch 6 1 .skip (.bad r400)) (.bad r1530))) (.bad r235)) (.bad r523))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r234)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r3046))) (.bad r524))) (.branch 4 4 (.branch 6 1 .skip (.bad r400)) (.bad r1530))) (.bad r235)) (.bad r523)))) (.bad r399)))) (.bad r233)) (.bad r522))
theorem valid2153 : node2153.valid ![1,2,5,0,1,0,0] ![5,2,5,0,5,4,3]=true := by decide +kernel
def node2154 : Tree := .branch 4 1 node2152 node2153
theorem valid2154 : node2154.valid ![1,2,5,0,0,0,0] ![5,2,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2152,valid2153⟩
def node2155 : Tree := .branch 0 1 node2151 node2154
theorem valid2155 : node2155.valid ![0,2,5,0,0,0,0] ![5,2,5,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2151,valid2154⟩
def node2156 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r402))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r240)) (.bad r242)))) (.branch 5 1 (.branch 4 4 .skip (.bad r241)) (.bad r526))) (.bad r403))) (.bad r208)) (.bad r525)))
theorem valid2156 : node2156.valid ![0,2,5,1,0,0,0] ![0,2,5,1,4,3,3]=true := by decide +kernel
def node2157 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r238)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r239))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r242))) (.bad r1532))) (.bad r403)) (.bad r1531))) (.bad r208)) (.bad r525))) (.branch 6 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r238)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r242))) (.bad r1532))) (.bad r403)) (.bad r1531))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r239)) (.bad r402)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1532))) (.branch 6 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r242)) (.bad r3048))) (.bad r526))) (.bad r403)) (.bad r1531)))) (.bad r525))) (.bad r2130)))
theorem valid2157 : node2157.valid ![1,2,5,1,0,0,0] ![5,2,5,1,4,3,3]=true := by decide +kernel
def node2158 : Tree := .branch 0 1 node2156 node2157
theorem valid2158 : node2158.valid ![0,2,5,1,0,0,0] ![5,2,5,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2156,valid2157⟩
def node2159 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r527))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r213))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r247))) (.branch 4 3 (.branch 6 1 .skip (.bad r245)) (.bad r406))) (.bad r246))) (.bad r244)) (.bad r528))) (.branch 5 3 (.branch 4 4 (.branch 4 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r248)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r250)) (.bad r251)) (.bad r408))) (.bad r407))) (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad r530))) (.branch 5 1 (.branch 4 2 .skip (.bad r224)) (.bad r409))) (.branch 6 1 (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 6 .skip (.bad r520))) (.branch 3 6 (.branch 5 1 .skip (.bad r258)) (.bad r410))) (.bad r256)) (.bad r519)) (.bad r531))) (.bad r253))) (.bad r529)) (.bad r252)) (.bad r249)))
theorem valid2159 : node2159.valid ![0,2,5,2,0,0,0] ![0,2,5,7,4,3,2]=true := by decide +kernel

end
end Profile60

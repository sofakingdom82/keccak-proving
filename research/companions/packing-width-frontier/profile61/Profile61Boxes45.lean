import Profile61Boxes44
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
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
import Profile61Rows6
import Profile61Rows7
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4050 : Tree := (.bad r935)
theorem valid4050 : node4050.valid ![1,3,3,4,0,3,0,0] ![5,3,3,8,3,3,2,1]=true := by decide +kernel
def node4051 : Tree := .branch 5 3 node4049 node4050
theorem valid4051 : node4051.valid ![1,3,3,4,0,0,0,0] ![5,3,3,8,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4049,valid4050⟩
def node4052 : Tree := (.bad r1148)
theorem valid4052 : node4052.valid ![1,3,3,4,0,0,0,2] ![5,3,3,8,3,3,2,2]=true := by decide +kernel
def node4053 : Tree := .branch 7 2 node4051 node4052
theorem valid4053 : node4053.valid ![1,3,3,4,0,0,0,0] ![5,3,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4051,valid4052⟩
def node4054 : Tree := .branch 3 4 node4038 node4053
theorem valid4054 : node4054.valid ![1,3,3,3,0,0,0,0] ![5,3,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4038,valid4053⟩
def node4055 : Tree := .branch 0 1 node4033 node4054
theorem valid4055 : node4055.valid ![0,3,3,3,0,0,0,0] ![5,3,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4033,valid4054⟩
def node4056 : Tree := (.bad r1147)
theorem valid4056 : node4056.valid ![0,3,3,3,4,0,0,0] ![5,3,3,8,4,3,2,2]=true := by decide +kernel
def node4057 : Tree := .branch 4 4 node4055 node4056
theorem valid4057 : node4057.valid ![0,3,3,3,0,0,0,0] ![5,3,3,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4055,valid4056⟩
def node4058 : Tree := (.bad r394)
theorem valid4058 : node4058.valid ![0,3,3,3,5,0,0,0] ![5,3,3,8,5,3,2,2]=true := by decide +kernel
def node4059 : Tree := .branch 4 5 node4057 node4058
theorem valid4059 : node4059.valid ![0,3,3,3,0,0,0,0] ![5,3,3,8,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4057,valid4058⟩
def node4060 : Tree := (.bad r930)
theorem valid4060 : node4060.valid ![0,3,3,3,0,0,3,0] ![5,3,3,8,5,3,3,2]=true := by decide +kernel
def node4061 : Tree := .branch 6 3 node4059 node4060
theorem valid4061 : node4061.valid ![0,3,3,3,0,0,0,0] ![5,3,3,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4059,valid4060⟩
def node4062 : Tree := .branch 3 3 node4030 node4061
theorem valid4062 : node4062.valid ![0,3,3,2,0,0,0,0] ![5,3,3,8,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4030,valid4061⟩
def node4063 : Tree := (.bad r1140)
theorem valid4063 : node4063.valid ![0,3,3,2,0,4,0,0] ![5,3,3,8,5,4,3,2]=true := by decide +kernel
def node4064 : Tree := .branch 5 4 node4062 node4063
theorem valid4064 : node4064.valid ![0,3,3,2,0,0,0,0] ![5,3,3,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4062,valid4063⟩
def node4065 : Tree := (.bad r377)
theorem valid4065 : node4065.valid ![0,3,3,2,0,0,0,3] ![5,3,3,8,5,4,3,3]=true := by decide +kernel
def node4066 : Tree := .branch 7 3 node4064 node4065
theorem valid4066 : node4066.valid ![0,3,3,2,0,0,0,0] ![5,3,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4064,valid4065⟩
def node4067 : Tree := .branch 3 2 node4015 node4066
theorem valid4067 : node4067.valid ![0,3,3,1,0,0,0,0] ![5,3,3,8,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4015,valid4066⟩
def node4068 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r1354))) (.bad r368)) (.bad r1353))) (.bad r225)) (.bad r1132)))
theorem valid4068 : node4068.valid ![0,4,3,1,0,0,0,0] ![0,4,3,1,0,4,3,3]=true := by decide +kernel
def node4069 : Tree := (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1134))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r1356))) (.bad r1135))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1358))) (.branch 4 4 (.branch 5 1 .skip (.bad r923)) (.bad r1138))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r1137))) (.bad r922))) (.bad r1136)) (.bad r1357))) (.bad r920)) (.bad r303)) (.bad r1355))
theorem valid4069 : node4069.valid ![0,4,3,1,1,0,0,0] ![0,4,3,1,5,4,3,3]=true := by decide +kernel
def node4070 : Tree := .branch 4 1 node4068 node4069
theorem valid4070 : node4070.valid ![0,4,3,1,0,0,0,0] ![0,4,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4068,valid4069⟩
def node4071 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1354)) (.bad r2869))) (.bad r368)) (.bad r1353))) (.bad r225)) (.bad r1132))) (.branch 7 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r227))) (.branch 5 3 (.branch 7 1 .skip (.bad r1133)) (.bad r2869))) (.bad r368)) (.bad r1353))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r5676))) (.bad r1354))) (.branch 5 3 (.branch 7 1 .skip (.bad r1133)) (.bad r2869))) (.bad r368)) (.bad r1353)))) (.bad r1132))) (.bad r3940)))
theorem valid4071 : node4071.valid ![1,4,3,1,0,0,0,0] ![5,4,3,1,0,4,3,3]=true := by decide +kernel
def node4072 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r2871))) (.bad r1135)) (.bad r2870))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r2872))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1138))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r2785))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r923)) (.bad r1137)) (.bad r1358))) (.bad r922)) (.bad r2784))) (.bad r1136)) (.bad r1357)))
theorem valid4072 : node4072.valid ![1,4,3,1,1,0,0,0] ![1,4,3,1,5,3,2,2]=true := by decide +kernel
def node4073 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r2871))) (.bad r1135)) (.bad r2870))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2871))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r371)) (.bad r5677))) (.bad r1356))) (.bad r1135)) (.bad r2870))))
theorem valid4073 : node4073.valid ![2,4,3,1,1,0,0,0] ![5,4,3,1,1,3,2,2]=true := by decide +kernel
def node4074 : Tree := (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r2872))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1138))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r2785))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r923)) (.bad r1137)) (.bad r1358))) (.bad r922)) (.bad r2784)))
theorem valid4074 : node4074.valid ![2,4,3,1,2,0,0,0] ![2,4,3,1,5,2,2,1]=true := by decide +kernel
def node4075 : Tree := (.branch 4 5 (.branch 7 1 (.branch 0 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1137))) (.branch 5 1 (.branch 6 1 .skip (.bad r2785)) (.bad r1358))) (.bad r922)) (.bad r2784))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r2784)) (.bad r1358)))) (.branch 5 1 (.branch 4 4 .skip (.bad r2785)) (.bad r5681))) (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r1358))) (.bad r6906))) (.bad r6905))) (.bad r5679))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r373)) (.bad r923)) (.bad r5680))) (.bad r1138)) (.bad r2872))) (.bad r4720))
theorem valid4075 : node4075.valid ![3,4,3,1,2,0,0,0] ![5,4,3,1,5,2,2,1]=true := by decide +kernel
def node4076 : Tree := .branch 0 3 node4074 node4075
theorem valid4076 : node4076.valid ![2,4,3,1,2,0,0,0] ![5,4,3,1,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4074,valid4075⟩
def node4077 : Tree := (.bad r1136)
theorem valid4077 : node4077.valid ![2,4,3,1,2,3,0,0] ![5,4,3,1,5,3,2,1]=true := by decide +kernel
def node4078 : Tree := .branch 5 3 node4076 node4077
theorem valid4078 : node4078.valid ![2,4,3,1,2,0,0,0] ![5,4,3,1,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4076,valid4077⟩
def node4079 : Tree := (.bad r1357)
theorem valid4079 : node4079.valid ![2,4,3,1,2,0,0,2] ![5,4,3,1,5,3,2,2]=true := by decide +kernel
def node4080 : Tree := .branch 7 2 node4078 node4079
theorem valid4080 : node4080.valid ![2,4,3,1,2,0,0,0] ![5,4,3,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4078,valid4079⟩
def node4081 : Tree := .branch 4 2 node4073 node4080
theorem valid4081 : node4081.valid ![2,4,3,1,1,0,0,0] ![5,4,3,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4073,valid4080⟩
def node4082 : Tree := .branch 0 2 node4072 node4081
theorem valid4082 : node4082.valid ![1,4,3,1,1,0,0,0] ![5,4,3,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4072,valid4081⟩
def node4083 : Tree := (.bad r920)
theorem valid4083 : node4083.valid ![1,4,3,1,1,4,0,0] ![5,4,3,1,5,4,2,2]=true := by decide +kernel
def node4084 : Tree := .branch 5 4 node4082 node4083
theorem valid4084 : node4084.valid ![1,4,3,1,1,0,0,0] ![5,4,3,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4082,valid4083⟩
def node4085 : Tree := (.bad r303)
theorem valid4085 : node4085.valid ![1,4,3,1,1,0,0,3] ![5,4,3,1,5,4,2,3]=true := by decide +kernel
def node4086 : Tree := .branch 7 3 node4084 node4085
theorem valid4086 : node4086.valid ![1,4,3,1,1,0,0,0] ![5,4,3,1,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4084,valid4085⟩
def node4087 : Tree := (.bad r1355)
theorem valid4087 : node4087.valid ![1,4,3,1,1,0,3,0] ![5,4,3,1,5,4,3,3]=true := by decide +kernel
def node4088 : Tree := .branch 6 3 node4086 node4087
theorem valid4088 : node4088.valid ![1,4,3,1,1,0,0,0] ![5,4,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4086,valid4087⟩
def node4089 : Tree := .branch 4 1 node4071 node4088
theorem valid4089 : node4089.valid ![1,4,3,1,0,0,0,0] ![5,4,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4071,valid4088⟩
def node4090 : Tree := .branch 0 1 node4070 node4089
theorem valid4090 : node4090.valid ![0,4,3,1,0,0,0,0] ![5,4,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4070,valid4089⟩
def node4091 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r1133)) (.bad r1354))) (.bad r1353))) (.bad r1132))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1562))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r1356))) (.bad r1135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r921))) (.bad r1564))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1138))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r1542))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r923)) (.bad r1137)) (.bad r1358))) (.bad r1541))) (.bad r1136)) (.bad r1357)) (.bad r1563))) (.bad r1355)))
theorem valid4091 : node4091.valid ![0,5,3,1,0,0,0,0] ![0,5,3,1,5,3,3,2]=true := by decide +kernel
def node4092 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1756))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r1133))) (.bad r1354))) (.bad r1132)) (.bad r1757))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1736))) (.branch 5 2 (.branch 7 1 .skip (.bad r1356)) (.bad r1562))) (.bad r1135)) (.bad r1735))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1358)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1138)) (.bad r1564))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r921)) (.bad r1137))) (.bad r1542)) (.bad r1737))) (.bad r1136)) (.bad r1357)) (.bad r1563))) (.bad r1355)))
theorem valid4092 : node4092.valid ![0,6,3,1,0,0,0,0] ![0,6,3,1,4,3,3,2]=true := by decide +kernel
def node4093 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1946))) (.bad r1756))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r1133))) (.bad r1354))) (.bad r1132)) (.bad r1757))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1946)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2393))) (.bad r2173))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1734)) (.bad r2392))) (.bad r2171))) (.bad r1757)) (.bad r2172))) (.bad r2170)))
theorem valid4093 : node4093.valid ![0,7,3,1,0,0,0,0] ![0,10,3,1,0,3,3,2]=true := by decide +kernel
def node4094 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1356))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r1562))) (.bad r1135)) (.bad r1735))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1970))) (.branch 4 3 (.branch 7 1 .skip (.bad r1737)) (.bad r1971))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1358)) (.bad r1564)) (.bad r1968))) (.bad r1357)) (.bad r1563)) (.bad r1969)))
theorem valid4094 : node4094.valid ![0,7,3,1,1,0,0,0] ![0,7,3,1,4,2,2,2]=true := by decide +kernel
def node4095 : Tree := (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r1562)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1968))) (.branch 5 1 (.branch 6 1 .skip (.bad r1971)) (.bad r2176))) (.bad r1563)) (.bad r1969))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1969)) (.bad r2176)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1971)) (.bad r2396))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2563))) (.branch 4 2 (.branch 6 1 .skip (.bad r2396)) (.bad r2564))) (.bad r2562))) (.bad r2394))) (.branch 6 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2395))) (.branch 1 9 (.branch 5 1 .skip (.bad r1564)) (.bad r2397))) (.bad r1736)) (.bad r1970)) (.bad r2175))) (.bad r2177)) (.bad r2174))
theorem valid4095 : node4095.valid ![0,8,3,1,1,0,0,0] ![0,10,3,1,4,2,2,2]=true := by decide +kernel
def node4096 : Tree := .branch 1 8 node4094 node4095
theorem valid4096 : node4096.valid ![0,7,3,1,1,0,0,0] ![0,10,3,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4094,valid4095⟩
def node4097 : Tree := (.bad r1355)
theorem valid4097 : node4097.valid ![0,7,3,1,1,0,3,0] ![0,10,3,1,4,2,3,2]=true := by decide +kernel
def node4098 : Tree := .branch 6 3 node4096 node4097
theorem valid4098 : node4098.valid ![0,7,3,1,1,0,0,0] ![0,10,3,1,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4096,valid4097⟩
def node4099 : Tree := (.bad r1967)
theorem valid4099 : node4099.valid ![0,7,3,1,1,3,0,0] ![0,10,3,1,4,3,3,2]=true := by decide +kernel
def node4100 : Tree := .branch 5 3 node4098 node4099
theorem valid4100 : node4100.valid ![0,7,3,1,1,0,0,0] ![0,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4098,valid4099⟩
def node4101 : Tree := .branch 4 1 node4093 node4100
theorem valid4101 : node4101.valid ![0,7,3,1,0,0,0,0] ![0,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4093,valid4100⟩
def node4102 : Tree := .branch 1 7 node4092 node4101
theorem valid4102 : node4102.valid ![0,6,3,1,0,0,0,0] ![0,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4092,valid4101⟩
def node4103 : Tree := (.bad r1758)
theorem valid4103 : node4103.valid ![0,6,3,1,5,0,0,0] ![0,10,3,1,5,3,3,2]=true := by decide +kernel
def node4104 : Tree := .branch 4 5 node4102 node4103
theorem valid4104 : node4104.valid ![0,6,3,1,0,0,0,0] ![0,10,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4102,valid4103⟩
def node4105 : Tree := .branch 1 6 node4091 node4104
theorem valid4105 : node4105.valid ![0,5,3,1,0,0,0,0] ![0,10,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4091,valid4104⟩
def node4106 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r1133)) (.bad r1354))) (.bad r1353))) (.bad r1132))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r305))) (.branch 5 2 (.branch 7 1 .skip (.bad r1356)) (.bad r1562))) (.bad r1135)) (.bad r2870))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1358)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1138)) (.bad r1564))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r921)) (.bad r1137))) (.bad r1542)) (.bad r2872))) (.bad r1136)) (.bad r1357)) (.bad r1563))) (.bad r1355)))
theorem valid4106 : node4106.valid ![1,5,3,1,0,0,0,0] ![1,5,3,1,4,3,3,2]=true := by decide +kernel
def node4107 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1133))) (.branch 6 1 (.branch 7 1 .skip (.bad r1354)) (.bad r2869))) (.bad r368)) (.bad r1353))) (.bad r1132))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 0 4 (.branch 6 3 .skip (.bad r300)) (.bad r5897))) (.bad r2969)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1133))) (.branch 6 1 (.branch 7 1 .skip (.bad r1354)) (.bad r2869))) (.bad r368)) (.bad r1353))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r2869)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1354)) (.bad r5900))) (.branch 6 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r2869))) (.bad r7026))) (.bad r7025))) (.bad r5899))) (.bad r1132))))
theorem valid4107 : node4107.valid ![2,5,3,1,0,0,0,0] ![5,5,3,1,0,3,3,2]=true := by decide +kernel
def node4108 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2871))) (.branch 5 2 (.branch 7 1 .skip (.bad r1356)) (.bad r1562))) (.bad r1135)) (.bad r2870))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1358)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1138)) (.bad r1564))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r921)) (.bad r1137))) (.bad r1542)) (.bad r2872))) (.bad r1136)) (.bad r1357)) (.bad r1563)))
theorem valid4108 : node4108.valid ![2,5,3,1,1,0,0,0] ![2,5,3,1,4,3,2,2]=true := by decide +kernel
def node4109 : Tree := (.branch 5 3 (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1356))) (.branch 6 1 (.branch 7 1 .skip (.bad r2871)) (.bad r1562))) (.bad r1135)) (.bad r2870))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2870)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1134)) (.bad r1356))) (.bad r2871))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r2870)) (.bad r1562)))) (.branch 6 1 (.branch 5 2 .skip (.bad r2871)) (.bad r7027)))) (.bad r5901))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r1541)) (.bad r5902))) (.bad r1358))) (.branch 4 3 (.branch 5 1 .skip (.bad r1564)) (.bad r4796))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1542)) (.bad r5903))) (.bad r2872)) (.bad r4795))) (.bad r1357)) (.bad r1563))) (.bad r4794))
theorem valid4109 : node4109.valid ![3,5,3,1,1,0,0,0] ![5,5,3,1,4,3,2,2]=true := by decide +kernel
def node4110 : Tree := .branch 0 3 node4108 node4109
theorem valid4110 : node4110.valid ![2,5,3,1,1,0,0,0] ![5,5,3,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4108,valid4109⟩
def node4111 : Tree := (.bad r1355)
theorem valid4111 : node4111.valid ![2,5,3,1,1,0,3,0] ![5,5,3,1,4,3,3,2]=true := by decide +kernel
def node4112 : Tree := .branch 6 3 node4110 node4111
theorem valid4112 : node4112.valid ![2,5,3,1,1,0,0,0] ![5,5,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4110,valid4111⟩
def node4113 : Tree := .branch 4 1 node4107 node4112
theorem valid4113 : node4113.valid ![2,5,3,1,0,0,0,0] ![5,5,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4107,valid4112⟩
def node4114 : Tree := .branch 0 2 node4106 node4113
theorem valid4114 : node4114.valid ![1,5,3,1,0,0,0,0] ![5,5,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4106,valid4113⟩
def node4115 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1756))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r1133))) (.bad r1354))) (.bad r1132)) (.bad r1757))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1356))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r1562))) (.bad r1135)) (.bad r1735))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1358)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1564)) (.bad r3115))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1542)) (.bad r1737)) (.bad r3114))) (.bad r1357)) (.bad r1563))) (.bad r1355)) (.bad r3113)))
theorem valid4115 : node4115.valid ![1,6,3,1,0,0,0,0] ![1,6,3,1,4,3,3,2]=true := by decide +kernel
def node4116 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1946)) (.bad r1756)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1354)) (.bad r3242))) (.bad r1757))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2561)) (.bad r1946))) (.bad r1756))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2393))) (.bad r2173))) (.branch 5 2 (.branch 7 1 .skip (.bad r2171)) (.bad r3360))) (.bad r1757)) (.bad r2172))))
theorem valid4116 : node4116.valid ![1,7,3,1,0,0,0,0] ![1,10,3,1,0,3,2,2]=true := by decide +kernel
def node4117 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1134)) (.bad r1356))) (.bad r1736))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1970))) (.branch 4 3 (.branch 7 1 .skip (.bad r1737)) (.bad r1971))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1564)) (.bad r1968)) (.bad r3244))) (.bad r1563)) (.bad r1969))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2562))) (.branch 5 2 (.branch 1 10 .skip (.bad r2564)) (.bad r1969))) (.bad r2176))) (.branch 5 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1970)) (.bad r2397))) (.bad r3362))) (.branch 7 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2396))) (.branch 1 9 (.branch 5 1 .skip (.bad r1968)) (.bad r3451))) (.bad r1562)) (.bad r1971)) (.bad r2175))) (.bad r2177)) (.bad r3361))) (.bad r1967)) (.bad r3243))
theorem valid4117 : node4117.valid ![1,7,3,1,1,0,0,0] ![1,10,3,1,4,3,2,2]=true := by decide +kernel
def node4118 : Tree := .branch 4 1 node4116 node4117
theorem valid4118 : node4118.valid ![1,7,3,1,0,0,0,0] ![1,10,3,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4116,valid4117⟩
def node4119 : Tree := (.bad r3241)
theorem valid4119 : node4119.valid ![1,7,3,1,0,0,3,0] ![1,10,3,1,4,3,3,2]=true := by decide +kernel
def node4120 : Tree := .branch 6 3 node4118 node4119
theorem valid4120 : node4120.valid ![1,7,3,1,0,0,0,0] ![1,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4118,valid4119⟩
def node4121 : Tree := .branch 1 7 node4115 node4120
theorem valid4121 : node4121.valid ![1,6,3,1,0,0,0,0] ![1,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4115,valid4120⟩
def node4122 : Tree := (.branch 1 7 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r2969))) (.bad r1756))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r1133))) (.bad r1354))) (.bad r1132)) (.bad r1757))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1946)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r2393))) (.bad r4183))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1734)) (.bad r3360))) (.bad r3242))) (.bad r1757)) (.bad r4182))) (.bad r3241)))
theorem valid4122 : node4122.valid ![2,6,3,1,0,0,0,0] ![2,9,3,1,0,3,3,2]=true := by decide +kernel
def node4123 : Tree := (.branch 1 9 (.branch 6 3 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2969))) (.bad r1756))) (.branch 7 2 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1353)) (.bad r1734)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r4259))) (.bad r4985))) (.bad r4182))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r6106))) (.bad r6104)) .skip)) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r1354)) (.bad r4183)) (.bad r6105))) (.bad r4885))) (.bad r1757))) (.bad r4884)) .skip)
theorem valid4123 : node4123.valid ![3,6,3,1,0,0,0,0] ![5,9,3,1,0,3,3,2]=true := by decide +kernel
def node4124 : Tree := .branch 0 3 node4122 node4123
theorem valid4124 : node4124.valid ![2,6,3,1,0,0,0,0] ![5,9,3,1,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4122,valid4123⟩
def node4125 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1356))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r1562))) (.bad r1135)) (.bad r1735))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r3115))) (.branch 4 3 (.branch 7 1 .skip (.bad r1737)) (.bad r4110))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1358)) (.bad r1564)) (.bad r3114))) (.bad r1357)) (.bad r1563)) (.bad r4109)))
theorem valid4125 : node4125.valid ![2,6,3,1,1,0,0,0] ![2,6,3,1,4,2,2,2]=true := by decide +kernel
def node4126 : Tree := (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r1562)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1968))) (.branch 5 1 (.branch 6 1 .skip (.bad r1971)) (.bad r3244))) (.bad r1563)) (.bad r1969))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1969)) (.bad r2176)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1971)) (.bad r4260))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r3451))) (.branch 4 2 (.branch 6 1 .skip (.bad r2396)) (.bad r4336))) (.bad r3450))) (.bad r3361))) (.branch 6 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3362))) (.branch 1 8 (.branch 5 1 .skip (.bad r1564)) (.bad r4261))) (.bad r1736)) (.bad r1970)) (.bad r4184))) (.bad r4185)) (.bad r3243))
theorem valid4126 : node4126.valid ![2,7,3,1,1,0,0,0] ![2,9,3,1,4,2,2,2]=true := by decide +kernel
def node4127 : Tree := .branch 1 7 node4125 node4126
theorem valid4127 : node4127.valid ![2,6,3,1,1,0,0,0] ![2,9,3,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4125,valid4126⟩
def node4128 : Tree := (.branch 7 2 (.branch 1 9 (.branch 4 2 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3361))) (.branch 6 2 (.branch 1 8 .skip (.bad r4260)) (.bad r1735))) (.bad r1562))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.bad r1562)) (.bad r6265))) (.bad r6108))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4184)) (.bad r6107))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r1356)) (.bad r4987)) (.bad r6109))) (.bad r1134)) (.bad r1736))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4185)) (.bad r6110))) (.branch 4 3 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r4261)) (.bad r6266))) (.bad r3115))) (.branch 4 3 (.branch 7 1 (.branch 1 8 .skip (.bad r5081)) (.bad r1737)) (.bad r4110))) (.branch 4 3 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1564)) (.bad r3114)) (.bad r4887))) (.bad r1563)) (.bad r4109))) .skip) (.bad r4886))
theorem valid4128 : node4128.valid ![3,6,3,1,1,0,0,0] ![5,9,3,1,4,2,2,2]=true := by decide +kernel
def node4129 : Tree := .branch 0 3 node4127 node4128
theorem valid4129 : node4129.valid ![2,6,3,1,1,0,0,0] ![5,9,3,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4127,valid4128⟩
def node4130 : Tree := (.bad r1355)
theorem valid4130 : node4130.valid ![2,6,3,1,1,0,3,0] ![5,9,3,1,4,2,3,2]=true := by decide +kernel
def node4131 : Tree := .branch 6 3 node4129 node4130
theorem valid4131 : node4131.valid ![2,6,3,1,1,0,0,0] ![5,9,3,1,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4129,valid4130⟩
def node4132 : Tree := (.bad r3113)
theorem valid4132 : node4132.valid ![2,6,3,1,1,3,0,0] ![5,9,3,1,4,3,3,2]=true := by decide +kernel
def node4133 : Tree := .branch 5 3 node4131 node4132
theorem valid4133 : node4133.valid ![2,6,3,1,1,0,0,0] ![5,9,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4131,valid4132⟩
def node4134 : Tree := .branch 4 1 node4124 node4133
theorem valid4134 : node4134.valid ![2,6,3,1,0,0,0,0] ![5,9,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4124,valid4133⟩
def node4135 : Tree := .skip
theorem valid4135 : node4135.valid ![2,10,3,1,0,0,0,0] ![5,10,3,1,4,3,3,2]=true := by decide +kernel
def node4136 : Tree := .branch 1 10 node4134 node4135
theorem valid4136 : node4136.valid ![2,6,3,1,0,0,0,0] ![5,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4134,valid4135⟩
def node4137 : Tree := .branch 0 2 node4121 node4136
theorem valid4137 : node4137.valid ![1,6,3,1,0,0,0,0] ![5,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4121,valid4136⟩
def node4138 : Tree := .branch 1 6 node4114 node4137
theorem valid4138 : node4138.valid ![1,5,3,1,0,0,0,0] ![5,10,3,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4114,valid4137⟩
def node4139 : Tree := (.bad r2970)
theorem valid4139 : node4139.valid ![1,5,3,1,5,0,0,0] ![5,10,3,1,5,3,3,2]=true := by decide +kernel

end
end Profile61

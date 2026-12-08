import Profile61Boxes33
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows24
import Profile61Rows25
import Profile61Rows30
import Profile61Rows33
import Profile61Rows34
import Profile61Rows37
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
def node3060 : Tree := .branch 0 1 node3042 node3059
theorem valid3060 : node3060.valid ![0,2,2,4,0,0,0,0] ![5,2,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3042,valid3059⟩
def node3061 : Tree := (.bad r329)
theorem valid3061 : node3061.valid ![0,2,2,4,0,0,3,0] ![5,2,2,9,4,3,3,2]=true := by decide +kernel
def node3062 : Tree := .branch 6 3 node3060 node3061
theorem valid3062 : node3062.valid ![0,2,2,4,0,0,0,0] ![5,2,2,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3060,valid3061⟩
def node3063 : Tree := .branch 3 4 node3039 node3062
theorem valid3063 : node3063.valid ![0,2,2,3,0,0,0,0] ![5,2,2,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3039,valid3062⟩
def node3064 : Tree := (.bad r906)
theorem valid3064 : node3064.valid ![0,2,2,3,5,0,0,0] ![5,2,2,9,5,3,3,2]=true := by decide +kernel
def node3065 : Tree := .branch 4 5 node3063 node3064
theorem valid3065 : node3065.valid ![0,2,2,3,0,0,0,0] ![5,2,2,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3063,valid3064⟩
def node3066 : Tree := (.bad r902)
theorem valid3066 : node3066.valid ![0,2,2,3,0,4,0,0] ![5,2,2,9,5,4,3,2]=true := by decide +kernel
def node3067 : Tree := .branch 5 4 node3065 node3066
theorem valid3067 : node3067.valid ![0,2,2,3,0,0,0,0] ![5,2,2,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3065,valid3066⟩
def node3068 : Tree := (.bad r248)
theorem valid3068 : node3068.valid ![0,2,2,3,0,0,0,3] ![5,2,2,9,5,4,3,3]=true := by decide +kernel
def node3069 : Tree := .branch 7 3 node3067 node3068
theorem valid3069 : node3069.valid ![0,2,2,3,0,0,0,0] ![5,2,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3067,valid3068⟩
def node3070 : Tree := .branch 3 3 node3026 node3069
theorem valid3070 : node3070.valid ![0,2,2,2,0,0,0,0] ![5,2,2,9,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3026,valid3069⟩
def node3071 : Tree := (.bad r710)
theorem valid3071 : node3071.valid ![0,2,2,2,6,0,0,0] ![5,2,2,9,6,4,3,3]=true := by decide +kernel
def node3072 : Tree := .branch 4 6 node3070 node3071
theorem valid3072 : node3072.valid ![0,2,2,2,0,0,0,0] ![5,2,2,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3070,valid3071⟩
def node3073 : Tree := (.bad r240)
theorem valid3073 : node3073.valid ![0,2,2,2,0,5,0,0] ![5,2,2,9,6,5,3,3]=true := by decide +kernel
def node3074 : Tree := .branch 5 5 node3072 node3073
theorem valid3074 : node3074.valid ![0,2,2,2,0,0,0,0] ![5,2,2,9,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3072,valid3073⟩
def node3075 : Tree := (.bad r237)
theorem valid3075 : node3075.valid ![0,2,2,2,0,0,4,0] ![5,2,2,9,6,5,4,3]=true := by decide +kernel
def node3076 : Tree := .branch 6 4 node3074 node3075
theorem valid3076 : node3076.valid ![0,2,2,2,0,0,0,0] ![5,2,2,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3074,valid3075⟩
def node3077 : Tree := .branch 3 2 node3013 node3076
theorem valid3077 : node3077.valid ![0,2,2,1,0,0,0,0] ![5,2,2,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3013,valid3076⟩
def node3078 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 7 2 .skip (.bad r71)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid3078 : node3078.valid ![0,3,2,1,0,0,0,0] ![0,3,2,1,0,4,4,3]=true := by decide +kernel
def node3079 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid3079 : node3079.valid ![1,3,2,1,0,0,0,0] ![1,3,2,1,0,4,4,3]=true := by decide +kernel
def node3080 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 7 3 (.branch 6 4 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r301)))) (.bad r4636))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r4637)))) (.bad r68)) (.bad r225)))
theorem valid3080 : node3080.valid ![2,3,2,1,0,0,0,0] ![5,3,2,1,0,4,4,3]=true := by decide +kernel
def node3081 : Tree := .branch 0 2 node3079 node3080
theorem valid3081 : node3081.valid ![1,3,2,1,0,0,0,0] ![5,3,2,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3079,valid3080⟩
def node3082 : Tree := .branch 0 1 node3078 node3081
theorem valid3082 : node3082.valid ![0,3,2,1,0,0,0,0] ![5,3,2,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3078,valid3081⟩
def node3083 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r1100))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r1102))) (.bad r231)) (.bad r1101))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r1103))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r898))) (.branch 4 5 (.branch 7 1 .skip (.bad r235)) (.bad r1104))) (.bad r234)) (.bad r897))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid3083 : node3083.valid ![0,3,2,1,1,0,0,0] ![0,3,2,1,6,4,3,2]=true := by decide +kernel
def node3084 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r1100))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r1102))) (.bad r231)) (.bad r1101))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r234)) (.bad r310)) (.bad r898))) (.bad r897))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r89)) (.bad r235))) (.bad r311)) (.bad r1103))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid3084 : node3084.valid ![1,3,2,1,1,0,0,0] ![1,3,2,1,5,4,3,2]=true := by decide +kernel
def node3085 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228)))
theorem valid3085 : node3085.valid ![2,3,2,1,1,0,0,0] ![2,3,2,1,1,3,3,2]=true := by decide +kernel
def node3086 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r229))) (.branch 6 1 (.branch 7 1 .skip (.bad r305)) (.bad r1100))) (.bad r78)) (.bad r304))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r6742)))) (.bad r228)))
theorem valid3086 : node3086.valid ![3,3,2,1,1,0,0,0] ![5,3,2,1,1,3,3,2]=true := by decide +kernel
def node3087 : Tree := .branch 0 3 node3085 node3086
theorem valid3087 : node3087.valid ![2,3,2,1,1,0,0,0] ![5,3,2,1,1,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3085,valid3086⟩
def node3088 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1102)) (.bad r3805))) (.bad r231)) (.bad r1101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r897))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r3807))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310))) (.bad r898)) (.bad r1103))) (.bad r309)) (.bad r308)) (.bad r3806)))
theorem valid3088 : node3088.valid ![2,3,2,1,2,0,0,0] ![2,3,2,1,5,3,2,2]=true := by decide +kernel
def node3089 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1102))) (.branch 5 2 (.branch 7 1 .skip (.bad r307)) (.bad r3805))) (.bad r231)) (.bad r1101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r897)) (.bad r1104)))) (.branch 5 1 (.branch 4 5 .skip (.bad r311)) (.bad r3807))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r310)) (.bad r5431))) (.bad r898)) (.bad r1103))) (.bad r309)) (.bad r308)) (.bad r3806)))
theorem valid3089 : node3089.valid ![3,3,2,1,2,0,0,0] ![5,3,2,1,5,3,2,2]=true := by decide +kernel
def node3090 : Tree := .branch 0 3 node3088 node3089
theorem valid3090 : node3090.valid ![2,3,2,1,2,0,0,0] ![5,3,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3088,valid3089⟩
def node3091 : Tree := (.bad r306)
theorem valid3091 : node3091.valid ![2,3,2,1,2,0,3,0] ![5,3,2,1,5,3,3,2]=true := by decide +kernel
def node3092 : Tree := .branch 6 3 node3090 node3091
theorem valid3092 : node3092.valid ![2,3,2,1,2,0,0,0] ![5,3,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3090,valid3091⟩
def node3093 : Tree := .branch 4 2 node3087 node3092
theorem valid3093 : node3093.valid ![2,3,2,1,1,0,0,0] ![5,3,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3087,valid3092⟩
def node3094 : Tree := (.bad r3804)
theorem valid3094 : node3094.valid ![2,3,2,1,1,4,0,0] ![5,3,2,1,5,4,3,2]=true := by decide +kernel
def node3095 : Tree := .branch 5 4 node3093 node3094
theorem valid3095 : node3095.valid ![2,3,2,1,1,0,0,0] ![5,3,2,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3093,valid3094⟩
def node3096 : Tree := .branch 0 2 node3084 node3095
theorem valid3096 : node3096.valid ![1,3,2,1,1,0,0,0] ![5,3,2,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3084,valid3095⟩
def node3097 : Tree := (.bad r2774)
theorem valid3097 : node3097.valid ![1,3,2,1,6,0,0,0] ![5,3,2,1,6,4,3,2]=true := by decide +kernel
def node3098 : Tree := .branch 4 6 node3096 node3097
theorem valid3098 : node3098.valid ![1,3,2,1,1,0,0,0] ![5,3,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3096,valid3097⟩
def node3099 : Tree := .branch 0 1 node3083 node3098
theorem valid3099 : node3099.valid ![0,3,2,1,1,0,0,0] ![5,3,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3083,valid3098⟩
def node3100 : Tree := (.bad r75)
theorem valid3100 : node3100.valid ![0,3,2,1,1,0,4,0] ![5,3,2,1,6,4,4,2]=true := by decide +kernel
def node3101 : Tree := .branch 6 4 node3099 node3100
theorem valid3101 : node3101.valid ![0,3,2,1,1,0,0,0] ![5,3,2,1,6,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3099,valid3100⟩
def node3102 : Tree := (.bad r303)
theorem valid3102 : node3102.valid ![0,3,2,1,1,0,0,3] ![5,3,2,1,6,4,4,3]=true := by decide +kernel
def node3103 : Tree := .branch 7 3 node3101 node3102
theorem valid3103 : node3103.valid ![0,3,2,1,1,0,0,0] ![5,3,2,1,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3101,valid3102⟩
def node3104 : Tree := .branch 4 1 node3082 node3103
theorem valid3104 : node3104.valid ![0,3,2,1,0,0,0,0] ![5,3,2,1,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3082,valid3103⟩
def node3105 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1323))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r226))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r1324))) (.bad r225)))
theorem valid3105 : node3105.valid ![0,4,2,1,0,0,0,0] ![0,4,2,1,0,4,3,3]=true := by decide +kernel
def node3106 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1323))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r1324))) (.bad r225)))
theorem valid3106 : node3106.valid ![1,4,2,1,0,0,0,0] ![1,4,2,1,0,4,3,3]=true := by decide +kernel
def node3107 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1323))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r3929))) (.bad r1324))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r3929))) (.bad r1324)))) (.bad r225)) (.bad r3928)))
theorem valid3107 : node3107.valid ![2,4,2,1,0,0,0,0] ![5,4,2,1,0,4,3,3]=true := by decide +kernel
def node3108 : Tree := .branch 0 2 node3106 node3107
theorem valid3108 : node3108.valid ![1,4,2,1,0,0,0,0] ![5,4,2,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3106,valid3107⟩
def node3109 : Tree := .branch 0 1 node3105 node3108
theorem valid3109 : node3109.valid ![0,4,2,1,0,0,0,0] ![5,4,2,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3105,valid3108⟩
def node3110 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1102)) (.bad r1327))) (.bad r231)) (.bad r1101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r233))) (.bad r1329))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r311))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r898))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r310)) (.bad r1104))) (.bad r897))) (.bad r309)) (.bad r308)) (.bad r1328))) (.bad r306)))
theorem valid3110 : node3110.valid ![0,4,2,1,1,0,0,0] ![0,4,2,1,6,3,3,2]=true := by decide +kernel
def node3111 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r1102))) (.bad r1101))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r897)) (.bad r1104)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1329)) (.bad r2856))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r898)) (.bad r1103)) (.bad r2855))) (.bad r308)) (.bad r1328))) (.bad r306)) (.bad r2854)))
theorem valid3111 : node3111.valid ![1,4,2,1,1,0,0,0] ![1,4,2,1,5,3,3,2]=true := by decide +kernel
def node3112 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3930))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r3931))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1325))) (.bad r3930))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229)) (.bad r5640))) (.bad r305))) (.bad r228)) (.bad r3931))))
theorem valid3112 : node3112.valid ![2,4,2,1,1,0,0,0] ![5,4,2,1,1,3,3,2]=true := by decide +kernel
def node3113 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r1102))) (.bad r1101))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r897)) (.bad r1104)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1329)) (.bad r2856))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r898)) (.bad r1103)) (.bad r2855))) (.bad r308)) (.bad r1328)))
theorem valid3113 : node3113.valid ![2,4,2,1,2,0,0,0] ![2,4,2,1,5,2,2,2]=true := by decide +kernel
def node3114 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r307))) (.branch 6 1 (.branch 7 1 .skip (.bad r1102)) (.bad r1327))) (.bad r231)) (.bad r1101))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r1102))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1102)) (.bad r6887)))) (.bad r5641))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r897)) (.bad r5642))) (.bad r1104))) (.branch 4 4 (.branch 5 1 .skip (.bad r1329)) (.bad r2856))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r898)) (.bad r5643))) (.bad r1103)) (.bad r2855))) (.bad r308)) (.bad r1328)))
theorem valid3114 : node3114.valid ![3,4,2,1,2,0,0,0] ![5,4,2,1,5,2,2,2]=true := by decide +kernel
def node3115 : Tree := .branch 0 3 node3113 node3114
theorem valid3115 : node3115.valid ![2,4,2,1,2,0,0,0] ![5,4,2,1,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3113,valid3114⟩
def node3116 : Tree := (.bad r306)
theorem valid3116 : node3116.valid ![2,4,2,1,2,0,3,0] ![5,4,2,1,5,2,3,2]=true := by decide +kernel
def node3117 : Tree := .branch 6 3 node3115 node3116
theorem valid3117 : node3117.valid ![2,4,2,1,2,0,0,0] ![5,4,2,1,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3115,valid3116⟩
def node3118 : Tree := (.bad r2854)
theorem valid3118 : node3118.valid ![2,4,2,1,2,3,0,0] ![5,4,2,1,5,3,3,2]=true := by decide +kernel
def node3119 : Tree := .branch 5 3 node3117 node3118
theorem valid3119 : node3119.valid ![2,4,2,1,2,0,0,0] ![5,4,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3117,valid3118⟩
def node3120 : Tree := .branch 4 2 node3112 node3119
theorem valid3120 : node3120.valid ![2,4,2,1,1,0,0,0] ![5,4,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3112,valid3119⟩
def node3121 : Tree := .branch 0 2 node3111 node3120
theorem valid3121 : node3121.valid ![1,4,2,1,1,0,0,0] ![5,4,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3111,valid3120⟩
def node3122 : Tree := (.bad r2774)
theorem valid3122 : node3122.valid ![1,4,2,1,6,0,0,0] ![5,4,2,1,6,3,3,2]=true := by decide +kernel
def node3123 : Tree := .branch 4 6 node3121 node3122
theorem valid3123 : node3123.valid ![1,4,2,1,1,0,0,0] ![5,4,2,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3121,valid3122⟩
def node3124 : Tree := .branch 0 1 node3110 node3123
theorem valid3124 : node3124.valid ![0,4,2,1,1,0,0,0] ![5,4,2,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3110,valid3123⟩
def node3125 : Tree := (.bad r1326)
theorem valid3125 : node3125.valid ![0,4,2,1,1,4,0,0] ![5,4,2,1,6,4,3,2]=true := by decide +kernel
def node3126 : Tree := .branch 5 4 node3124 node3125
theorem valid3126 : node3126.valid ![0,4,2,1,1,0,0,0] ![5,4,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3124,valid3125⟩
def node3127 : Tree := (.bad r303)
theorem valid3127 : node3127.valid ![0,4,2,1,1,0,0,3] ![5,4,2,1,6,4,3,3]=true := by decide +kernel
def node3128 : Tree := .branch 7 3 node3126 node3127
theorem valid3128 : node3128.valid ![0,4,2,1,1,0,0,0] ![5,4,2,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3126,valid3127⟩
def node3129 : Tree := .branch 4 1 node3109 node3128
theorem valid3129 : node3129.valid ![0,4,2,1,0,0,0,0] ![5,4,2,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3109,valid3128⟩
def node3130 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1323))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r1538))) (.bad r1324))) (.bad r225)) (.bad r1537)))
theorem valid3130 : node3130.valid ![0,5,2,1,0,0,0,0] ![0,5,2,1,0,4,3,3]=true := by decide +kernel
def node3131 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1539))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r1100)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r1540))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1102))) (.branch 5 2 (.branch 7 1 .skip (.bad r307)) (.bad r1327))) (.bad r231)) (.bad r1101))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 7 1 (.branch 4 4 .skip (.branch 4 5 (.branch 6 1 .skip (.bad r310)) (.bad r1104))) (.bad r1329))) (.bad r308)) (.bad r1328)) (.bad r1541))) (.bad r306))) (.bad r1326)) (.bad r303))
theorem valid3131 : node3131.valid ![0,5,2,1,1,0,0,0] ![0,5,2,1,5,4,3,3]=true := by decide +kernel
def node3132 : Tree := .branch 4 1 node3130 node3131
theorem valid3132 : node3132.valid ![0,5,2,1,0,0,0,0] ![0,5,2,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3130,valid3131⟩
def node3133 : Tree := (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1734))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r1538))) (.bad r1324))) (.bad r225)) (.bad r1537)))
theorem valid3133 : node3133.valid ![0,6,2,1,0,0,0,0] ![0,6,2,1,0,4,3,3]=true := by decide +kernel
def node3134 : Tree := (.branch 1 8 (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r300))) (.bad r1946))) (.branch 7 3 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2364))) (.branch 1 9 (.branch 7 1 .skip (.bad r300)) (.bad r2365)))) (.bad r1946))) (.bad r2107)))
theorem valid3134 : node3134.valid ![0,7,2,1,0,0,0,0] ![0,10,2,1,0,0,3,3]=true := by decide +kernel
def node3135 : Tree := (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1923))) (.branch 5 3 (.branch 7 1 .skip (.bad r1538)) (.bad r1734))) (.bad r1324)) (.bad r1922))) (.branch 5 4 (.branch 1 9 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r1323)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1538))) (.branch 6 1 (.branch 7 1 .skip (.bad r1923)) (.bad r1734))) (.bad r1324)) (.bad r1922))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1922)) (.bad r1734)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1923)) (.bad r2367))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2537))) (.branch 5 2 (.branch 7 1 .skip (.bad r2367)) (.bad r2538))) (.bad r2536))) (.bad r2366))) (.bad r2136))) (.bad r225)) (.bad r1537))
theorem valid3135 : node3135.valid ![0,7,2,1,0,1,0,0] ![0,10,2,1,0,4,3,3]=true := by decide +kernel
def node3136 : Tree := .branch 5 1 node3134 node3135
theorem valid3136 : node3136.valid ![0,7,2,1,0,0,0,0] ![0,10,2,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3134,valid3135⟩
def node3137 : Tree := .branch 1 7 node3133 node3136
theorem valid3137 : node3137.valid ![0,6,2,1,0,0,0,0] ![0,10,2,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3133,valid3136⟩
def node3138 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1325))) (.bad r1539))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1100))) (.bad r1736))) (.bad r1540)) (.bad r1735))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1737))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r307))) (.branch 6 1 (.branch 7 1 .skip (.bad r1102)) (.bad r1327))) (.bad r231)) (.bad r1101))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1711))) (.branch 4 4 (.branch 7 1 .skip (.bad r1103)) (.bad r1542))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1104)) (.bad r1329)) (.bad r1710))) (.bad r308)) (.bad r1328)) (.bad r1541))) (.bad r306)) (.bad r1709)))
theorem valid3138 : node3138.valid ![0,6,2,1,1,0,0,0] ![0,6,2,1,5,3,3,2]=true := by decide +kernel
def node3139 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r305))) (.branch 7 1 (.branch 5 3 .skip (.bad r1100)) (.bad r1925))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1101)) (.bad r1327)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1710))) (.branch 5 1 (.branch 6 1 .skip (.bad r1542)) (.bad r1947))) (.bad r1328)) (.bad r1541))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1102)) (.bad r1329))) (.bad r1711)) (.bad r1737))) (.bad r1709)) (.bad r1926)))
theorem valid3139 : node3139.valid ![0,7,2,1,1,0,0,0] ![0,7,2,1,4,3,2,2]=true := by decide +kernel
def node3140 : Tree := (.branch 5 3 (.branch 4 2 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1325)) (.bad r1539)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1925))) (.branch 6 1 (.branch 7 1 .skip (.bad r1736)) (.bad r2137))) (.bad r1540)) (.bad r1735))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1735)) (.bad r2137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1539)) (.bad r1925))) (.bad r1736))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1736))) (.branch 7 1 (.branch 5 2 .skip (.bad r2137)) (.bad r2539))) (.bad r2540))) (.bad r2368))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 1 9 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1541)) (.bad r1947)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r2542))) (.bad r2371))) (.bad r2369))) (.branch 4 3 (.branch 5 1 .skip (.bad r2140)) (.bad r2142))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1542)) (.bad r2370))) (.bad r1737)) (.bad r2141))) (.bad r1926)) (.bad r2139))) (.bad r2138))
theorem valid3140 : node3140.valid ![0,8,2,1,1,0,0,0] ![0,10,2,1,4,3,2,2]=true := by decide +kernel
def node3141 : Tree := .branch 1 8 node3139 node3140
theorem valid3141 : node3141.valid ![0,7,2,1,1,0,0,0] ![0,10,2,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3139,valid3140⟩
def node3142 : Tree := (.bad r1948)
theorem valid3142 : node3142.valid ![0,7,2,1,5,0,0,0] ![0,10,2,1,5,3,2,2]=true := by decide +kernel
def node3143 : Tree := .branch 4 5 node3141 node3142
theorem valid3143 : node3143.valid ![0,7,2,1,1,0,0,0] ![0,10,2,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3141,valid3142⟩
def node3144 : Tree := (.bad r1924)
theorem valid3144 : node3144.valid ![0,7,2,1,1,0,3,0] ![0,10,2,1,5,3,3,2]=true := by decide +kernel
def node3145 : Tree := .branch 6 3 node3143 node3144
theorem valid3145 : node3145.valid ![0,7,2,1,1,0,0,0] ![0,10,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3143,valid3144⟩
def node3146 : Tree := .branch 1 7 node3138 node3145
theorem valid3146 : node3146.valid ![0,6,2,1,1,0,0,0] ![0,10,2,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3138,valid3145⟩
def node3147 : Tree := (.bad r1326)
theorem valid3147 : node3147.valid ![0,6,2,1,1,4,0,0] ![0,10,2,1,5,4,3,2]=true := by decide +kernel
def node3148 : Tree := .branch 5 4 node3146 node3147
theorem valid3148 : node3148.valid ![0,6,2,1,1,0,0,0] ![0,10,2,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3146,valid3147⟩
def node3149 : Tree := (.bad r303)
theorem valid3149 : node3149.valid ![0,6,2,1,1,0,0,3] ![0,10,2,1,5,4,3,3]=true := by decide +kernel

end
end Profile61

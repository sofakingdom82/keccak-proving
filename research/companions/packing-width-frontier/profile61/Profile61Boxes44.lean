import Profile61Boxes43
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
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
import Profile61Rows33
import Profile61Rows36
import Profile61Rows37
import Profile61Rows4
import Profile61Rows6
import Profile61Rows7
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node3960 : Tree := .branch 1 8 node3958 node3959
theorem valid3960 : node3960.valid ![1,7,3,0,1,0,0,0] ![1,10,3,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3958,valid3959⟩
def node3961 : Tree := (.bad r3240)
theorem valid3961 : node3961.valid ![1,7,3,0,5,0,0,0] ![1,10,3,0,5,3,2,2]=true := by decide +kernel
def node3962 : Tree := .branch 4 5 node3960 node3961
theorem valid3962 : node3962.valid ![1,7,3,0,1,0,0,0] ![1,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3960,valid3961⟩
def node3963 : Tree := .branch 1 7 node3957 node3962
theorem valid3963 : node3963.valid ![1,6,3,0,1,0,0,0] ![1,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3957,valid3962⟩
def node3964 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1556)) (.bad r2967)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1125)) (.bad r1348)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1126)) (.bad r1754))) (.bad r2968))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 9 .skip (.bad r3448)) (.bad r1556))) (.bad r1943))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 8 .skip (.bad r3357))) (.bad r3238))) (.branch 5 2 (.branch 7 1 .skip (.bad r1754)) (.bad r4179))) (.bad r1944)) (.bad r3237)))) (.branch 1 9 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 7 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1556))) (.bad r2967))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 7 .skip (.bad r4982))) (.bad r4881))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r1348)) (.bad r4179)) (.bad r6098))) (.bad r1754))) (.bad r2968)) (.bad r4880))) .skip))
theorem valid3964 : node3964.valid ![2,6,3,0,1,0,0,0] ![5,9,3,0,1,3,2,2]=true := by decide +kernel
def node3965 : Tree := (.branch 1 7 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r1128))) (.bad r1350))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r1351)) (.bad r3112))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1733)) (.bad r1558)) (.bad r4108))) (.bad r1732)) (.bad r3111))) (.branch 6 2 (.branch 4 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 9 .skip (.branch 5 2 .skip (.bad r2389))) (.branch 5 2 (.branch 1 9 .skip (.bad r3449)) (.bad r1964))) (.bad r1966))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 8 (.branch 4 4 .skip (.bad r1559)) (.bad r3359))) (.bad r4181))) (.branch 7 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3358))) (.branch 1 8 (.branch 5 1 .skip (.bad r1558)) (.bad r4258))) (.bad r1731)) (.bad r1965)) (.bad r3239))) (.bad r3240)) (.bad r4180)))
theorem valid3965 : node3965.valid ![2,6,3,0,2,0,0,0] ![2,9,3,0,5,2,2,1]=true := by decide +kernel
def node3966 : Tree := (.branch 0 4 (.branch 1 7 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1349)) (.bad r1731)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1558))) (.branch 5 1 (.branch 6 1 .skip (.bad r3112)) (.bad r4108))) (.bad r1732)) (.bad r3111))) (.branch 6 2 (.branch 1 8 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1964)) (.bad r1966)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1965)) (.bad r4983))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r4258))) (.branch 4 3 (.branch 6 1 .skip (.bad r3358)) (.bad r5079))) (.bad r4257))) (.bad r4180))) (.branch 1 8 (.branch 6 2 (.branch 0 5 (.branch 1 7 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r3111)) (.bad r4108)))) (.branch 5 1 (.branch 4 4 .skip (.bad r3112)) (.bad r6102))) (.branch 5 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r1965))) (.branch 6 1 (.branch 4 4 .skip (.bad r1966)) (.bad r4983))) (.bad r6262))) (.branch 1 7 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r3111)) (.bad r4108)))) (.branch 5 1 (.branch 4 4 .skip (.bad r3112)) (.bad r6102))) .skip)) (.bad r6100)) .skip))
theorem valid3966 : node3966.valid ![3,6,3,0,2,0,0,0] ![5,8,3,0,4,2,2,0]=true := by decide +kernel
def node3967 : Tree := (.branch 6 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4181)) (.bad r6101))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r1733)) (.bad r4984)) (.bad r6103))) (.bad r1350)) (.bad r1559)) (.bad r4882))
theorem valid3967 : node3967.valid ![3,6,3,0,2,0,0,1] ![5,8,3,0,4,2,2,1]=true := by decide +kernel
def node3968 : Tree := .branch 7 1 node3966 node3967
theorem valid3968 : node3968.valid ![3,6,3,0,2,0,0,0] ![5,8,3,0,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3966,valid3967⟩
def node3969 : Tree := (.bad r4883)
theorem valid3969 : node3969.valid ![3,6,3,0,5,0,0,0] ![5,8,3,0,5,2,2,1]=true := by decide +kernel
def node3970 : Tree := .branch 4 5 node3968 node3969
theorem valid3970 : node3970.valid ![3,6,3,0,2,0,0,0] ![5,8,3,0,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3968,valid3969⟩
def node3971 : Tree := .skip
theorem valid3971 : node3971.valid ![3,9,3,0,2,0,0,0] ![5,9,3,0,5,2,2,1]=true := by decide +kernel
def node3972 : Tree := .branch 1 9 node3970 node3971
theorem valid3972 : node3972.valid ![3,6,3,0,2,0,0,0] ![5,9,3,0,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3970,valid3971⟩
def node3973 : Tree := .branch 0 3 node3965 node3972
theorem valid3973 : node3973.valid ![2,6,3,0,2,0,0,0] ![5,9,3,0,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3965,valid3972⟩
def node3974 : Tree := (.bad r1557)
theorem valid3974 : node3974.valid ![2,6,3,0,2,3,0,0] ![5,9,3,0,5,3,2,1]=true := by decide +kernel
def node3975 : Tree := .branch 5 3 node3973 node3974
theorem valid3975 : node3975.valid ![2,6,3,0,2,0,0,0] ![5,9,3,0,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3973,valid3974⟩
def node3976 : Tree := (.bad r1755)
theorem valid3976 : node3976.valid ![2,6,3,0,2,0,0,2] ![5,9,3,0,5,3,2,2]=true := by decide +kernel
def node3977 : Tree := .branch 7 2 node3975 node3976
theorem valid3977 : node3977.valid ![2,6,3,0,2,0,0,0] ![5,9,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3975,valid3976⟩
def node3978 : Tree := .branch 4 2 node3964 node3977
theorem valid3978 : node3978.valid ![2,6,3,0,1,0,0,0] ![5,9,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3964,valid3977⟩
def node3979 : Tree := .skip
theorem valid3979 : node3979.valid ![2,10,3,0,1,0,0,0] ![5,10,3,0,5,3,2,2]=true := by decide +kernel
def node3980 : Tree := .branch 1 10 node3978 node3979
theorem valid3980 : node3980.valid ![2,6,3,0,1,0,0,0] ![5,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3978,valid3979⟩
def node3981 : Tree := .branch 0 2 node3963 node3980
theorem valid3981 : node3981.valid ![1,6,3,0,1,0,0,0] ![5,10,3,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3963,valid3980⟩
def node3982 : Tree := (.bad r1730)
theorem valid3982 : node3982.valid ![1,6,3,0,1,4,0,0] ![5,10,3,0,5,4,2,2]=true := by decide +kernel
def node3983 : Tree := .branch 5 4 node3981 node3982
theorem valid3983 : node3983.valid ![1,6,3,0,1,0,0,0] ![5,10,3,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3981,valid3982⟩
def node3984 : Tree := (.bad r1347)
theorem valid3984 : node3984.valid ![1,6,3,0,1,0,0,3] ![5,10,3,0,5,4,2,3]=true := by decide +kernel
def node3985 : Tree := .branch 7 3 node3983 node3984
theorem valid3985 : node3985.valid ![1,6,3,0,1,0,0,0] ![5,10,3,0,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3983,valid3984⟩
def node3986 : Tree := (.bad r1753)
theorem valid3986 : node3986.valid ![1,6,3,0,1,0,3,0] ![5,10,3,0,5,4,3,3]=true := by decide +kernel
def node3987 : Tree := .branch 6 3 node3985 node3986
theorem valid3987 : node3987.valid ![1,6,3,0,1,0,0,0] ![5,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3985,valid3986⟩
def node3988 : Tree := .branch 4 1 node3956 node3987
theorem valid3988 : node3988.valid ![1,6,3,0,0,0,0,0] ![5,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3956,valid3987⟩
def node3989 : Tree := .branch 1 6 node3937 node3988
theorem valid3989 : node3989.valid ![1,5,3,0,0,0,0,0] ![5,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3937,valid3988⟩
def node3990 : Tree := .branch 0 1 node3918 node3989
theorem valid3990 : node3990.valid ![0,5,3,0,0,0,0,0] ![5,10,3,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3918,valid3989⟩
def node3991 : Tree := (.bad r1553)
theorem valid3991 : node3991.valid ![0,5,3,0,0,0,4,0] ![5,10,3,0,5,4,4,3]=true := by decide +kernel
def node3992 : Tree := .branch 6 4 node3990 node3991
theorem valid3992 : node3992.valid ![0,5,3,0,0,0,0,0] ![5,10,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3990,valid3991⟩
def node3993 : Tree := .branch 1 5 node3895 node3992
theorem valid3993 : node3993.valid ![0,4,3,0,0,0,0,0] ![5,10,3,0,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3895,valid3992⟩
def node3994 : Tree := (.bad r1352)
theorem valid3994 : node3994.valid ![0,4,3,0,6,0,0,0] ![5,10,3,0,6,4,4,3]=true := by decide +kernel
def node3995 : Tree := .branch 4 6 node3993 node3994
theorem valid3995 : node3995.valid ![0,4,3,0,0,0,0,0] ![5,10,3,0,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3993,valid3994⟩
def node3996 : Tree := (.bad r1346)
theorem valid3996 : node3996.valid ![0,4,3,0,0,5,0,0] ![5,10,3,0,6,5,4,3]=true := by decide +kernel
def node3997 : Tree := .branch 5 5 node3995 node3996
theorem valid3997 : node3997.valid ![0,4,3,0,0,0,0,0] ![5,10,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3995,valid3996⟩
def node3998 : Tree := .branch 1 4 node3872 node3997
theorem valid3998 : node3998.valid ![0,3,3,0,0,0,0,0] ![5,10,3,0,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3872,valid3997⟩
def node3999 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r1133))) (.bad r368))) (.bad r225)) (.bad r1132)))
theorem valid3999 : node3999.valid ![0,3,3,1,0,0,0,0] ![0,3,3,1,0,4,3,3]=true := by decide +kernel
def node4000 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1134))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r304))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r1135))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r375)) (.bad r723)))) (.branch 4 4 (.branch 5 1 .skip (.bad r923)) (.bad r1138))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r376)) (.bad r374)) (.bad r1137))) (.bad r308)) (.bad r922))) (.bad r306)) (.bad r1136))) (.bad r920)) (.bad r303))
theorem valid4000 : node4000.valid ![0,3,3,1,1,0,0,0] ![0,3,3,1,5,4,3,3]=true := by decide +kernel
def node4001 : Tree := .branch 4 1 node3999 node4000
theorem valid4001 : node4001.valid ![0,3,3,1,0,0,0,0] ![0,3,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3999,valid4000⟩
def node4002 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r302)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r1133))) (.bad r368))) (.bad r225)) (.bad r1132))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r300)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r3822))) (.bad r368)) (.bad r3821))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r3822))) (.branch 7 1 (.branch 5 4 .skip (.bad r302)) (.bad r1133))) (.bad r368)) (.bad r3821)))) (.bad r225)) (.bad r1132))))
theorem valid4002 : node4002.valid ![1,3,3,1,0,0,0,0] ![5,3,3,1,0,4,3,3]=true := by decide +kernel
def node4003 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1134))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r305))) (.bad r228)) (.bad r1135))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r307)) (.bad r373))) (.bad r372))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r2785))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r723)) (.bad r923)) (.bad r1137))) (.bad r308)) (.bad r922)) (.bad r2784))) (.bad r306)) (.bad r1136)))
theorem valid4003 : node4003.valid ![1,3,3,1,1,0,0,0] ![1,3,3,1,5,3,3,2]=true := by decide +kernel
def node4004 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1134))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r3824))) (.bad r1135))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r1134)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r3824))) (.bad r1135))))
theorem valid4004 : node4004.valid ![2,3,3,1,1,0,0,0] ![5,3,3,1,1,3,2,2]=true := by decide +kernel
def node4005 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r2785))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r723)) (.bad r923)) (.bad r1137))) (.bad r922)) (.bad r2784))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r921)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307)) (.bad r5462))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1138))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r2785))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r723)) (.bad r5463))) (.bad r923)) (.bad r1137))) (.bad r922)) (.bad r2784)))) (.bad r1136)) (.bad r3825))
theorem valid4005 : node4005.valid ![2,3,3,1,2,0,0,0] ![5,3,3,1,5,3,2,2]=true := by decide +kernel
def node4006 : Tree := .branch 4 2 node4004 node4005
theorem valid4006 : node4006.valid ![2,3,3,1,1,0,0,0] ![5,3,3,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4004,valid4005⟩
def node4007 : Tree := (.bad r3823)
theorem valid4007 : node4007.valid ![2,3,3,1,1,0,3,0] ![5,3,3,1,5,3,3,2]=true := by decide +kernel
def node4008 : Tree := .branch 6 3 node4006 node4007
theorem valid4008 : node4008.valid ![2,3,3,1,1,0,0,0] ![5,3,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4006,valid4007⟩
def node4009 : Tree := .branch 0 2 node4003 node4008
theorem valid4009 : node4009.valid ![1,3,3,1,1,0,0,0] ![5,3,3,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4003,valid4008⟩
def node4010 : Tree := (.bad r920)
theorem valid4010 : node4010.valid ![1,3,3,1,1,4,0,0] ![5,3,3,1,5,4,3,2]=true := by decide +kernel
def node4011 : Tree := .branch 5 4 node4009 node4010
theorem valid4011 : node4011.valid ![1,3,3,1,1,0,0,0] ![5,3,3,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4009,valid4010⟩
def node4012 : Tree := (.bad r303)
theorem valid4012 : node4012.valid ![1,3,3,1,1,0,0,3] ![5,3,3,1,5,4,3,3]=true := by decide +kernel
def node4013 : Tree := .branch 7 3 node4011 node4012
theorem valid4013 : node4013.valid ![1,3,3,1,1,0,0,0] ![5,3,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4011,valid4012⟩
def node4014 : Tree := .branch 4 1 node4002 node4013
theorem valid4014 : node4014.valid ![1,3,3,1,0,0,0,0] ![5,3,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4002,valid4013⟩
def node4015 : Tree := .branch 0 1 node4001 node4014
theorem valid4015 : node4015.valid ![0,3,3,1,0,0,0,0] ![5,3,3,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4001,valid4014⟩
def node4016 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r927)) (.bad r1141))) (.bad r316)) (.bad r926))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r318))) (.bad r1143))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r385))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r725))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r320)) (.bad r384)) (.bad r929))) (.bad r724))) (.bad r383)) (.bad r382)) (.bad r1142))) (.bad r380)))
theorem valid4016 : node4016.valid ![0,3,3,2,0,0,0,0] ![0,3,3,2,5,3,3,2]=true := by decide +kernel
def node4017 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r239)) (.bad r314)) (.bad r379))) (.bad r378))) (.bad r313))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r927))) (.bad r926))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r724)) (.bad r929)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1143)) (.bad r2788))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r725)) (.bad r928)) (.bad r2787))) (.bad r382)) (.bad r1142))) (.bad r380)) (.bad r2786)))
theorem valid4017 : node4017.valid ![1,3,3,2,0,0,0,0] ![1,3,3,2,4,3,3,2]=true := by decide +kernel
def node4018 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r3826))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r3827))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1139))) (.bad r3826))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r925)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314)) (.bad r5466))) (.bad r379))) (.bad r313)) (.bad r3827))))
theorem valid4018 : node4018.valid ![2,3,3,2,0,0,0,0] ![5,3,3,2,0,3,3,2]=true := by decide +kernel
def node4019 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r927))) (.bad r926))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r724)) (.bad r929)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1143)) (.bad r2788))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r725)) (.bad r928)) (.bad r2787))) (.bad r382)) (.bad r1142)))
theorem valid4019 : node4019.valid ![2,3,3,2,1,0,0,0] ![2,3,3,2,4,2,2,2]=true := by decide +kernel
def node4020 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r381))) (.branch 6 1 (.branch 7 1 .skip (.bad r927)) (.bad r1141))) (.bad r316)) (.bad r926))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r927))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r926)) (.bad r1141)))) (.branch 6 1 (.branch 5 2 .skip (.bad r927)) (.bad r6770)))) (.bad r5467))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r724)) (.bad r5468))) (.bad r929))) (.branch 4 3 (.branch 5 1 .skip (.bad r1143)) (.bad r2788))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r725)) (.bad r5469))) (.bad r928)) (.bad r2787))) (.bad r382)) (.bad r1142)))
theorem valid4020 : node4020.valid ![3,3,3,2,1,0,0,0] ![5,3,3,2,4,2,2,2]=true := by decide +kernel
def node4021 : Tree := .branch 0 3 node4019 node4020
theorem valid4021 : node4021.valid ![2,3,3,2,1,0,0,0] ![5,3,3,2,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4019,valid4020⟩
def node4022 : Tree := (.bad r380)
theorem valid4022 : node4022.valid ![2,3,3,2,1,0,3,0] ![5,3,3,2,4,2,3,2]=true := by decide +kernel
def node4023 : Tree := .branch 6 3 node4021 node4022
theorem valid4023 : node4023.valid ![2,3,3,2,1,0,0,0] ![5,3,3,2,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4021,valid4022⟩
def node4024 : Tree := (.bad r2786)
theorem valid4024 : node4024.valid ![2,3,3,2,1,3,0,0] ![5,3,3,2,4,3,3,2]=true := by decide +kernel
def node4025 : Tree := .branch 5 3 node4023 node4024
theorem valid4025 : node4025.valid ![2,3,3,2,1,0,0,0] ![5,3,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4023,valid4024⟩
def node4026 : Tree := .branch 4 1 node4018 node4025
theorem valid4026 : node4026.valid ![2,3,3,2,0,0,0,0] ![5,3,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4018,valid4025⟩
def node4027 : Tree := .branch 0 2 node4017 node4026
theorem valid4027 : node4027.valid ![1,3,3,2,0,0,0,0] ![5,3,3,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4017,valid4026⟩
def node4028 : Tree := (.bad r2712)
theorem valid4028 : node4028.valid ![1,3,3,2,5,0,0,0] ![5,3,3,2,5,3,3,2]=true := by decide +kernel
def node4029 : Tree := .branch 4 5 node4027 node4028
theorem valid4029 : node4029.valid ![1,3,3,2,0,0,0,0] ![5,3,3,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4027,valid4028⟩
def node4030 : Tree := .branch 0 1 node4016 node4029
theorem valid4030 : node4030.valid ![0,3,3,2,0,0,0,0] ![5,3,3,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4016,valid4029⟩
def node4031 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r323))) (.bad r1145))) (.bad r388)) (.bad r1144))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r390)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r391)) (.bad r727)) (.bad r934))) (.bad r933))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r325)) (.bad r392))) (.bad r728)) (.bad r1146))) (.bad r726)) (.bad r932)))
theorem valid4031 : node4031.valid ![0,3,3,3,0,0,0,0] ![0,3,3,3,3,3,2,2]=true := by decide +kernel
def node4032 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r258)) (.bad r330))) (.bad r396))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r1149))) (.branch 4 2 (.branch 5 1 .skip (.bad r731)) (.bad r937))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r399)) (.bad r397)) (.bad r936))) (.bad r730))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r405))) (.branch 4 1 (.branch 7 1 .skip (.bad r733)) (.bad r1151))) (.branch 7 1 (.branch 4 1 .skip (.branch 4 2 (.branch 6 1 .skip (.bad r403)) (.bad r734))) (.bad r939))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1123))) (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r916)) (.bad r736)) (.bad r1122))) (.bad r940)) (.bad r1152))) (.bad r1121)) (.bad r938)) (.bad r1150))) (.bad r935)) (.bad r1148))
theorem valid4032 : node4032.valid ![0,3,3,4,0,0,0,0] ![0,3,3,8,3,3,2,2]=true := by decide +kernel
def node4033 : Tree := .branch 3 4 node4031 node4032
theorem valid4033 : node4033.valid ![0,3,3,3,0,0,0,0] ![0,3,3,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4031,valid4032⟩
def node4034 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1145)) (.bad r2789))) (.bad r388)) (.bad r1144))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r933))) (.branch 5 1 (.branch 4 3 .skip (.bad r728)) (.bad r2791))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r727))) (.bad r934)) (.bad r1146))) (.bad r726)) (.bad r932)) (.bad r2790)))
theorem valid4034 : node4034.valid ![1,3,3,3,0,0,0,0] ![1,3,3,3,3,3,2,2]=true := by decide +kernel
def node4035 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r250))) (.branch 5 2 (.branch 7 1 .skip (.bad r931)) (.bad r2789))) (.bad r388)) (.bad r1144))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r933)) (.bad r2713)))) (.branch 5 1 (.branch 4 3 .skip (.bad r728)) (.bad r2791))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r727))) (.bad r934)) (.bad r1146))) (.bad r726)) (.bad r932)) (.bad r2790)))
theorem valid4035 : node4035.valid ![2,3,3,3,0,0,0,0] ![2,3,3,3,3,3,2,2]=true := by decide +kernel
def node4036 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5471))) (.bad r1145))) (.branch 5 2 (.branch 7 1 .skip (.bad r931)) (.bad r2789))) (.bad r388)) (.bad r1144))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r933)) (.bad r2713)))) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r728)) (.bad r5474))) (.bad r2791))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r727)) (.bad r5472))) (.bad r934)) (.bad r1146))) (.bad r726)) (.bad r932)) (.bad r2790)))
theorem valid4036 : node4036.valid ![3,3,3,3,0,0,0,0] ![5,3,3,3,3,3,2,2]=true := by decide +kernel
def node4037 : Tree := .branch 0 3 node4035 node4036
theorem valid4037 : node4037.valid ![2,3,3,3,0,0,0,0] ![5,3,3,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4035,valid4036⟩
def node4038 : Tree := .branch 0 2 node4034 node4037
theorem valid4038 : node4038.valid ![1,3,3,3,0,0,0,0] ![5,3,3,3,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4034,valid4037⟩
def node4039 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r2792))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r937))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r2715))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r731)) (.bad r936)) (.bad r1149))) (.bad r730)) (.bad r2714))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r405))) (.branch 4 1 (.branch 7 1 .skip (.bad r733)) (.bad r1151))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r734)) (.bad r939)) (.bad r2716))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r1123))) (.branch 3 7 (.branch 6 1 .skip (.bad r409)) (.bad r941))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r916)) (.bad r736)) (.bad r1122))) (.bad r940)) (.bad r1152))) (.bad r1121)) (.bad r938)) (.bad r1150)))
theorem valid4039 : node4039.valid ![1,3,3,4,0,0,0,0] ![1,3,3,8,3,2,2,1]=true := by decide +kernel
def node4040 : Tree := (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r2792))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r937))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r2715))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r731)) (.bad r936)) (.bad r1149))) (.bad r730)) (.bad r2714))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r3828)))) (.branch 3 6 (.branch 4 1 .skip (.bad r2717)) (.bad r1152))) (.branch 4 1 (.branch 7 1 (.branch 3 7 .skip (.bad r1123)) (.bad r733)) (.bad r1151))) (.branch 6 1 (.branch 7 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r734)) (.bad r1122))) (.bad r941)) (.bad r939)) (.bad r2716))) (.bad r1121)) (.bad r938)) (.bad r1150)))
theorem valid4040 : node4040.valid ![2,3,3,4,0,0,0,0] ![2,3,3,7,3,2,2,1]=true := by decide +kernel
def node4041 : Tree := (.branch 7 1 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r729)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r936))) (.branch 5 1 (.branch 6 1 .skip (.bad r2715)) (.bad r1149))) (.bad r730)) (.bad r2714))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r2714)) (.bad r1149)))) (.branch 5 1 (.branch 4 2 .skip (.bad r2715)) (.bad r5478))) (.branch 5 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r1149))) (.bad r6775))) (.bad r6774))) (.bad r5476))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r396)) (.bad r731)) (.bad r5477))) (.bad r937)) (.bad r2792)))
theorem valid4041 : node4041.valid ![3,3,3,4,0,0,0,0] ![5,3,3,4,2,2,2,1]=true := by decide +kernel
def node4042 : Tree := (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r940)) (.bad r5480))) (.bad r3828))) (.branch 3 6 (.branch 4 1 .skip (.bad r2717)) (.bad r1152))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r733)) (.bad r1151)) (.bad r4647))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r941)) (.bad r5481))) (.bad r939)) (.bad r2716)) (.bad r4646))) (.bad r938)) (.bad r1150))
theorem valid4042 : node4042.valid ![3,3,3,5,0,0,0,0] ![5,3,3,7,2,2,2,1]=true := by decide +kernel
def node4043 : Tree := .branch 3 5 node4041 node4042
theorem valid4043 : node4043.valid ![3,3,3,4,0,0,0,0] ![5,3,3,7,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4041,valid4042⟩
def node4044 : Tree := (.bad r4645)
theorem valid4044 : node4044.valid ![3,3,3,4,3,0,0,0] ![5,3,3,7,3,2,2,1]=true := by decide +kernel
def node4045 : Tree := .branch 4 3 node4043 node4044
theorem valid4045 : node4045.valid ![3,3,3,4,0,0,0,0] ![5,3,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4043,valid4044⟩
def node4046 : Tree := .branch 0 3 node4040 node4045
theorem valid4046 : node4046.valid ![2,3,3,4,0,0,0,0] ![5,3,3,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4040,valid4045⟩
def node4047 : Tree := (.bad r3829)
theorem valid4047 : node4047.valid ![2,3,3,8,0,0,0,0] ![5,3,3,8,3,2,2,1]=true := by decide +kernel
def node4048 : Tree := .branch 3 8 node4046 node4047
theorem valid4048 : node4048.valid ![2,3,3,4,0,0,0,0] ![5,3,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4046,valid4047⟩
def node4049 : Tree := .branch 0 2 node4039 node4048
theorem valid4049 : node4049.valid ![1,3,3,4,0,0,0,0] ![5,3,3,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4039,valid4048⟩

end
end Profile61

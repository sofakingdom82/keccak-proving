import Profile61Boxes64
import Profile61Boxes65
import Profile61Rows17
import Profile61Rows18
import Profile61Rows2
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows30
import Profile61Rows32
import Profile61Rows33
import Profile61Rows34
import Profile61Rows37
import Profile61Rows38
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5940 : Tree := .branch 4 4 node5938 node5939
theorem valid5940 : node5940.valid ![0,1,9,0,0,0,0,0] ![5,1,15,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5938,valid5939⟩
def node5941 : Tree := (.bad r825)
theorem valid5941 : node5941.valid ![0,1,9,0,0,3,0,0] ![5,1,15,6,4,3,2,2]=true := by decide +kernel
def node5942 : Tree := .branch 5 3 node5940 node5941
theorem valid5942 : node5942.valid ![0,1,9,0,0,0,0,0] ![5,1,15,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5940,valid5941⟩
def node5943 : Tree := .branch 2 9 node5869 node5942
theorem valid5943 : node5943.valid ![0,1,8,0,0,0,0,0] ![5,1,15,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5869,valid5942⟩
def node5944 : Tree := (.bad r819)
theorem valid5944 : node5944.valid ![0,1,8,0,5,0,0,0] ![5,1,15,6,5,3,2,2]=true := by decide +kernel
def node5945 : Tree := .branch 4 5 node5943 node5944
theorem valid5945 : node5945.valid ![0,1,8,0,0,0,0,0] ![5,1,15,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5943,valid5944⟩
def node5946 : Tree := (.bad r815)
theorem valid5946 : node5946.valid ![0,1,8,0,0,0,3,0] ![5,1,15,6,5,3,3,2]=true := by decide +kernel
def node5947 : Tree := .branch 6 3 node5945 node5946
theorem valid5947 : node5947.valid ![0,1,8,0,0,0,0,0] ![5,1,15,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5945,valid5946⟩
def node5948 : Tree := .branch 2 8 node5838 node5947
theorem valid5948 : node5948.valid ![0,1,7,0,0,0,0,0] ![5,1,15,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5838,valid5947⟩
def node5949 : Tree := (.bad r814)
theorem valid5949 : node5949.valid ![0,1,7,7,0,0,0,0] ![5,1,15,7,5,3,3,2]=true := by decide +kernel
def node5950 : Tree := .branch 3 7 node5948 node5949
theorem valid5950 : node5950.valid ![0,1,7,0,0,0,0,0] ![5,1,15,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5948,valid5949⟩
def node5951 : Tree := (.bad r801)
theorem valid5951 : node5951.valid ![0,1,7,0,0,4,0,0] ![5,1,15,7,5,4,3,2]=true := by decide +kernel
def node5952 : Tree := .branch 5 4 node5950 node5951
theorem valid5952 : node5952.valid ![0,1,7,0,0,0,0,0] ![5,1,15,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5950,valid5951⟩
def node5953 : Tree := (.bad r568)
theorem valid5953 : node5953.valid ![0,1,7,0,0,0,0,3] ![5,1,15,7,5,4,3,3]=true := by decide +kernel
def node5954 : Tree := .branch 7 3 node5952 node5953
theorem valid5954 : node5954.valid ![0,1,7,0,0,0,0,0] ![5,1,15,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5952,valid5953⟩
def node5955 : Tree := .branch 2 7 node5797 node5954
theorem valid5955 : node5955.valid ![0,1,6,0,0,0,0,0] ![5,1,15,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5797,valid5954⟩
def node5956 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r782)) (.bad r989))) (.bad r475)) (.bad r781))) (.bad r525))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r991))) (.bad r528)) (.bad r990))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r532)) (.bad r534)) (.bad r787))) (.bad r786))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r480)) (.bad r533))) (.bad r535)) (.bad r992))) (.bad r531)) (.bad r785))) (.bad r529)) (.bad r783)))
theorem valid5956 : node5956.valid ![0,2,6,0,0,0,0,0] ![0,2,6,0,4,4,3,2]=true := by decide +kernel
def node5957 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r782))) (.bad r781))) (.bad r525))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r991)) (.bad r2737))) (.bad r528)) (.bad r990))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r786))) (.branch 5 1 (.branch 4 4 .skip (.bad r535)) (.bad r2739))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r530)) (.bad r534))) (.bad r787)) (.bad r992))) (.bad r531)) (.bad r785)) (.bad r2738))) (.bad r783)))
theorem valid5957 : node5957.valid ![1,2,6,0,0,0,0,0] ![1,2,6,0,4,3,3,2]=true := by decide +kernel
def node5958 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r475)) (.bad r526)) (.bad r782))) (.bad r781))) (.bad r525))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r416)) (.bad r3751)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r526))) (.branch 6 1 (.branch 7 1 .skip (.bad r782)) (.bad r989))) (.bad r475)) (.bad r781))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r782))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 6 1 (.branch 5 3 .skip (.bad r782)) (.bad r6660)))) (.bad r5355))) (.bad r525))))
theorem valid5958 : node5958.valid ![2,2,6,0,0,0,0,0] ![5,2,6,0,0,3,3,2]=true := by decide +kernel
def node5959 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r421))) (.branch 5 2 (.branch 7 1 .skip (.bad r784)) (.bad r2737))) (.bad r528)) (.bad r990))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r2671)))) (.branch 5 1 (.branch 4 4 .skip (.bad r535)) (.bad r2739))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r530)) (.bad r534))) (.bad r787)) (.bad r992))) (.bad r531)) (.bad r785)) (.bad r2738)))
theorem valid5959 : node5959.valid ![2,2,6,0,1,0,0,0] ![2,2,6,0,4,3,2,2]=true := by decide +kernel
def node5960 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5356))) (.bad r991))) (.branch 5 2 (.branch 7 1 .skip (.bad r784)) (.bad r2737))) (.bad r528)) (.bad r990))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r2671)))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r535)) (.bad r5359))) (.bad r2739))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r530)) (.bad r534)) (.bad r5357))) (.bad r787)) (.bad r992))) (.bad r531)) (.bad r785)) (.bad r2738)))
theorem valid5960 : node5960.valid ![3,2,6,0,1,0,0,0] ![5,2,6,0,4,3,2,2]=true := by decide +kernel
def node5961 : Tree := .branch 0 3 node5959 node5960
theorem valid5961 : node5961.valid ![2,2,6,0,1,0,0,0] ![5,2,6,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5959,valid5960⟩
def node5962 : Tree := (.bad r783)
theorem valid5962 : node5962.valid ![2,2,6,0,1,0,3,0] ![5,2,6,0,4,3,3,2]=true := by decide +kernel
def node5963 : Tree := .branch 6 3 node5961 node5962
theorem valid5963 : node5963.valid ![2,2,6,0,1,0,0,0] ![5,2,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5961,valid5962⟩
def node5964 : Tree := .branch 4 1 node5958 node5963
theorem valid5964 : node5964.valid ![2,2,6,0,0,0,0,0] ![5,2,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5958,valid5963⟩
def node5965 : Tree := .branch 0 2 node5957 node5964
theorem valid5965 : node5965.valid ![1,2,6,0,0,0,0,0] ![5,2,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5957,valid5964⟩
def node5966 : Tree := (.bad r2736)
theorem valid5966 : node5966.valid ![1,2,6,0,0,4,0,0] ![5,2,6,0,4,4,3,2]=true := by decide +kernel
def node5967 : Tree := .branch 5 4 node5965 node5966
theorem valid5967 : node5967.valid ![1,2,6,0,0,0,0,0] ![5,2,6,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5965,valid5966⟩
def node5968 : Tree := .branch 0 1 node5956 node5967
theorem valid5968 : node5968.valid ![0,2,6,0,0,0,0,0] ![5,2,6,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5956,valid5967⟩
def node5969 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r788))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r995))) (.bad r789))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r541))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r997))) (.branch 4 3 (.branch 5 1 .skip (.bad r545)) (.bad r792))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r543)) (.bad r791))) (.bad r544))) (.bad r790)) (.bad r996)))
theorem valid5969 : node5969.valid ![0,2,6,1,0,0,0,0] ![0,2,6,1,4,3,2,2]=true := by decide +kernel
def node5970 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r537))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r538))) (.bad r2741))) (.bad r789)) (.bad r2740))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 6 1 (.branch 5 2 .skip (.bad r541)) (.bad r2742))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r791)) (.bad r997))) (.bad r544)) (.bad r2672))) (.bad r790)) (.bad r996)))
theorem valid5970 : node5970.valid ![1,2,6,1,0,0,0,0] ![1,2,6,1,4,3,2,2]=true := by decide +kernel
def node5971 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r538))) (.bad r2741))) (.bad r789)) (.bad r2740))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2741))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r538)) (.bad r5361))) (.bad r995))) (.bad r789)) (.bad r2740))))
theorem valid5971 : node5971.valid ![2,2,6,1,0,0,0,0] ![5,2,6,1,0,3,2,2]=true := by decide +kernel
def node5972 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 6 1 (.branch 5 2 .skip (.bad r541)) (.bad r2742))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r791)) (.bad r997))) (.bad r544)) (.bad r2672))) (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 0 4 (.branch 5 1 .skip (.bad r540)) (.bad r5363))) (.bad r542))) (.branch 6 1 (.branch 5 1 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r541)) (.bad r5364))) (.bad r2742))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 .skip (.bad r5229))) (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r791)) (.bad r997))) (.bad r544)) (.bad r2672)))) (.bad r790)) (.bad r996))
theorem valid5972 : node5972.valid ![2,2,6,1,1,0,0,0] ![5,2,6,1,4,3,2,2]=true := by decide +kernel
def node5973 : Tree := .branch 4 1 node5971 node5972
theorem valid5973 : node5973.valid ![2,2,6,1,0,0,0,0] ![5,2,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5971,valid5972⟩
def node5974 : Tree := .branch 0 2 node5970 node5973
theorem valid5974 : node5974.valid ![1,2,6,1,0,0,0,0] ![5,2,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5970,valid5973⟩
def node5975 : Tree := .branch 0 1 node5969 node5974
theorem valid5975 : node5975.valid ![0,2,6,1,0,0,0,0] ![5,2,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5969,valid5974⟩
def node5976 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r551))) (.branch 5 2 (.branch 7 1 .skip (.bad r549)) (.bad r793))) (.bad r497)) (.bad r550))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r504))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r503)) (.bad r556))) (.bad r795))) (.bad r552)) (.bad r794)) (.bad r998)))
theorem valid5976 : node5976.valid ![0,2,6,2,0,0,0,0] ![0,2,6,2,3,3,2,2]=true := by decide +kernel
def node5977 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 4 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1000))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r559))) (.branch 5 1 (.branch 6 1 .skip (.bad r562)) (.bad r984))) (.bad r510)) (.bad r560))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r507)) (.bad r796)) (.bad r1001))) (.branch 5 2 (.branch 6 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r566))) (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r798))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 6 .skip (.branch 5 1 (.branch 3 7 .skip (.row 3)) (.bad r780))) (.branch 3 6 (.branch 5 1 .skip (.bad r798)) (.bad r567))) (.bad r779)) (.bad r987)) (.bad r799))) (.bad r563)) (.bad r985))) (.bad r558)) (.bad r797)) (.bad r557))
theorem valid5977 : node5977.valid ![0,2,6,3,0,0,0,0] ![0,2,6,7,3,3,2,2]=true := by decide +kernel
def node5978 : Tree := .branch 3 3 node5976 node5977
theorem valid5978 : node5978.valid ![0,2,6,2,0,0,0,0] ![0,2,6,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5976,valid5977⟩
def node5979 : Tree := (.branch 3 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549))) (.bad r551))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r504))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r795)) (.bad r2675))) (.bad r794)) (.bad r998))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r984)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2678)) (.bad r1001))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r796)) (.bad r1000))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r779)) (.bad r567)))) (.branch 3 5 (.branch 4 1 .skip (.bad r566)) (.bad r987))) (.branch 3 5 (.branch 4 1 (.branch 7 1 .skip (.bad r515)) (.bad r986)) (.bad r799))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r780)) (.bad r564)) (.bad r565)) (.bad r798))) (.bad r985))) (.bad r797)) (.bad r2677)))
theorem valid5979 : node5979.valid ![1,2,6,2,0,0,0,0] ![1,2,6,6,3,2,2,1]=true := by decide +kernel
def node5980 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549))) (.bad r551))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2676))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r795)) (.bad r2675))) (.bad r794)) (.bad r998))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r550)) (.bad r793)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r496)) (.bad r549)) (.bad r5367))) (.bad r551))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r6526))) (.bad r2676))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r556)) (.bad r5231))) (.bad r795)) (.bad r2675))) (.bad r794)) (.bad r998))))
theorem valid5980 : node5980.valid ![2,2,6,2,0,0,0,0] ![5,2,6,2,3,2,2,1]=true := by decide +kernel
def node5981 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r984)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2678)) (.bad r1001))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r796)) (.bad r1000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r799))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r3753))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r567)) (.bad r566)) (.bad r986)) (.bad r798))) (.bad r985)) (.bad r3752)))
theorem valid5981 : node5981.valid ![2,2,6,3,0,0,0,0] ![2,2,6,6,2,2,1,1]=true := by decide +kernel
def node5982 : Tree := (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 5 2 .skip (.branch 0 4 .skip (.bad r5232))) (.branch 5 2 (.branch 0 5 .skip (.bad r6527)) (.bad r560))) (.bad r984))) (.branch 4 1 (.branch 5 1 .skip (.bad r2678)) (.bad r1001))) (.branch 5 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r562)) (.bad r5233))) (.bad r796)) (.bad r1000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 0 4 .skip (.bad r5235))) (.branch 0 4 (.branch 3 5 .skip (.bad r987)) (.bad r5234))) (.branch 3 5 (.branch 7 1 (.branch 0 5 .skip (.bad r6528)) (.bad r515)) (.bad r799))) (.branch 0 4 (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r3753)) (.bad r5371))) (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r566)) (.bad r986)) (.bad r798)) (.bad r4573))) (.bad r985)) (.bad r3752)))
theorem valid5982 : node5982.valid ![3,2,6,3,0,0,0,0] ![5,2,6,6,2,2,1,1]=true := by decide +kernel
def node5983 : Tree := .branch 0 3 node5981 node5982
theorem valid5983 : node5983.valid ![2,2,6,3,0,0,0,0] ![5,2,6,6,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5981,valid5982⟩
def node5984 : Tree := (.bad r797)
theorem valid5984 : node5984.valid ![2,2,6,3,3,0,0,0] ![5,2,6,6,3,2,1,1]=true := by decide +kernel
def node5985 : Tree := .branch 4 3 node5983 node5984
theorem valid5985 : node5985.valid ![2,2,6,3,0,0,0,0] ![5,2,6,6,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5983,valid5984⟩
def node5986 : Tree := (.bad r2677)
theorem valid5986 : node5986.valid ![2,2,6,3,0,0,2,0] ![5,2,6,6,3,2,2,1]=true := by decide +kernel
def node5987 : Tree := .branch 6 2 node5985 node5986
theorem valid5987 : node5987.valid ![2,2,6,3,0,0,0,0] ![5,2,6,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5985,valid5986⟩
def node5988 : Tree := .branch 3 3 node5980 node5987
theorem valid5988 : node5988.valid ![2,2,6,2,0,0,0,0] ![5,2,6,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5980,valid5987⟩
def node5989 : Tree := .branch 0 2 node5979 node5988
theorem valid5989 : node5989.valid ![1,2,6,2,0,0,0,0] ![5,2,6,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5979,valid5988⟩
def node5990 : Tree := (.bad r2744)
theorem valid5990 : node5990.valid ![1,2,6,7,0,0,0,0] ![5,2,6,7,3,2,2,1]=true := by decide +kernel
def node5991 : Tree := .branch 3 7 node5989 node5990
theorem valid5991 : node5991.valid ![1,2,6,2,0,0,0,0] ![5,2,6,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5989,valid5990⟩
def node5992 : Tree := (.bad r2674)
theorem valid5992 : node5992.valid ![1,2,6,2,0,3,0,0] ![5,2,6,7,3,3,2,1]=true := by decide +kernel
def node5993 : Tree := .branch 5 3 node5991 node5992
theorem valid5993 : node5993.valid ![1,2,6,2,0,0,0,0] ![5,2,6,7,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5991,valid5992⟩
def node5994 : Tree := (.bad r2743)
theorem valid5994 : node5994.valid ![1,2,6,2,0,0,0,2] ![5,2,6,7,3,3,2,2]=true := by decide +kernel
def node5995 : Tree := .branch 7 2 node5993 node5994
theorem valid5995 : node5995.valid ![1,2,6,2,0,0,0,0] ![5,2,6,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5993,valid5994⟩
def node5996 : Tree := .branch 0 1 node5978 node5995
theorem valid5996 : node5996.valid ![0,2,6,2,0,0,0,0] ![5,2,6,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5978,valid5995⟩
def node5997 : Tree := (.bad r982)
theorem valid5997 : node5997.valid ![0,2,6,2,4,0,0,0] ![5,2,6,7,4,3,2,2]=true := by decide +kernel
def node5998 : Tree := .branch 4 4 node5996 node5997
theorem valid5998 : node5998.valid ![0,2,6,2,0,0,0,0] ![5,2,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5996,valid5997⟩
def node5999 : Tree := .branch 3 2 node5975 node5998
theorem valid5999 : node5999.valid ![0,2,6,1,0,0,0,0] ![5,2,6,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5975,valid5998⟩
def node6000 : Tree := (.bad r539)
theorem valid6000 : node6000.valid ![0,2,6,1,0,4,0,0] ![5,2,6,7,4,4,2,2]=true := by decide +kernel
def node6001 : Tree := .branch 5 4 node5999 node6000
theorem valid6001 : node6001.valid ![0,2,6,1,0,0,0,0] ![5,2,6,7,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5999,valid6000⟩
def node6002 : Tree := (.bad r994)
theorem valid6002 : node6002.valid ![0,2,6,1,0,0,3,0] ![5,2,6,7,4,4,3,2]=true := by decide +kernel
def node6003 : Tree := .branch 6 3 node6001 node6002
theorem valid6003 : node6003.valid ![0,2,6,1,0,0,0,0] ![5,2,6,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6001,valid6002⟩
def node6004 : Tree := .branch 3 1 node5968 node6003
theorem valid6004 : node6004.valid ![0,2,6,0,0,0,0,0] ![5,2,6,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5968,valid6003⟩
def node6005 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r782))) (.branch 5 3 (.branch 7 1 .skip (.bad r526)) (.bad r989))) (.bad r475)) (.bad r781))) (.bad r525))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r528)) (.bad r784)) (.bad r991))) (.bad r990))) (.branch 7 2 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1192))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r534))) (.branch 5 1 (.branch 6 1 .skip (.bad r787)) (.bad r1180))) (.bad r532)) (.bad r786))) (.branch 4 3 (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r992)) (.bad r1193))) (.bad r785))) (.bad r1191)) (.bad r529)) (.bad r783)))
theorem valid6005 : node6005.valid ![0,3,6,0,0,0,0,0] ![0,3,6,0,4,4,3,2]=true := by decide +kernel
def node6006 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2812))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r782))) (.bad r525)) (.bad r2813))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r528)) (.bad r784)) (.bad r991))) (.bad r990))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r1180)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2739)) (.bad r1193))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r787)) (.bad r992)) (.bad r1192))) (.bad r785)) (.bad r2738))) (.bad r783)) (.bad r1191)))
theorem valid6006 : node6006.valid ![1,3,6,0,0,0,0,0] ![1,3,6,0,4,3,3,2]=true := by decide +kernel
def node6007 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2812))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526))) (.bad r782))) (.bad r525)) (.bad r2813))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 6 3 .skip (.bad r5536))) (.bad r2812))) (.bad r1190))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r781)) (.bad r989)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r474)) (.bad r526)) (.bad r5537))) (.bad r782))) (.bad r525)) (.bad r2813))))
theorem valid6007 : node6007.valid ![2,3,6,0,0,0,0,0] ![5,3,6,0,0,3,3,2]=true := by decide +kernel
def node6008 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r784))) (.branch 6 1 (.branch 7 1 .skip (.bad r991)) (.bad r2737))) (.bad r528)) (.bad r990))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r786)) (.bad r1180)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2739)) (.bad r1193))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r787)) (.bad r992)) (.bad r1192))) (.bad r785)) (.bad r2738)))
theorem valid6008 : node6008.valid ![2,3,6,0,1,0,0,0] ![2,3,6,0,4,2,2,2]=true := by decide +kernel
def node6009 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r784))) (.branch 6 1 (.branch 7 1 .skip (.bad r991)) (.bad r2737))) (.bad r528)) (.bad r990))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r990)) (.bad r2737)))) (.branch 6 1 (.branch 5 2 .skip (.bad r991)) (.bad r5541))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2737))) (.bad r6802))) (.bad r6801))) (.bad r5540))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1193))) (.branch 4 3 (.branch 7 1 .skip (.bad r992)) (.bad r4660))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1180)) (.bad r5542))) (.bad r2739)) (.bad r1192))) (.bad r785)) (.bad r2738)) (.bad r4659)))
theorem valid6009 : node6009.valid ![3,3,6,0,1,0,0,0] ![5,3,6,0,4,2,2,2]=true := by decide +kernel
def node6010 : Tree := .branch 0 3 node6008 node6009
theorem valid6010 : node6010.valid ![2,3,6,0,1,0,0,0] ![5,3,6,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6008,valid6009⟩
def node6011 : Tree := (.bad r783)
theorem valid6011 : node6011.valid ![2,3,6,0,1,0,3,0] ![5,3,6,0,4,2,3,2]=true := by decide +kernel
def node6012 : Tree := .branch 6 3 node6010 node6011
theorem valid6012 : node6012.valid ![2,3,6,0,1,0,0,0] ![5,3,6,0,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6010,valid6011⟩
def node6013 : Tree := (.bad r1191)
theorem valid6013 : node6013.valid ![2,3,6,0,1,3,0,0] ![5,3,6,0,4,3,3,2]=true := by decide +kernel
def node6014 : Tree := .branch 5 3 node6012 node6013
theorem valid6014 : node6014.valid ![2,3,6,0,1,0,0,0] ![5,3,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6012,valid6013⟩
def node6015 : Tree := .branch 4 1 node6007 node6014
theorem valid6015 : node6015.valid ![2,3,6,0,0,0,0,0] ![5,3,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6007,valid6014⟩
def node6016 : Tree := .branch 0 2 node6006 node6015
theorem valid6016 : node6016.valid ![1,3,6,0,0,0,0,0] ![5,3,6,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6006,valid6015⟩
def node6017 : Tree := (.bad r2736)
theorem valid6017 : node6017.valid ![1,3,6,0,0,4,0,0] ![5,3,6,0,4,4,3,2]=true := by decide +kernel
def node6018 : Tree := .branch 5 4 node6016 node6017
theorem valid6018 : node6018.valid ![1,3,6,0,0,0,0,0] ![5,3,6,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6016,valid6017⟩
def node6019 : Tree := .branch 0 1 node6005 node6018
theorem valid6019 : node6019.valid ![0,3,6,0,0,0,0,0] ![5,3,6,0,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6005,valid6018⟩
def node6020 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1194))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r995))) (.bad r789))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r542))) (.bad r1196))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r1184))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r791)) (.bad r997))) (.bad r1183))) (.bad r790)) (.bad r996)) (.bad r1195)))
theorem valid6020 : node6020.valid ![0,3,6,1,0,0,0,0] ![0,3,6,1,4,3,2,2]=true := by decide +kernel
def node6021 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1197))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r549))) (.branch 6 1 (.branch 7 1 .skip (.bad r551)) (.bad r793))) (.bad r497)) (.bad r550))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r1187))) (.branch 4 2 (.branch 7 1 .skip (.bad r553)) (.bad r999))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r556)) (.bad r795)) (.bad r1186))) (.bad r552)) (.bad r794)) (.bad r998)))
theorem valid6021 : node6021.valid ![0,3,6,2,0,0,0,0] ![0,3,6,2,3,2,2,2]=true := by decide +kernel
def node6022 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r560)) (.bad r984)))) (.branch 4 1 (.branch 5 1 .skip (.bad r1189)) (.bad r1001))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r562)) (.bad r796)) (.bad r1000))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 5 .skip (.bad r987))) (.branch 3 5 (.branch 7 1 .skip (.bad r515)) (.bad r799))) (.branch 3 5 (.branch 6 1 (.branch 7 1 .skip (.bad r564)) (.bad r565)) (.bad r1199))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.bad r567)) (.bad r566)) (.bad r986)) (.bad r798))) (.bad r985)) (.bad r1198))) (.bad r797)) (.bad r557)) (.bad r1188))
theorem valid6022 : node6022.valid ![0,3,6,3,0,0,0,0] ![0,3,6,6,3,2,2,2]=true := by decide +kernel
def node6023 : Tree := .branch 3 3 node6021 node6022
theorem valid6023 : node6023.valid ![0,3,6,2,0,0,0,0] ![0,3,6,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6021,valid6022⟩
def node6024 : Tree := (.bad r982)
theorem valid6024 : node6024.valid ![0,3,6,2,4,0,0,0] ![0,3,6,6,4,2,2,2]=true := by decide +kernel
def node6025 : Tree := .branch 4 4 node6023 node6024
theorem valid6025 : node6025.valid ![0,3,6,2,0,0,0,0] ![0,3,6,6,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6023,valid6024⟩
def node6026 : Tree := (.bad r1185)
theorem valid6026 : node6026.valid ![0,3,6,2,0,3,0,0] ![0,3,6,6,4,3,2,2]=true := by decide +kernel
def node6027 : Tree := .branch 5 3 node6025 node6026
theorem valid6027 : node6027.valid ![0,3,6,2,0,0,0,0] ![0,3,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6025,valid6026⟩
def node6028 : Tree := .branch 3 2 node6020 node6027
theorem valid6028 : node6028.valid ![0,3,6,1,0,0,0,0] ![0,3,6,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6020,valid6027⟩
def node6029 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r487))) (.branch 5 2 (.branch 7 1 .skip (.bad r995)) (.bad r1194))) (.bad r789)) (.bad r2740))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r542))) (.bad r1196))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r1184))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r545)) (.bad r791)) (.bad r997))) (.bad r1183))) (.bad r790)) (.bad r996)) (.bad r1195)))
theorem valid6029 : node6029.valid ![1,3,6,1,0,0,0,0] ![1,3,6,1,4,3,2,2]=true := by decide +kernel

end
end Profile61

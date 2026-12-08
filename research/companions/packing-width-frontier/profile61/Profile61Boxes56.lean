import Profile61Boxes55
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows24
import Profile61Rows29
import Profile61Rows3
import Profile61Rows32
import Profile61Rows37
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5040 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r457)) (.bad r459)) (.bad r517))) (.bad r516))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r396)) (.bad r458))) (.bad r460)) (.bad r515))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 6 .skip (.bad r2606))) (.branch 3 6 (.branch 4 1 .skip (.bad r521)) (.bad r523))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r522)) (.bad r2610))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r519)) (.bad r2609))) (.bad r463)) (.bad r520))) (.bad r456)) (.bad r2608)) (.bad r514))
theorem valid5040 : node5040.valid ![1,0,5,4,0,0,0,0] ![1,0,5,7,3,3,2,2]=true := by decide +kernel
def node5041 : Tree := .branch 3 4 node5039 node5040
theorem valid5041 : node5041.valid ![1,0,5,3,0,0,0,0] ![1,0,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5039,valid5040⟩
def node5042 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r507))) (.bad r506))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r512)))) (.branch 4 2 (.branch 5 1 .skip (.bad r511)) (.bad r3561))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r509)) (.bad r3560))) (.bad r449)) (.bad r510)))
theorem valid5042 : node5042.valid ![2,0,5,3,0,0,0,0] ![2,0,5,3,3,2,2,2]=true := by decide +kernel
def node5043 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r507))) (.bad r506))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r448))) (.branch 6 1 (.branch 7 1 .skip (.bad r507)) (.bad r508))) (.bad r388)) (.bad r506))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r507))) (.bad r6352)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r512)))) (.branch 4 2 (.branch 5 1 .skip (.bad r511)) (.bad r3561))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r509)) (.bad r3560))) (.bad r449)) (.bad r510)))
theorem valid5043 : node5043.valid ![3,0,5,3,0,0,0,0] ![5,0,5,3,3,2,2,2]=true := by decide +kernel
def node5044 : Tree := .branch 0 3 node5042 node5043
theorem valid5044 : node5044.valid ![2,0,5,3,0,0,0,0] ![5,0,5,3,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5042,valid5043⟩
def node5045 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r516))) (.branch 5 1 (.branch 4 2 .skip (.bad r460)) (.bad r3563))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r455)) (.bad r459))) (.bad r517)) (.bad r515))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 6 .skip (.bad r2606))) (.branch 3 6 (.branch 4 1 .skip (.bad r521)) (.bad r523))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r522)) (.bad r2610))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r2607)) (.bad r464)) (.bad r519)) (.bad r2609))) (.bad r520)))
theorem valid5045 : node5045.valid ![2,0,5,4,0,0,0,0] ![2,0,5,7,2,2,1,1]=true := by decide +kernel
def node5046 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r516)) (.bad r518)))) (.branch 5 1 (.branch 4 2 .skip (.bad r460)) (.bad r3563))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r455)) (.bad r459)) (.bad r5117))) (.bad r517)) (.bad r515))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.branch 3 6 (.branch 0 5 .skip (.bad r6357)) (.bad r2606))) (.bad r3564))) (.branch 3 6 (.branch 4 1 .skip (.bad r521)) (.bad r523))) (.branch 3 6 (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r522)) (.bad r2610))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r2607)) (.bad r464)) (.bad r519)) (.bad r2609))) (.bad r520)))
theorem valid5046 : node5046.valid ![3,0,5,4,0,0,0,0] ![5,0,5,7,2,2,1,1]=true := by decide +kernel
def node5047 : Tree := .branch 0 3 node5045 node5046
theorem valid5047 : node5047.valid ![2,0,5,4,0,0,0,0] ![5,0,5,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5045,valid5046⟩
def node5048 : Tree := (.bad r2608)
theorem valid5048 : node5048.valid ![2,0,5,4,3,0,0,0] ![5,0,5,7,3,2,1,1]=true := by decide +kernel
def node5049 : Tree := .branch 4 3 node5047 node5048
theorem valid5049 : node5049.valid ![2,0,5,4,0,0,0,0] ![5,0,5,7,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5047,valid5048⟩
def node5050 : Tree := (.bad r514)
theorem valid5050 : node5050.valid ![2,0,5,4,0,0,0,2] ![5,0,5,7,3,2,1,2]=true := by decide +kernel
def node5051 : Tree := .branch 7 2 node5049 node5050
theorem valid5051 : node5051.valid ![2,0,5,4,0,0,0,0] ![5,0,5,7,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5049,valid5050⟩
def node5052 : Tree := (.bad r3562)
theorem valid5052 : node5052.valid ![2,0,5,4,0,0,2,0] ![5,0,5,7,3,2,2,2]=true := by decide +kernel
def node5053 : Tree := .branch 6 2 node5051 node5052
theorem valid5053 : node5053.valid ![2,0,5,4,0,0,0,0] ![5,0,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5051,valid5052⟩
def node5054 : Tree := .branch 3 4 node5044 node5053
theorem valid5054 : node5054.valid ![2,0,5,3,0,0,0,0] ![5,0,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5044,valid5053⟩
def node5055 : Tree := (.bad r3559)
theorem valid5055 : node5055.valid ![2,0,5,3,0,3,0,0] ![5,0,5,7,3,3,2,2]=true := by decide +kernel
def node5056 : Tree := .branch 5 3 node5054 node5055
theorem valid5056 : node5056.valid ![2,0,5,3,0,0,0,0] ![5,0,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5054,valid5055⟩
def node5057 : Tree := .branch 0 2 node5041 node5056
theorem valid5057 : node5057.valid ![1,0,5,3,0,0,0,0] ![5,0,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5041,valid5056⟩
def node5058 : Tree := (.bad r513)
theorem valid5058 : node5058.valid ![1,0,5,3,4,0,0,0] ![5,0,5,7,4,3,2,2]=true := by decide +kernel
def node5059 : Tree := .branch 4 4 node5057 node5058
theorem valid5059 : node5059.valid ![1,0,5,3,0,0,0,0] ![5,0,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5057,valid5058⟩
def node5060 : Tree := (.bad r447)
theorem valid5060 : node5060.valid ![1,0,5,3,0,0,3,0] ![5,0,5,7,4,3,3,2]=true := by decide +kernel
def node5061 : Tree := .branch 6 3 node5059 node5060
theorem valid5061 : node5061.valid ![1,0,5,3,0,0,0,0] ![5,0,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5059,valid5060⟩
def node5062 : Tree := .branch 3 3 node5038 node5061
theorem valid5062 : node5062.valid ![1,0,5,2,0,0,0,0] ![5,0,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5038,valid5061⟩
def node5063 : Tree := .branch 0 1 node5033 node5062
theorem valid5063 : node5063.valid ![0,0,5,2,0,0,0,0] ![5,0,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5033,valid5062⟩
def node5064 : Tree := (.bad r505)
theorem valid5064 : node5064.valid ![0,0,5,2,5,0,0,0] ![5,0,5,7,5,3,3,2]=true := by decide +kernel
def node5065 : Tree := .branch 4 5 node5063 node5064
theorem valid5065 : node5065.valid ![0,0,5,2,0,0,0,0] ![5,0,5,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5063,valid5064⟩
def node5066 : Tree := (.bad r498)
theorem valid5066 : node5066.valid ![0,0,5,2,0,4,0,0] ![5,0,5,7,5,4,3,2]=true := by decide +kernel
def node5067 : Tree := .branch 5 4 node5065 node5066
theorem valid5067 : node5067.valid ![0,0,5,2,0,0,0,0] ![5,0,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5065,valid5066⟩
def node5068 : Tree := .branch 3 2 node5024 node5067
theorem valid5068 : node5068.valid ![0,0,5,1,0,0,0,0] ![5,0,5,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5024,valid5067⟩
def node5069 : Tree := (.bad r438)
theorem valid5069 : node5069.valid ![0,0,5,1,6,0,0,0] ![5,0,5,7,6,4,3,2]=true := by decide +kernel
def node5070 : Tree := .branch 4 6 node5068 node5069
theorem valid5070 : node5070.valid ![0,0,5,1,0,0,0,0] ![5,0,5,7,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5068,valid5069⟩
def node5071 : Tree := (.bad r485)
theorem valid5071 : node5071.valid ![0,0,5,1,0,0,0,3] ![5,0,5,7,6,4,3,3]=true := by decide +kernel
def node5072 : Tree := .branch 7 3 node5070 node5071
theorem valid5072 : node5072.valid ![0,0,5,1,0,0,0,0] ![5,0,5,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5070,valid5071⟩
def node5073 : Tree := .branch 3 1 node5011 node5072
theorem valid5073 : node5073.valid ![0,0,5,0,0,0,0,0] ![5,0,5,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5011,valid5072⟩
def node5074 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r287)) (.bad r418))) (.bad r475))) (.bad r354)))
theorem valid5074 : node5074.valid ![0,1,5,0,0,0,0,0] ![0,1,5,0,0,4,3,3]=true := by decide +kernel
def node5075 : Tree := (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r291)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r480)) (.bad r760))) (.bad r360)) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r484))) (.branch 5 1 (.branch 4 5 .skip (.bad r427)) (.bad r762))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r426))) (.bad r483)) (.bad r481))) (.bad r425)) (.bad r424)) (.bad r761))) (.bad r422))) (.bad r759)) (.bad r419))
theorem valid5075 : node5075.valid ![0,1,5,0,1,0,0,0] ![0,1,5,0,5,4,3,3]=true := by decide +kernel
def node5076 : Tree := .branch 4 1 node5074 node5075
theorem valid5076 : node5076.valid ![0,1,5,0,0,0,0,0] ![0,1,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5074,valid5075⟩
def node5077 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r355))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r475))) (.bad r354))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r475))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 6 1 (.branch 5 4 .skip (.bad r356)) (.bad r4489))) (.bad r475))) (.bad r4488))) (.bad r354))))
theorem valid5077 : node5077.valid ![1,1,5,0,0,0,0,0] ![5,1,5,0,0,4,3,3]=true := by decide +kernel
def node5078 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r480)) (.bad r760))) (.bad r360)) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r482))) (.branch 5 1 (.branch 4 5 .skip (.bad r427)) (.bad r762))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r426))) (.bad r483)) (.bad r481))) (.bad r425)) (.bad r424)) (.bad r761))) (.bad r422)))
theorem valid5078 : node5078.valid ![1,1,5,0,1,0,0,0] ![1,1,5,0,5,3,3,2]=true := by decide +kernel
def node5079 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.bad r357))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r477)))) (.bad r4490))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r290)) (.bad r358))) (.bad r421))) (.bad r357)) (.bad r4491))))
theorem valid5079 : node5079.valid ![2,1,5,0,1,0,0,0] ![5,1,5,0,1,3,3,2]=true := by decide +kernel
def node5080 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r482)) (.bad r484)))) (.branch 4 4 (.branch 5 1 .skip (.bad r762)) (.bad r3656))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r3655))) (.bad r424)) (.bad r761)))
theorem valid5080 : node5080.valid ![2,1,5,0,2,0,0,0] ![2,1,5,0,5,2,2,2]=true := by decide +kernel
def node5081 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r360)) (.bad r423)) (.bad r480))) (.bad r479))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r423))) (.branch 6 1 (.branch 7 1 .skip (.bad r480)) (.bad r760))) (.bad r360)) (.bad r479))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r760)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.bad r6505)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r482)) (.bad r484)))) (.branch 4 4 (.branch 5 1 .skip (.bad r762)) (.bad r3656))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r483)) (.bad r481)) (.bad r3655))) (.bad r424)) (.bad r761)))
theorem valid5081 : node5081.valid ![3,1,5,0,2,0,0,0] ![5,1,5,0,5,2,2,2]=true := by decide +kernel
def node5082 : Tree := .branch 0 3 node5080 node5081
theorem valid5082 : node5082.valid ![2,1,5,0,2,0,0,0] ![5,1,5,0,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5080,valid5081⟩
def node5083 : Tree := (.bad r422)
theorem valid5083 : node5083.valid ![2,1,5,0,2,0,3,0] ![5,1,5,0,5,2,3,2]=true := by decide +kernel
def node5084 : Tree := .branch 6 3 node5082 node5083
theorem valid5084 : node5084.valid ![2,1,5,0,2,0,0,0] ![5,1,5,0,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5082,valid5083⟩
def node5085 : Tree := (.bad r3654)
theorem valid5085 : node5085.valid ![2,1,5,0,2,3,0,0] ![5,1,5,0,5,3,3,2]=true := by decide +kernel
def node5086 : Tree := .branch 5 3 node5084 node5085
theorem valid5086 : node5086.valid ![2,1,5,0,2,0,0,0] ![5,1,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5084,valid5085⟩
def node5087 : Tree := .branch 4 2 node5079 node5086
theorem valid5087 : node5087.valid ![2,1,5,0,1,0,0,0] ![5,1,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5079,valid5086⟩
def node5088 : Tree := .branch 0 2 node5078 node5087
theorem valid5088 : node5088.valid ![1,1,5,0,1,0,0,0] ![5,1,5,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5078,valid5087⟩
def node5089 : Tree := (.bad r759)
theorem valid5089 : node5089.valid ![1,1,5,0,1,4,0,0] ![5,1,5,0,5,4,3,2]=true := by decide +kernel
def node5090 : Tree := .branch 5 4 node5088 node5089
theorem valid5090 : node5090.valid ![1,1,5,0,1,0,0,0] ![5,1,5,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5088,valid5089⟩
def node5091 : Tree := (.bad r419)
theorem valid5091 : node5091.valid ![1,1,5,0,1,0,0,3] ![5,1,5,0,5,4,3,3]=true := by decide +kernel
def node5092 : Tree := .branch 7 3 node5090 node5091
theorem valid5092 : node5092.valid ![1,1,5,0,1,0,0,0] ![5,1,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5090,valid5091⟩
def node5093 : Tree := .branch 4 1 node5077 node5092
theorem valid5093 : node5093.valid ![1,1,5,0,0,0,0,0] ![5,1,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5077,valid5092⟩
def node5094 : Tree := .branch 0 1 node5076 node5093
theorem valid5094 : node5094.valid ![0,1,5,0,0,0,0,0] ![5,1,5,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5076,valid5093⟩
def node5095 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r487)) (.bad r764))) (.bad r368)) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r766))) (.bad r432)) (.bad r765))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r767))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r495))) (.branch 4 4 (.branch 7 1 .skip (.bad r436)) (.bad r768))) (.bad r435)) (.bad r493))) (.bad r491)) (.bad r490))) (.bad r433)) (.bad r488)))
theorem valid5095 : node5095.valid ![0,1,5,1,0,0,0,0] ![0,1,5,1,5,4,3,2]=true := by decide +kernel
def node5096 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r487)) (.bad r764))) (.bad r368)) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r766))) (.bad r432)) (.bad r765))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r435)) (.bad r492)) (.bad r495))) (.bad r493))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r373)) (.bad r436))) (.bad r494)) (.bad r767))) (.bad r491)) (.bad r490))) (.bad r433)) (.bad r488)))
theorem valid5096 : node5096.valid ![1,1,5,1,0,0,0,0] ![1,1,5,1,4,4,3,2]=true := by decide +kernel
def node5097 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.bad r429)))
theorem valid5097 : node5097.valid ![2,1,5,1,0,0,0,0] ![2,1,5,1,0,3,3,2]=true := by decide +kernel
def node5098 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r487))) (.bad r486))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r430))) (.branch 6 1 (.branch 7 1 .skip (.bad r487)) (.bad r764))) (.bad r368)) (.bad r486))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r764)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r6508)))) (.bad r429)))
theorem valid5098 : node5098.valid ![3,1,5,1,0,0,0,0] ![5,1,5,1,0,3,3,2]=true := by decide +kernel
def node5099 : Tree := .branch 0 3 node5097 node5098
theorem valid5099 : node5099.valid ![2,1,5,1,0,0,0,0] ![5,1,5,1,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5097,valid5098⟩
def node5100 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r766)) (.bad r3658))) (.bad r432)) (.bad r765))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r493))) (.branch 5 1 (.branch 4 4 .skip (.bad r494)) (.bad r3660))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r492))) (.bad r495)) (.bad r767))) (.bad r491)) (.bad r490)) (.bad r3659)))
theorem valid5100 : node5100.valid ![2,1,5,1,1,0,0,0] ![2,1,5,1,4,3,2,2]=true := by decide +kernel
def node5101 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r766))) (.branch 5 2 (.branch 7 1 .skip (.bad r489)) (.bad r3658))) (.bad r432)) (.bad r765))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r768)))) (.branch 5 1 (.branch 4 4 .skip (.bad r494)) (.bad r3660))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r492)) (.bad r5213))) (.bad r495)) (.bad r767))) (.bad r491)) (.bad r490)) (.bad r3659)))
theorem valid5101 : node5101.valid ![3,1,5,1,1,0,0,0] ![5,1,5,1,4,3,2,2]=true := by decide +kernel
def node5102 : Tree := .branch 0 3 node5100 node5101
theorem valid5102 : node5102.valid ![2,1,5,1,1,0,0,0] ![5,1,5,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5100,valid5101⟩
def node5103 : Tree := (.bad r488)
theorem valid5103 : node5103.valid ![2,1,5,1,1,0,3,0] ![5,1,5,1,4,3,3,2]=true := by decide +kernel
def node5104 : Tree := .branch 6 3 node5102 node5103
theorem valid5104 : node5104.valid ![2,1,5,1,1,0,0,0] ![5,1,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5102,valid5103⟩
def node5105 : Tree := .branch 4 1 node5099 node5104
theorem valid5105 : node5105.valid ![2,1,5,1,0,0,0,0] ![5,1,5,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5099,valid5104⟩
def node5106 : Tree := (.bad r3657)
theorem valid5106 : node5106.valid ![2,1,5,1,0,4,0,0] ![5,1,5,1,4,4,3,2]=true := by decide +kernel
def node5107 : Tree := .branch 5 4 node5105 node5106
theorem valid5107 : node5107.valid ![2,1,5,1,0,0,0,0] ![5,1,5,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5105,valid5106⟩
def node5108 : Tree := .branch 0 2 node5096 node5107
theorem valid5108 : node5108.valid ![1,1,5,1,0,0,0,0] ![5,1,5,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5096,valid5107⟩
def node5109 : Tree := (.bad r2665)
theorem valid5109 : node5109.valid ![1,1,5,1,5,0,0,0] ![5,1,5,1,5,4,3,2]=true := by decide +kernel
def node5110 : Tree := .branch 4 5 node5108 node5109
theorem valid5110 : node5110.valid ![1,1,5,1,0,0,0,0] ![5,1,5,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5108,valid5109⟩
def node5111 : Tree := .branch 0 1 node5095 node5110
theorem valid5111 : node5111.valid ![0,1,5,1,0,0,0,0] ![5,1,5,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5095,valid5110⟩
def node5112 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r770))) (.bad r497))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r441))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r773))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r446)) (.bad r502)) (.bad r503))) (.bad r501)) (.bad r772))) (.bad r500)) (.bad r771)))
theorem valid5112 : node5112.valid ![0,1,5,2,0,0,0,0] ![0,1,5,2,4,3,2,2]=true := by decide +kernel
def node5113 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r507))) (.bad r506))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r452)) (.bad r512)))) (.branch 4 2 (.branch 5 1 .skip (.bad r511)) (.bad r776))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r454)) (.bad r509)) (.bad r775))) (.bad r449)) (.bad r510)))
theorem valid5113 : node5113.valid ![0,1,5,3,0,0,0,0] ![0,1,5,3,3,2,2,2]=true := by decide +kernel
def node5114 : Tree := (.branch 6 2 (.branch 7 2 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r455))) (.bad r778))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r460))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r517))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r458)) (.bad r459)) (.bad r518))) (.bad r516))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 7 1 .skip (.bad r470))) (.branch 7 1 (.branch 3 7 .skip (.bad r471)) (.bad r462))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r519)) (.bad r780))) (.branch 6 1 (.branch 7 1 (.branch 3 6 .skip (.branch 3 7 (.branch 5 1 .skip (.bad r469)) (.bad r758))) (.bad r521)) (.bad r522))) (.bad r520)) (.bad r779))) (.bad r514)) (.bad r777))
theorem valid5114 : node5114.valid ![0,1,5,4,0,0,0,0] ![0,1,5,7,3,2,2,2]=true := by decide +kernel
def node5115 : Tree := .branch 3 4 node5113 node5114
theorem valid5115 : node5115.valid ![0,1,5,3,0,0,0,0] ![0,1,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5113,valid5114⟩
def node5116 : Tree := (.bad r513)
theorem valid5116 : node5116.valid ![0,1,5,3,4,0,0,0] ![0,1,5,7,4,2,2,2]=true := by decide +kernel
def node5117 : Tree := .branch 4 4 node5115 node5116
theorem valid5117 : node5117.valid ![0,1,5,3,0,0,0,0] ![0,1,5,7,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5115,valid5116⟩
def node5118 : Tree := (.bad r774)
theorem valid5118 : node5118.valid ![0,1,5,3,0,3,0,0] ![0,1,5,7,4,3,2,2]=true := by decide +kernel
def node5119 : Tree := .branch 5 3 node5117 node5118
theorem valid5119 : node5119.valid ![0,1,5,3,0,0,0,0] ![0,1,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5117,valid5118⟩
def node5120 : Tree := .branch 3 3 node5112 node5119
theorem valid5120 : node5120.valid ![0,1,5,2,0,0,0,0] ![0,1,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5112,valid5119⟩
def node5121 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r770))) (.bad r497))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r773))) (.branch 4 3 (.branch 7 1 .skip (.bad r502)) (.bad r2666))) (.bad r501)) (.bad r772))) (.bad r500)) (.bad r771)))
theorem valid5121 : node5121.valid ![1,1,5,2,0,0,0,0] ![1,1,5,2,4,3,2,2]=true := by decide +kernel
def node5122 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r439))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r3662))) (.bad r497)) (.bad r3661))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3662))) (.branch 7 1 (.branch 5 3 .skip (.bad r440)) (.bad r770))) (.bad r497)) (.bad r3661))))
theorem valid5122 : node5122.valid ![2,1,5,2,0,0,0,0] ![5,1,5,2,0,3,2,2]=true := by decide +kernel
def node5123 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r3663))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r504))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r773))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r502)) (.bad r503)) (.bad r2666))) (.bad r501)) (.bad r772))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r3663))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r6351))) (.bad r504))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r773))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r502)) (.bad r503)) (.bad r2666))) (.bad r501)) (.bad r772)))) (.bad r500)) (.bad r771))
theorem valid5123 : node5123.valid ![2,1,5,2,1,0,0,0] ![5,1,5,2,4,3,2,2]=true := by decide +kernel
def node5124 : Tree := .branch 4 1 node5122 node5123
theorem valid5124 : node5124.valid ![2,1,5,2,0,0,0,0] ![5,1,5,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5122,valid5123⟩
def node5125 : Tree := .branch 0 2 node5121 node5124
theorem valid5125 : node5125.valid ![1,1,5,2,0,0,0,0] ![5,1,5,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5121,valid5124⟩
def node5126 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r388)) (.bad r448)) (.bad r507))) (.bad r506))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r512)) (.bad r511)) (.bad r775))) (.bad r449)) (.bad r510)) (.bad r2667)))
theorem valid5126 : node5126.valid ![1,1,5,3,0,0,0,0] ![1,1,5,3,3,2,2,2]=true := by decide +kernel
def node5127 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r516)) (.bad r518)))) (.branch 4 1 (.branch 5 1 .skip (.bad r778)) (.bad r2670))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r517)) (.bad r515)) (.bad r2669))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r523))) (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r2610))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r519)) (.bad r780))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.bad r758)) (.bad r521)) (.bad r522)) (.bad r2609))) (.bad r520)) (.bad r779))) (.bad r2608)) (.bad r514)) (.bad r777))
theorem valid5127 : node5127.valid ![1,1,5,4,0,0,0,0] ![1,1,5,7,3,2,2,2]=true := by decide +kernel
def node5128 : Tree := .branch 3 4 node5126 node5127
theorem valid5128 : node5128.valid ![1,1,5,3,0,0,0,0] ![1,1,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5126,valid5127⟩
def node5129 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r507))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r512)) (.bad r511)) (.bad r775))) (.bad r510)) (.bad r2667))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r506)) (.bad r508)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448)) (.bad r5218))) (.bad r507))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r776))) (.branch 4 2 (.branch 7 1 .skip (.bad r509)) (.bad r2668))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 0 5 .skip (.bad r6353)) (.bad r512))) (.bad r511)) (.bad r775))) (.bad r510)) (.bad r2667))))
theorem valid5129 : node5129.valid ![2,1,5,3,0,0,0,0] ![5,1,5,3,3,2,2,1]=true := by decide +kernel

end
end Profile61

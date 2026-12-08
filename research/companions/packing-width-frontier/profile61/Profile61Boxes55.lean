import Profile61Boxes49
import Profile61Boxes50
import Profile61Boxes51
import Profile61Boxes52
import Profile61Boxes53
import Profile61Boxes54
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows23
import Profile61Rows28
import Profile61Rows3
import Profile61Rows4
import Profile61Rows6
import Profile61Rows7
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4950 : Tree := .branch 4 3 node4948 node4949
theorem valid4950 : node4950.valid ![2,6,4,2,0,0,0,0] ![5,10,4,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4948,valid4949⟩
def node4951 : Tree := .branch 0 2 node4935 node4950
theorem valid4951 : node4951.valid ![1,6,4,2,0,0,0,0] ![5,10,4,5,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4935,valid4950⟩
def node4952 : Tree := (.bad r3138)
theorem valid4952 : node4952.valid ![1,6,4,6,0,0,0,0] ![5,10,4,6,3,2,2,1]=true := by decide +kernel
def node4953 : Tree := .branch 3 6 node4951 node4952
theorem valid4953 : node4953.valid ![1,6,4,2,0,0,0,0] ![5,10,4,6,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4951,valid4952⟩
def node4954 : Tree := (.bad r3132)
theorem valid4954 : node4954.valid ![1,6,4,2,0,0,0,2] ![5,10,4,6,3,2,2,2]=true := by decide +kernel
def node4955 : Tree := .branch 7 2 node4953 node4954
theorem valid4955 : node4955.valid ![1,6,4,2,0,0,0,0] ![5,10,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4953,valid4954⟩
def node4956 : Tree := .branch 1 6 node4926 node4955
theorem valid4956 : node4956.valid ![1,5,4,2,0,0,0,0] ![5,10,4,6,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4926,valid4955⟩
def node4957 : Tree := (.bad r2983)
theorem valid4957 : node4957.valid ![1,5,4,2,0,3,0,0] ![5,10,4,6,3,3,2,2]=true := by decide +kernel
def node4958 : Tree := .branch 5 3 node4956 node4957
theorem valid4958 : node4958.valid ![1,5,4,2,0,0,0,0] ![5,10,4,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4956,valid4957⟩
def node4959 : Tree := .branch 0 1 node4911 node4958
theorem valid4959 : node4959.valid ![0,5,4,2,0,0,0,0] ![5,10,4,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4911,valid4958⟩
def node4960 : Tree := (.bad r1585)
theorem valid4960 : node4960.valid ![0,5,4,7,0,0,0,0] ![5,10,4,7,3,3,2,2]=true := by decide +kernel
def node4961 : Tree := .branch 3 7 node4959 node4960
theorem valid4961 : node4961.valid ![0,5,4,2,0,0,0,0] ![5,10,4,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4959,valid4960⟩
def node4962 : Tree := (.bad r1585)
theorem valid4962 : node4962.valid ![0,5,4,8,0,0,0,0] ![5,10,4,8,3,3,2,2]=true := by decide +kernel
def node4963 : Tree := .branch 3 8 node4961 node4962
theorem valid4963 : node4963.valid ![0,5,4,2,0,0,0,0] ![5,10,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4961,valid4962⟩
def node4964 : Tree := (.bad r1579)
theorem valid4964 : node4964.valid ![0,5,4,2,4,0,0,0] ![5,10,4,8,4,3,2,2]=true := by decide +kernel
def node4965 : Tree := .branch 4 4 node4963 node4964
theorem valid4965 : node4965.valid ![0,5,4,2,0,0,0,0] ![5,10,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4963,valid4964⟩
def node4966 : Tree := .branch 1 5 node4894 node4965
theorem valid4966 : node4966.valid ![0,4,4,2,0,0,0,0] ![5,10,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4894,valid4965⟩
def node4967 : Tree := (.bad r744)
theorem valid4967 : node4967.valid ![0,4,4,2,0,4,0,0] ![5,10,4,8,4,4,2,2]=true := by decide +kernel
def node4968 : Tree := .branch 5 4 node4966 node4967
theorem valid4968 : node4968.valid ![0,4,4,2,0,0,0,0] ![5,10,4,8,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4966,valid4967⟩
def node4969 : Tree := (.bad r1167)
theorem valid4969 : node4969.valid ![0,4,4,2,0,0,3,0] ![5,10,4,8,4,4,3,2]=true := by decide +kernel
def node4970 : Tree := .branch 6 3 node4968 node4969
theorem valid4970 : node4970.valid ![0,4,4,2,0,0,0,0] ![5,10,4,8,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4968,valid4969⟩
def node4971 : Tree := .branch 3 2 node4863 node4970
theorem valid4971 : node4971.valid ![0,4,4,1,0,0,0,0] ![5,10,4,8,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4863,valid4970⟩
def node4972 : Tree := .branch 1 4 node4796 node4971
theorem valid4972 : node4972.valid ![0,3,4,1,0,0,0,0] ![5,10,4,8,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4796,valid4971⟩
def node4973 : Tree := (.bad r1166)
theorem valid4973 : node4973.valid ![0,3,4,1,5,0,0,0] ![5,10,4,8,5,4,3,2]=true := by decide +kernel
def node4974 : Tree := .branch 4 5 node4972 node4973
theorem valid4974 : node4974.valid ![0,3,4,1,0,0,0,0] ![5,10,4,8,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4972,valid4973⟩
def node4975 : Tree := (.bad r438)
theorem valid4975 : node4975.valid ![0,3,4,1,6,0,0,0] ![5,10,4,8,6,4,3,2]=true := by decide +kernel
def node4976 : Tree := .branch 4 6 node4974 node4975
theorem valid4976 : node4976.valid ![0,3,4,1,0,0,0,0] ![5,10,4,8,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4974,valid4975⟩
def node4977 : Tree := (.bad r1161)
theorem valid4977 : node4977.valid ![0,3,4,1,0,0,0,3] ![5,10,4,8,6,4,3,3]=true := by decide +kernel
def node4978 : Tree := .branch 7 3 node4976 node4977
theorem valid4978 : node4978.valid ![0,3,4,1,0,0,0,0] ![5,10,4,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4976,valid4977⟩
def node4979 : Tree := .branch 3 1 node4739 node4978
theorem valid4979 : node4979.valid ![0,3,4,0,0,0,0,0] ![5,10,4,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4739,valid4978⟩
def node4980 : Tree := (.bad r1153)
theorem valid4980 : node4980.valid ![0,3,4,0,0,0,4,0] ![5,10,4,8,6,4,4,3]=true := by decide +kernel
def node4981 : Tree := .branch 6 4 node4979 node4980
theorem valid4981 : node4981.valid ![0,3,4,0,0,0,0,0] ![5,10,4,8,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4979,valid4980⟩
def node4982 : Tree := .branch 1 3 node4616 node4981
theorem valid4982 : node4982.valid ![0,2,4,0,0,0,0,0] ![5,10,4,8,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4616,valid4981⟩
def node4983 : Tree := (.bad r942)
theorem valid4983 : node4983.valid ![0,2,4,0,0,5,0,0] ![5,10,4,8,6,5,4,3]=true := by decide +kernel
def node4984 : Tree := .branch 5 5 node4982 node4983
theorem valid4984 : node4984.valid ![0,2,4,0,0,0,0,0] ![5,10,4,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4982,valid4983⟩
def node4985 : Tree := .branch 1 2 node4523 node4984
theorem valid4985 : node4985.valid ![0,1,4,0,0,0,0,0] ![5,10,4,8,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4523,valid4984⟩
def node4986 : Tree := (.bad r738)
theorem valid4986 : node4986.valid ![0,1,4,9,0,0,0,0] ![5,10,4,9,6,5,4,3]=true := by decide +kernel
def node4987 : Tree := .branch 3 9 node4985 node4986
theorem valid4987 : node4987.valid ![0,1,4,0,0,0,0,0] ![5,10,4,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4985,valid4986⟩
def node4988 : Tree := .branch 1 1 node4428 node4987
theorem valid4988 : node4988.valid ![0,0,4,0,0,0,0,0] ![5,10,4,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4428,valid4987⟩
def node4989 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r287)) (.bad r355))) (.bad r418))) (.bad r475))) (.bad r354)))
theorem valid4989 : node4989.valid ![0,0,5,0,0,0,0,0] ![0,0,5,0,0,4,3,3]=true := by decide +kernel
def node4990 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r353))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 7 1 .skip (.bad r208)) (.bad r355))) (.bad r418))) (.bad r475))) (.bad r354))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286)))) (.bad r353))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 4 (.branch 6 3 (.branch 7 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r287)) (.bad r418))) (.bad r475))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r355)) (.bad r418)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r288))) (.bad r356))) (.bad r287)) (.bad r475)))) (.bad r354))))
theorem valid4990 : node4990.valid ![1,0,5,0,0,0,0,0] ![5,0,5,0,0,4,3,3]=true := by decide +kernel
def node4991 : Tree := .branch 0 1 node4989 node4990
theorem valid4991 : node4991.valid ![0,0,5,0,0,0,0,0] ![5,0,5,0,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4989,valid4990⟩
def node4992 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r290))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r478))) (.bad r291)) (.bad r420))) (.bad r357))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r480))) (.bad r360)) (.bad r479))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r295))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r481))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r483))) (.branch 4 5 (.branch 6 1 .skip (.bad r426)) (.bad r484))) (.bad r363)) (.bad r482))) (.bad r425)) (.bad r424))) (.bad r361)) (.bad r422)))
theorem valid4992 : node4992.valid ![0,0,5,0,1,0,0,0] ![0,0,5,0,6,4,3,2]=true := by decide +kernel
def node4993 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r478))) (.bad r291)) (.bad r420))) (.bad r357)))
theorem valid4993 : node4993.valid ![1,0,5,0,1,0,0,0] ![1,0,5,0,1,4,3,2]=true := by decide +kernel
def node4994 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r211)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r478))) (.bad r291)) (.bad r420))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r291)) (.bad r358)) (.bad r421))) (.bad r420))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r212)) (.bad r290)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r358))) (.branch 6 1 (.branch 7 1 .skip (.bad r421)) (.bad r478))) (.bad r291)) (.bad r420))))) (.bad r4399))) (.bad r357)))
theorem valid4994 : node4994.valid ![2,0,5,0,1,0,0,0] ![5,0,5,0,1,4,3,2]=true := by decide +kernel
def node4995 : Tree := .branch 0 2 node4993 node4994
theorem valid4995 : node4995.valid ![1,0,5,0,1,0,0,0] ![5,0,5,0,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4993,valid4994⟩
def node4996 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r359))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r480))) (.bad r360)) (.bad r479))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 6 1 (.branch 5 2 .skip (.bad r296)) (.bad r481))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r222))) (.branch 4 5 (.branch 7 1 .skip (.bad r297)) (.bad r483))) (.branch 4 5 (.branch 7 1 .skip (.bad r364)) (.bad r484))) (.bad r363)) (.bad r482))) (.bad r425)) (.bad r424)))
theorem valid4996 : node4996.valid ![1,0,5,0,2,0,0,0] ![1,0,5,0,6,3,2,2]=true := by decide +kernel
def node4997 : Tree := (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r293))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r294))) (.bad r480))) (.bad r360)) (.bad r479))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r295)) (.bad r362)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r363)) (.bad r426)) (.bad r483))) (.bad r482))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r296)) (.bad r364))) (.bad r427)) (.bad r481))) (.bad r425)) (.bad r424)))
theorem valid4997 : node4997.valid ![2,0,5,0,2,0,0,0] ![2,0,5,0,5,3,2,2]=true := by decide +kernel
def node4998 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r293)) (.bad r359)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r480))) (.branch 5 2 (.branch 7 1 .skip (.bad r423)) (.bad r4400))) (.bad r360)) (.bad r479))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r482)) (.bad r484)))) (.branch 5 1 (.branch 4 5 .skip (.bad r427)) (.bad r4402))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r362)) (.bad r426))) (.bad r483)) (.bad r481))) (.bad r425)) (.bad r424)) (.bad r4401)))
theorem valid4998 : node4998.valid ![3,0,5,0,2,0,0,0] ![5,0,5,0,5,3,2,2]=true := by decide +kernel
def node4999 : Tree := .branch 0 3 node4997 node4998
theorem valid4999 : node4999.valid ![2,0,5,0,2,0,0,0] ![5,0,5,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4997,valid4998⟩
def node5000 : Tree := (.bad r3555)
theorem valid5000 : node5000.valid ![2,0,5,0,6,0,0,0] ![5,0,5,0,6,3,2,2]=true := by decide +kernel
def node5001 : Tree := .branch 4 6 node4999 node5000
theorem valid5001 : node5001.valid ![2,0,5,0,2,0,0,0] ![5,0,5,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4999,valid5000⟩
def node5002 : Tree := .branch 0 2 node4996 node5001
theorem valid5002 : node5002.valid ![1,0,5,0,2,0,0,0] ![5,0,5,0,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4996,valid5001⟩
def node5003 : Tree := (.bad r361)
theorem valid5003 : node5003.valid ![1,0,5,0,2,4,0,0] ![5,0,5,0,6,4,2,2]=true := by decide +kernel
def node5004 : Tree := .branch 5 4 node5002 node5003
theorem valid5004 : node5004.valid ![1,0,5,0,2,0,0,0] ![5,0,5,0,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5002,valid5003⟩
def node5005 : Tree := (.bad r422)
theorem valid5005 : node5005.valid ![1,0,5,0,2,0,3,0] ![5,0,5,0,6,4,3,2]=true := by decide +kernel
def node5006 : Tree := .branch 6 3 node5004 node5005
theorem valid5006 : node5006.valid ![1,0,5,0,2,0,0,0] ![5,0,5,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5004,valid5005⟩
def node5007 : Tree := .branch 4 2 node4995 node5006
theorem valid5007 : node5007.valid ![1,0,5,0,1,0,0,0] ![5,0,5,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4995,valid5006⟩
def node5008 : Tree := .branch 0 1 node4992 node5007
theorem valid5008 : node5008.valid ![0,0,5,0,1,0,0,0] ![5,0,5,0,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4992,valid5007⟩
def node5009 : Tree := (.bad r419)
theorem valid5009 : node5009.valid ![0,0,5,0,1,0,0,3] ![5,0,5,0,6,4,3,3]=true := by decide +kernel
def node5010 : Tree := .branch 7 3 node5008 node5009
theorem valid5010 : node5010.valid ![0,0,5,0,1,0,0,0] ![5,0,5,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5008,valid5009⟩
def node5011 : Tree := .branch 4 1 node4991 node5010
theorem valid5011 : node5011.valid ![0,0,5,0,0,0,0,0] ![5,0,5,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4991,valid5010⟩
def node5012 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r300))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r487))) (.bad r368)) (.bad r486))) (.bad r429))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r304))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r489))) (.bad r432))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r434))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r494)) (.bad r495))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436)) (.bad r492))) (.bad r435)) (.bad r493))) (.bad r491)) (.bad r490))) (.bad r433)) (.bad r488)))
theorem valid5012 : node5012.valid ![0,0,5,1,0,0,0,0] ![0,0,5,1,5,4,3,2]=true := by decide +kernel
def node5013 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r367))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r487))) (.bad r368)) (.bad r486))) (.bad r429))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r302))) (.bad r487))) (.bad r368)) (.bad r486))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r487))) (.branch 5 3 (.branch 7 1 .skip (.bad r430)) (.bad r4403))) (.bad r368)) (.bad r486)))) (.bad r429))))
theorem valid5013 : node5013.valid ![1,0,5,1,0,0,0,0] ![5,0,5,1,0,4,3,2]=true := by decide +kernel
def node5014 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r489))) (.bad r432))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r372))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r495))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r437)) (.bad r436)) (.bad r492))) (.bad r435)) (.bad r493))) (.bad r491)) (.bad r490)))
theorem valid5014 : node5014.valid ![1,0,5,1,1,0,0,0] ![1,0,5,1,5,3,2,2]=true := by decide +kernel
def node5015 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r431))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r304)) (.bad r371)))) (.branch 6 1 (.branch 5 3 .skip (.bad r305)) (.bad r489))) (.bad r432))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r305))) (.branch 7 1 (.branch 5 3 .skip (.bad r371)) (.bad r489))) (.bad r432)) (.bad r4404))))
theorem valid5015 : node5015.valid ![2,0,5,1,1,0,0,0] ![5,0,5,1,1,3,2,2]=true := by decide +kernel
def node5016 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r307))) (.bad r373))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r311))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r495))) (.branch 4 4 (.branch 7 1 .skip (.bad r436)) (.bad r3556))) (.bad r435)) (.bad r493))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r4406))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r494))) (.branch 4 4 (.branch 7 1 .skip (.bad r374)) (.bad r495))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r436)) (.bad r492)) (.bad r3556))) (.bad r435)) (.bad r493)))) (.bad r491)) (.bad r490))
theorem valid5016 : node5016.valid ![2,0,5,1,2,0,0,0] ![5,0,5,1,5,3,2,2]=true := by decide +kernel
def node5017 : Tree := .branch 4 2 node5015 node5016
theorem valid5017 : node5017.valid ![2,0,5,1,1,0,0,0] ![5,0,5,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5015,valid5016⟩
def node5018 : Tree := .branch 0 2 node5014 node5017
theorem valid5018 : node5018.valid ![1,0,5,1,1,0,0,0] ![5,0,5,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5014,valid5017⟩
def node5019 : Tree := (.bad r433)
theorem valid5019 : node5019.valid ![1,0,5,1,1,4,0,0] ![5,0,5,1,5,4,2,2]=true := by decide +kernel
def node5020 : Tree := .branch 5 4 node5018 node5019
theorem valid5020 : node5020.valid ![1,0,5,1,1,0,0,0] ![5,0,5,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5018,valid5019⟩
def node5021 : Tree := (.bad r488)
theorem valid5021 : node5021.valid ![1,0,5,1,1,0,3,0] ![5,0,5,1,5,4,3,2]=true := by decide +kernel
def node5022 : Tree := .branch 6 3 node5020 node5021
theorem valid5022 : node5022.valid ![1,0,5,1,1,0,0,0] ![5,0,5,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5020,valid5021⟩
def node5023 : Tree := .branch 4 1 node5013 node5022
theorem valid5023 : node5023.valid ![1,0,5,1,0,0,0,0] ![5,0,5,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5013,valid5022⟩
def node5024 : Tree := .branch 0 1 node5012 node5023
theorem valid5024 : node5024.valid ![0,0,5,1,0,0,0,0] ![5,0,5,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5012,valid5023⟩
def node5025 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r313)) (.bad r440))) (.bad r497))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r316)) (.bad r442))) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r444))) (.branch 4 3 (.branch 5 1 .skip (.bad r502)) (.bad r504))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r503))) (.bad r382)) (.bad r501))) (.bad r380)) (.bad r500)))
theorem valid5025 : node5025.valid ![0,0,5,2,0,0,0,0] ![0,0,5,2,4,3,3,2]=true := by decide +kernel
def node5026 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r507)) (.bad r508))) (.bad r388)) (.bad r506))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r512))) (.branch 5 1 (.branch 4 3 .skip (.bad r453)) (.bad r511))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r451))) (.bad r454)) (.bad r509))) (.bad r450)) (.bad r449)) (.bad r510)))
theorem valid5026 : node5026.valid ![0,0,5,3,0,0,0,0] ![0,0,5,3,3,3,2,2]=true := by decide +kernel
def node5027 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r395)) (.bad r455)))) (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r515))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r334))) (.branch 4 2 (.branch 7 1 .skip (.bad r397)) (.bad r517))) (.branch 4 2 (.branch 7 1 .skip (.bad r458)) (.bad r518))) (.bad r457)) (.bad r516))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 7 .skip (.branch 4 2 .skip (.bad r413))) (.branch 3 6 (.branch 4 1 .skip (.bad r521)) (.bad r523))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r522))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r465)) (.bad r469))) (.bad r464)) (.bad r519))) (.bad r466)) (.bad r463)) (.bad r520))) (.bad r456)) (.bad r514))
theorem valid5027 : node5027.valid ![0,0,5,4,0,0,0,0] ![0,0,5,7,3,3,2,2]=true := by decide +kernel
def node5028 : Tree := .branch 3 4 node5026 node5027
theorem valid5028 : node5028.valid ![0,0,5,3,0,0,0,0] ![0,0,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5026,valid5027⟩
def node5029 : Tree := (.bad r513)
theorem valid5029 : node5029.valid ![0,0,5,3,4,0,0,0] ![0,0,5,7,4,3,2,2]=true := by decide +kernel
def node5030 : Tree := .branch 4 4 node5028 node5029
theorem valid5030 : node5030.valid ![0,0,5,3,0,0,0,0] ![0,0,5,7,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5028,valid5029⟩
def node5031 : Tree := (.bad r447)
theorem valid5031 : node5031.valid ![0,0,5,3,0,0,3,0] ![0,0,5,7,4,3,3,2]=true := by decide +kernel
def node5032 : Tree := .branch 6 3 node5030 node5031
theorem valid5032 : node5032.valid ![0,0,5,3,0,0,0,0] ![0,0,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5030,valid5031⟩
def node5033 : Tree := .branch 3 3 node5025 node5032
theorem valid5033 : node5033.valid ![0,0,5,2,0,0,0,0] ![0,0,5,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5025,valid5032⟩
def node5034 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r378))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r497))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r444)) (.bad r446)))) (.branch 4 3 (.branch 5 1 .skip (.bad r502)) (.bad r504))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r503))) (.bad r382)) (.bad r501))) (.bad r380)) (.bad r500)))
theorem valid5034 : node5034.valid ![1,0,5,2,0,0,0,0] ![1,0,5,2,4,3,3,2]=true := by decide +kernel
def node5035 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r496))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r238)) (.bad r314))) (.bad r379))) (.bad r313)) (.bad r497))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r496)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r4408))) (.bad r497))) (.bad r4407)))
theorem valid5035 : node5035.valid ![2,0,5,2,0,0,0,0] ![5,0,5,2,0,3,3,2]=true := by decide +kernel
def node5036 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r316)) (.bad r381)) (.bad r442))) (.bad r441))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r385))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r3558))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r446)) (.bad r502)) (.bad r503))) (.bad r382)) (.bad r501)) (.bad r3557))) (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r499)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r504))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r3558))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r446)) (.bad r502)) (.bad r503))) (.bad r501)) (.bad r3557))) (.bad r4409))) (.bad r380)) (.bad r500))
theorem valid5036 : node5036.valid ![2,0,5,2,1,0,0,0] ![5,0,5,2,4,3,3,2]=true := by decide +kernel
def node5037 : Tree := .branch 4 1 node5035 node5036
theorem valid5037 : node5037.valid ![2,0,5,2,0,0,0,0] ![5,0,5,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5035,valid5036⟩
def node5038 : Tree := .branch 0 2 node5034 node5037
theorem valid5038 : node5038.valid ![1,0,5,2,0,0,0,0] ![5,0,5,2,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5034,valid5037⟩
def node5039 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r507)) (.bad r508))) (.bad r388)) (.bad r506))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r452))) (.branch 5 1 (.branch 4 3 .skip (.bad r453)) (.bad r511))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r390)) (.bad r451))) (.bad r454)) (.bad r509))) (.bad r450)) (.bad r449)) (.bad r510)))
theorem valid5039 : node5039.valid ![1,0,5,3,0,0,0,0] ![1,0,5,3,3,3,2,2]=true := by decide +kernel

end
end Profile61

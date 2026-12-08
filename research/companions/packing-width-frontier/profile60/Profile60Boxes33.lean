import Profile60Boxes11
import Profile60Boxes15
import Profile60Boxes19
import Profile60Boxes23
import Profile60Boxes25
import Profile60Boxes32
import Profile60Boxes5
import Profile60Rows0
import Profile60Rows1
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2970 : Tree := .branch 3 9 node2968 node2969
theorem valid2970 : node2970.valid ![0,0,6,0,0,0,0] ![5,10,16,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2968,valid2969⟩
def node2971 : Tree := .branch 2 6 node2321 node2970
theorem valid2971 : node2971.valid ![0,0,5,0,0,0,0] ![5,10,16,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2321,valid2970⟩
def node2972 : Tree := (.bad r237)
theorem valid2972 : node2972.valid ![0,0,5,0,6,0,0] ![5,10,16,9,6,4,3]=true := by decide +kernel
def node2973 : Tree := .branch 4 6 node2971 node2972
theorem valid2973 : node2973.valid ![0,0,5,0,0,0,0] ![5,10,16,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2971,valid2972⟩
def node2974 : Tree := .branch 2 5 node2082 node2973
theorem valid2974 : node2974.valid ![0,0,4,0,0,0,0] ![5,10,16,9,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2082,valid2973⟩
def node2975 : Tree := (.bad r202)
theorem valid2975 : node2975.valid ![0,0,4,0,0,5,0] ![5,10,16,9,6,5,3]=true := by decide +kernel
def node2976 : Tree := .branch 5 5 node2974 node2975
theorem valid2976 : node2976.valid ![0,0,4,0,0,0,0] ![5,10,16,9,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2974,valid2975⟩
def node2977 : Tree := (.bad r201)
theorem valid2977 : node2977.valid ![0,0,4,0,0,0,4] ![5,10,16,9,6,5,4]=true := by decide +kernel
def node2978 : Tree := .branch 6 4 node2976 node2977
theorem valid2978 : node2978.valid ![0,0,4,0,0,0,0] ![5,10,16,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2976,valid2977⟩
def node2979 : Tree := .branch 2 4 node1797 node2978
theorem valid2979 : node2979.valid ![0,0,3,0,0,0,0] ![5,10,16,9,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1797,valid2978⟩
def node2980 : Tree := (.bad r174)
theorem valid2980 : node2980.valid ![0,0,3,0,7,0,0] ![5,10,16,9,7,5,4]=true := by decide +kernel
def node2981 : Tree := .branch 4 7 node2979 node2980
theorem valid2981 : node2981.valid ![0,0,3,0,0,0,0] ![5,10,16,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2979,valid2980⟩
def node2982 : Tree := .branch 2 3 node1420 node2981
theorem valid2982 : node2982.valid ![0,0,2,0,0,0,0] ![5,10,16,9,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1420,valid2981⟩
def node2983 : Tree := (.bad r168)
theorem valid2983 : node2983.valid ![0,0,2,10,0,0,0] ![5,10,16,10,7,5,4]=true := by decide +kernel
def node2984 : Tree := .branch 3 10 node2982 node2983
theorem valid2984 : node2984.valid ![0,0,2,0,0,0,0] ![5,10,16,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2982,valid2983⟩
def node2985 : Tree := .branch 2 2 node997 node2984
theorem valid2985 : node2985.valid ![0,0,1,0,0,0,0] ![5,10,16,10,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid997,valid2984⟩
def node2986 : Tree := (.bad r132)
theorem valid2986 : node2986.valid ![0,0,1,11,0,0,0] ![5,10,16,11,7,5,4]=true := by decide +kernel
def node2987 : Tree := .branch 3 11 node2985 node2986
theorem valid2987 : node2987.valid ![0,0,1,0,0,0,0] ![5,10,16,11,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2985,valid2986⟩
def node2988 : Tree := (.bad r132)
theorem valid2988 : node2988.valid ![0,0,1,12,0,0,0] ![5,10,16,12,7,5,4]=true := by decide +kernel
def node2989 : Tree := .branch 3 12 node2987 node2988
theorem valid2989 : node2989.valid ![0,0,1,0,0,0,0] ![5,10,16,12,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid2987,valid2988⟩
def node2990 : Tree := .branch 2 1 node506 node2989
theorem valid2990 : node2990.valid ![0,0,0,0,0,0,0] ![5,10,16,12,7,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid506,valid2989⟩

end
end Profile60

import Profile61Boxes31
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows28
import Profile61Rows29
import Profile61Rows37
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2880 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r229)) (.bad r305))) (.bad r304))) (.bad r228))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304)))) (.bad r228))))
theorem valid2880 : node2880.valid ![1,1,2,1,1,0,0,0] ![5,1,2,1,1,4,3,2]=true := by decide +kernel
def node2881 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r307))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r233))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r311))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r310))) (.bad r234))) (.bad r309)) (.bad r308)))
theorem valid2881 : node2881.valid ![1,1,2,1,2,0,0,0] ![1,1,2,1,6,3,2,2]=true := by decide +kernel
def node2882 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))))
theorem valid2882 : node2882.valid ![2,1,2,1,2,0,0,0] ![5,1,2,1,2,3,2,2]=true := by decide +kernel
def node2883 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r233))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r236)))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r311))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r310))) (.bad r234))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r311))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r4450))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r310))) (.bad r234)) (.bad r4449)))) (.bad r309)) (.bad r308))
theorem valid2883 : node2883.valid ![2,1,2,1,3,0,0,0] ![5,1,2,1,6,3,2,2]=true := by decide +kernel
def node2884 : Tree := .branch 4 3 node2882 node2883
theorem valid2884 : node2884.valid ![2,1,2,1,2,0,0,0] ![5,1,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2882,valid2883⟩
def node2885 : Tree := .branch 0 2 node2881 node2884
theorem valid2885 : node2885.valid ![1,1,2,1,2,0,0,0] ![5,1,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2881,valid2884⟩
def node2886 : Tree := (.bad r232)
theorem valid2886 : node2886.valid ![1,1,2,1,2,4,0,0] ![5,1,2,1,6,4,2,2]=true := by decide +kernel
def node2887 : Tree := .branch 5 4 node2885 node2886
theorem valid2887 : node2887.valid ![1,1,2,1,2,0,0,0] ![5,1,2,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2885,valid2886⟩
def node2888 : Tree := (.bad r306)
theorem valid2888 : node2888.valid ![1,1,2,1,2,0,3,0] ![5,1,2,1,6,4,3,2]=true := by decide +kernel
def node2889 : Tree := .branch 6 3 node2887 node2888
theorem valid2889 : node2889.valid ![1,1,2,1,2,0,0,0] ![5,1,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2887,valid2888⟩
def node2890 : Tree := .branch 4 2 node2880 node2889
theorem valid2890 : node2890.valid ![1,1,2,1,1,0,0,0] ![5,1,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2880,valid2889⟩
def node2891 : Tree := .branch 0 1 node2879 node2890
theorem valid2891 : node2891.valid ![0,1,2,1,1,0,0,0] ![5,1,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2879,valid2890⟩
def node2892 : Tree := (.bad r80)
theorem valid2892 : node2892.valid ![0,1,2,1,1,5,0,0] ![5,1,2,1,6,5,3,2]=true := by decide +kernel
def node2893 : Tree := .branch 5 5 node2891 node2892
theorem valid2893 : node2893.valid ![0,1,2,1,1,0,0,0] ![5,1,2,1,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2891,valid2892⟩
def node2894 : Tree := (.bad r75)
theorem valid2894 : node2894.valid ![0,1,2,1,1,0,4,0] ![5,1,2,1,6,5,4,2]=true := by decide +kernel
def node2895 : Tree := .branch 6 4 node2893 node2894
theorem valid2895 : node2895.valid ![0,1,2,1,1,0,0,0] ![5,1,2,1,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2893,valid2894⟩
def node2896 : Tree := (.bad r303)
theorem valid2896 : node2896.valid ![0,1,2,1,1,0,0,3] ![5,1,2,1,6,5,4,3]=true := by decide +kernel
def node2897 : Tree := .branch 7 3 node2895 node2896
theorem valid2897 : node2897.valid ![0,1,2,1,1,0,0,0] ![5,1,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2895,valid2896⟩
def node2898 : Tree := .branch 4 1 node2878 node2897
theorem valid2898 : node2898.valid ![0,1,2,1,0,0,0,0] ![5,1,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2878,valid2897⟩
def node2899 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r314))) (.bad r239))) (.bad r100)) (.bad r313))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r242))) (.bad r316))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320))) (.branch 7 1 (.branch 4 5 (.branch 5 2 .skip (.bad r116)) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r319))) (.bad r111))) (.bad r317)) (.bad r105)))
theorem valid2899 : node2899.valid ![0,1,2,2,0,0,0,0] ![0,1,2,2,5,4,3,3]=true := by decide +kernel
def node2900 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r314))) (.bad r239))) (.bad r100)) (.bad r313))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239)))) (.bad r100)) (.bad r313))))
theorem valid2900 : node2900.valid ![1,1,2,2,0,0,0,0] ![5,1,2,2,0,4,3,3]=true := by decide +kernel
def node2901 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r77)) (.bad r108))) (.bad r242))) (.bad r316))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r321))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r320))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r319))) (.bad r111)))
theorem valid2901 : node2901.valid ![1,1,2,2,1,0,0,0] ![1,1,2,2,5,3,3,2]=true := by decide +kernel
def node2902 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r106)) (.bad r242))) (.bad r316))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r316))))
theorem valid2902 : node2902.valid ![2,1,2,2,1,0,0,0] ![5,1,2,2,1,3,3,2]=true := by decide +kernel
def node2903 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r246))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r320))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r247)) (.bad r245))) (.bad r117)) (.bad r115)) (.bad r319)))
theorem valid2903 : node2903.valid ![2,1,2,2,2,0,0,0] ![2,1,2,2,5,3,2,2]=true := by decide +kernel
def node2904 : Tree := (.branch 5 3 (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r113))) (.branch 6 1 (.branch 7 1 .skip (.bad r244)) (.bad r318))) (.bad r112)) (.bad r243))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r321)))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r4453))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r4452))) (.bad r115)) (.bad r319))) (.bad r4451))
theorem valid2904 : node2904.valid ![3,1,2,2,2,0,0,0] ![5,1,2,2,5,3,2,2]=true := by decide +kernel
def node2905 : Tree := .branch 0 3 node2903 node2904
theorem valid2905 : node2905.valid ![2,1,2,2,2,0,0,0] ![5,1,2,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2903,valid2904⟩
def node2906 : Tree := (.bad r111)
theorem valid2906 : node2906.valid ![2,1,2,2,2,0,3,0] ![5,1,2,2,5,3,3,2]=true := by decide +kernel
def node2907 : Tree := .branch 6 3 node2905 node2906
theorem valid2907 : node2907.valid ![2,1,2,2,2,0,0,0] ![5,1,2,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2905,valid2906⟩
def node2908 : Tree := .branch 4 2 node2902 node2907
theorem valid2908 : node2908.valid ![2,1,2,2,1,0,0,0] ![5,1,2,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2902,valid2907⟩
def node2909 : Tree := .branch 0 2 node2901 node2908
theorem valid2909 : node2909.valid ![1,1,2,2,1,0,0,0] ![5,1,2,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2901,valid2908⟩
def node2910 : Tree := (.bad r317)
theorem valid2910 : node2910.valid ![1,1,2,2,1,4,0,0] ![5,1,2,2,5,4,3,2]=true := by decide +kernel
def node2911 : Tree := .branch 5 4 node2909 node2910
theorem valid2911 : node2911.valid ![1,1,2,2,1,0,0,0] ![5,1,2,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2909,valid2910⟩
def node2912 : Tree := (.bad r105)
theorem valid2912 : node2912.valid ![1,1,2,2,1,0,0,3] ![5,1,2,2,5,4,3,3]=true := by decide +kernel
def node2913 : Tree := .branch 7 3 node2911 node2912
theorem valid2913 : node2913.valid ![1,1,2,2,1,0,0,0] ![5,1,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2911,valid2912⟩
def node2914 : Tree := .branch 4 1 node2900 node2913
theorem valid2914 : node2914.valid ![1,1,2,2,0,0,0,0] ![5,1,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2900,valid2913⟩
def node2915 : Tree := .branch 0 1 node2899 node2914
theorem valid2915 : node2915.valid ![0,1,2,2,0,0,0,0] ![5,1,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2899,valid2914⟩
def node2916 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r322))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r325))) (.bad r132)) (.bad r324))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r328))) (.branch 4 4 (.branch 6 1 .skip (.bad r255)) (.bad r711))) (.bad r139)) (.bad r327))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid2916 : node2916.valid ![0,1,2,3,0,0,0,0] ![0,1,2,3,5,4,3,2]=true := by decide +kernel
def node2917 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))) (.bad r126)))
theorem valid2917 : node2917.valid ![1,1,2,3,0,0,0,0] ![1,1,2,3,0,4,3,2]=true := by decide +kernel
def node2918 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r128))) (.branch 6 1 (.branch 7 1 .skip (.bad r250)) (.bad r323))) (.bad r127)) (.bad r249))))) (.bad r4454))) (.bad r126)))
theorem valid2918 : node2918.valid ![2,1,2,3,0,0,0,0] ![5,1,2,3,0,4,3,2]=true := by decide +kernel
def node2919 : Tree := .branch 0 2 node2917 node2918
theorem valid2919 : node2919.valid ![1,1,2,3,0,0,0,0] ![5,1,2,3,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2917,valid2918⟩
def node2920 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r325))) (.bad r132)) (.bad r324))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r326))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r328))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r711))) (.bad r139)) (.bad r327))) (.bad r254)) (.bad r253)))
theorem valid2920 : node2920.valid ![1,1,2,3,1,0,0,0] ![1,1,2,3,5,3,2,2]=true := by decide +kernel
def node2921 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r325))) (.bad r132)) (.bad r324))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r139)) (.bad r255)) (.bad r328))) (.bad r327))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r136)) (.bad r140))) (.bad r256)) (.bad r326))) (.bad r254)) (.bad r253)))
theorem valid2921 : node2921.valid ![2,1,2,3,1,0,0,0] ![2,1,2,3,4,3,2,2]=true := by decide +kernel
def node2922 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r325))) (.branch 5 2 (.branch 7 1 .skip (.bad r252)) (.bad r4455))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r711)))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r4457))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r4456)))
theorem valid2922 : node2922.valid ![3,1,2,3,1,0,0,0] ![5,1,2,3,4,3,2,2]=true := by decide +kernel
def node2923 : Tree := .branch 0 3 node2921 node2922
theorem valid2923 : node2923.valid ![2,1,2,3,1,0,0,0] ![5,1,2,3,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2921,valid2922⟩
def node2924 : Tree := (.bad r3629)
theorem valid2924 : node2924.valid ![2,1,2,3,5,0,0,0] ![5,1,2,3,5,3,2,2]=true := by decide +kernel
def node2925 : Tree := .branch 4 5 node2923 node2924
theorem valid2925 : node2925.valid ![2,1,2,3,1,0,0,0] ![5,1,2,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2923,valid2924⟩
def node2926 : Tree := .branch 0 2 node2920 node2925
theorem valid2926 : node2926.valid ![1,1,2,3,1,0,0,0] ![5,1,2,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2920,valid2925⟩
def node2927 : Tree := (.bad r134)
theorem valid2927 : node2927.valid ![1,1,2,3,1,4,0,0] ![5,1,2,3,5,4,2,2]=true := by decide +kernel
def node2928 : Tree := .branch 5 4 node2926 node2927
theorem valid2928 : node2928.valid ![1,1,2,3,1,0,0,0] ![5,1,2,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2926,valid2927⟩
def node2929 : Tree := (.bad r251)
theorem valid2929 : node2929.valid ![1,1,2,3,1,0,3,0] ![5,1,2,3,5,4,3,2]=true := by decide +kernel
def node2930 : Tree := .branch 6 3 node2928 node2929
theorem valid2930 : node2930.valid ![1,1,2,3,1,0,0,0] ![5,1,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2928,valid2929⟩
def node2931 : Tree := .branch 4 1 node2919 node2930
theorem valid2931 : node2931.valid ![1,1,2,3,0,0,0,0] ![5,1,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2919,valid2930⟩
def node2932 : Tree := .branch 0 1 node2916 node2931
theorem valid2932 : node2932.valid ![0,1,2,3,0,0,0,0] ![5,1,2,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2916,valid2931⟩
def node2933 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r330))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r261))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r334)) (.bad r713))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r333))) (.bad r262)) (.bad r712))) (.bad r332)) (.bad r331)))
theorem valid2933 : node2933.valid ![0,1,2,4,0,0,0,0] ![0,1,2,4,4,3,2,2]=true := by decide +kernel
def node2934 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r330))) (.bad r259))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r713))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r333))) (.bad r262)) (.bad r712))) (.bad r332)) (.bad r331)))
theorem valid2934 : node2934.valid ![1,1,2,4,0,0,0,0] ![1,1,2,4,4,3,2,2]=true := by decide +kernel
def node2935 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r330))) (.bad r259))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r147))) (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r330))) (.bad r259)) (.bad r4458))))
theorem valid2935 : node2935.valid ![2,1,2,4,0,0,0,0] ![5,1,2,4,0,3,2,2]=true := by decide +kernel
def node2936 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r713))) (.branch 4 3 (.branch 7 1 .skip (.bad r263)) (.bad r3630))) (.bad r262)) (.bad r712))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r4460))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r334))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r713))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r263)) (.bad r333)) (.bad r3630))) (.bad r262)) (.bad r712)))) (.bad r332)) (.bad r331))
theorem valid2936 : node2936.valid ![2,1,2,4,1,0,0,0] ![5,1,2,4,4,3,2,2]=true := by decide +kernel
def node2937 : Tree := .branch 4 1 node2935 node2936
theorem valid2937 : node2937.valid ![2,1,2,4,0,0,0,0] ![5,1,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2935,valid2936⟩
def node2938 : Tree := .branch 0 2 node2934 node2937
theorem valid2938 : node2938.valid ![1,1,2,4,0,0,0,0] ![5,1,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2934,valid2937⟩
def node2939 : Tree := .branch 0 1 node2933 node2938
theorem valid2939 : node2939.valid ![0,1,2,4,0,0,0,0] ![5,1,2,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2933,valid2938⟩
def node2940 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r163)) (.bad r266))) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r268))) (.branch 4 2 (.branch 5 1 .skip (.bad r338)) (.bad r716))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r715))) (.bad r166)) (.bad r337)))
theorem valid2940 : node2940.valid ![0,1,2,5,0,0,0,0] ![0,1,2,5,3,2,2,2]=true := by decide +kernel
def node2941 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r344))) (.branch 5 1 (.branch 4 2 .skip (.bad r273)) (.bad r718))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r272))) (.bad r343)) (.bad r341))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r189))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r348))) (.branch 4 1 (.branch 7 1 .skip (.bad r276)) (.bad r720))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 9 .skip (.bad r351))) (.branch 3 9 (.branch 5 1 .skip (.bad r281)) (.bad r352))) (.bad r350)) (.bad r349)) (.bad r721))) (.bad r346))) (.bad r719)) (.bad r270)) (.bad r717))
theorem valid2941 : node2941.valid ![0,1,2,6,0,0,0,0] ![0,1,2,10,3,2,2,2]=true := by decide +kernel
def node2942 : Tree := .branch 3 6 node2940 node2941
theorem valid2942 : node2942.valid ![0,1,2,5,0,0,0,0] ![0,1,2,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2940,valid2941⟩
def node2943 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r339)))) (.branch 4 2 (.branch 5 1 .skip (.bad r338)) (.bad r716))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r715))) (.bad r166)) (.bad r337)))
theorem valid2943 : node2943.valid ![1,1,2,5,0,0,0,0] ![1,1,2,5,3,2,2,2]=true := by decide +kernel
def node2944 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r342))) (.branch 5 1 (.branch 4 2 .skip (.bad r273)) (.bad r718))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r272))) (.bad r343)) (.bad r341))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 7 1 .skip (.bad r282))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r721))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345)) (.bad r2656))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r352)) (.bad r347)) (.bad r348)) (.bad r720))) (.bad r346)) (.bad r2655))) (.bad r719)) (.bad r270)) (.bad r717))
theorem valid2944 : node2944.valid ![1,1,2,6,0,0,0,0] ![1,1,2,9,3,2,2,2]=true := by decide +kernel
def node2945 : Tree := .branch 3 6 node2943 node2944
theorem valid2945 : node2945.valid ![1,1,2,5,0,0,0,0] ![1,1,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2943,valid2944⟩
def node2946 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r3632))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338)) (.bad r715))) (.bad r166)) (.bad r337)) (.bad r3631))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r716))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r3632))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338)) (.bad r715))) (.bad r337)) (.bad r3631))) (.bad r4461)))
theorem valid2946 : node2946.valid ![2,1,2,5,0,0,0,0] ![5,1,2,5,3,2,2,2]=true := by decide +kernel
def node2947 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r342)) (.bad r344)))) (.branch 4 1 (.branch 5 1 .skip (.bad r718)) (.bad r3634))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r3633))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r349))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r721))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345)) (.bad r2656))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r352)) (.bad r347)) (.bad r348)) (.bad r720))) (.bad r346)) (.bad r2655)))
theorem valid2947 : node2947.valid ![2,1,2,6,0,0,0,0] ![2,1,2,9,2,2,1,1]=true := by decide +kernel
def node2948 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r342)) (.bad r344)))) (.branch 4 1 (.branch 5 1 .skip (.bad r718)) (.bad r3634))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r3633))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 8 .skip (.bad r349))) (.branch 3 8 (.branch 7 1 .skip (.bad r185)) (.bad r721))) (.branch 3 8 (.branch 6 1 (.branch 7 1 .skip (.bad r276)) (.bad r345)) (.bad r2656))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 3 9 (.branch 0 5 .skip (.bad r6314)) (.bad r352))) (.bad r347)) (.bad r348)) (.bad r720))) (.bad r346)) (.bad r2655)))
theorem valid2948 : node2948.valid ![3,1,2,6,0,0,0,0] ![5,1,2,9,2,2,1,1]=true := by decide +kernel
def node2949 : Tree := .branch 0 3 node2947 node2948
theorem valid2949 : node2949.valid ![2,1,2,6,0,0,0,0] ![5,1,2,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2947,valid2948⟩
def node2950 : Tree := (.bad r719)
theorem valid2950 : node2950.valid ![2,1,2,6,3,0,0,0] ![5,1,2,9,3,2,1,1]=true := by decide +kernel
def node2951 : Tree := .branch 4 3 node2949 node2950
theorem valid2951 : node2951.valid ![2,1,2,6,0,0,0,0] ![5,1,2,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2949,valid2950⟩
def node2952 : Tree := (.bad r270)
theorem valid2952 : node2952.valid ![2,1,2,6,0,0,0,2] ![5,1,2,9,3,2,1,2]=true := by decide +kernel
def node2953 : Tree := .branch 7 2 node2951 node2952
theorem valid2953 : node2953.valid ![2,1,2,6,0,0,0,0] ![5,1,2,9,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2951,valid2952⟩
def node2954 : Tree := (.bad r717)
theorem valid2954 : node2954.valid ![2,1,2,6,0,0,2,0] ![5,1,2,9,3,2,2,2]=true := by decide +kernel
def node2955 : Tree := .branch 6 2 node2953 node2954
theorem valid2955 : node2955.valid ![2,1,2,6,0,0,0,0] ![5,1,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2953,valid2954⟩
def node2956 : Tree := .branch 3 6 node2946 node2955
theorem valid2956 : node2956.valid ![2,1,2,5,0,0,0,0] ![5,1,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2946,valid2955⟩
def node2957 : Tree := .branch 0 2 node2945 node2956
theorem valid2957 : node2957.valid ![1,1,2,5,0,0,0,0] ![5,1,2,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2945,valid2956⟩
def node2958 : Tree := (.bad r2604)
theorem valid2958 : node2958.valid ![1,1,2,10,0,0,0,0] ![5,1,2,10,3,2,2,2]=true := by decide +kernel
def node2959 : Tree := .branch 3 10 node2957 node2958
theorem valid2959 : node2959.valid ![1,1,2,5,0,0,0,0] ![5,1,2,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2957,valid2958⟩
def node2960 : Tree := .branch 0 1 node2942 node2959
theorem valid2960 : node2960.valid ![0,1,2,5,0,0,0,0] ![5,1,2,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2942,valid2959⟩
def node2961 : Tree := (.bad r340)
theorem valid2961 : node2961.valid ![0,1,2,5,4,0,0,0] ![5,1,2,10,4,2,2,2]=true := by decide +kernel
def node2962 : Tree := .branch 4 4 node2960 node2961
theorem valid2962 : node2962.valid ![0,1,2,5,0,0,0,0] ![5,1,2,10,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2960,valid2961⟩
def node2963 : Tree := (.bad r714)
theorem valid2963 : node2963.valid ![0,1,2,5,0,3,0,0] ![5,1,2,10,4,3,2,2]=true := by decide +kernel
def node2964 : Tree := .branch 5 3 node2962 node2963
theorem valid2964 : node2964.valid ![0,1,2,5,0,0,0,0] ![5,1,2,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2962,valid2963⟩
def node2965 : Tree := .branch 3 5 node2939 node2964
theorem valid2965 : node2965.valid ![0,1,2,4,0,0,0,0] ![5,1,2,10,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2939,valid2964⟩
def node2966 : Tree := (.bad r335)
theorem valid2966 : node2966.valid ![0,1,2,4,5,0,0,0] ![5,1,2,10,5,3,2,2]=true := by decide +kernel
def node2967 : Tree := .branch 4 5 node2965 node2966
theorem valid2967 : node2967.valid ![0,1,2,4,0,0,0,0] ![5,1,2,10,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2965,valid2966⟩
def node2968 : Tree := (.bad r260)
theorem valid2968 : node2968.valid ![0,1,2,4,0,4,0,0] ![5,1,2,10,5,4,2,2]=true := by decide +kernel
def node2969 : Tree := .branch 5 4 node2967 node2968
theorem valid2969 : node2969.valid ![0,1,2,4,0,0,0,0] ![5,1,2,10,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2967,valid2968⟩

end
end Profile61

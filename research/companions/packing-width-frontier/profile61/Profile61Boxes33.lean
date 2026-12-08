import Profile61Boxes32
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows18
import Profile61Rows2
import Profile61Rows24
import Profile61Rows29
import Profile61Rows32
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node2970 : Tree := (.bad r329)
theorem valid2970 : node2970.valid ![0,1,2,4,0,0,3,0] ![5,1,2,10,5,4,3,2]=true := by decide +kernel
def node2971 : Tree := .branch 6 3 node2969 node2970
theorem valid2971 : node2971.valid ![0,1,2,4,0,0,0,0] ![5,1,2,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2969,valid2970⟩
def node2972 : Tree := .branch 3 4 node2932 node2971
theorem valid2972 : node2972.valid ![0,1,2,3,0,0,0,0] ![5,1,2,10,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2932,valid2971⟩
def node2973 : Tree := (.bad r248)
theorem valid2973 : node2973.valid ![0,1,2,3,0,0,0,3] ![5,1,2,10,5,4,3,3]=true := by decide +kernel
def node2974 : Tree := .branch 7 3 node2972 node2973
theorem valid2974 : node2974.valid ![0,1,2,3,0,0,0,0] ![5,1,2,10,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2972,valid2973⟩
def node2975 : Tree := .branch 3 3 node2915 node2974
theorem valid2975 : node2975.valid ![0,1,2,2,0,0,0,0] ![5,1,2,10,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2915,valid2974⟩
def node2976 : Tree := (.bad r710)
theorem valid2976 : node2976.valid ![0,1,2,2,6,0,0,0] ![5,1,2,10,6,4,3,3]=true := by decide +kernel
def node2977 : Tree := .branch 4 6 node2975 node2976
theorem valid2977 : node2977.valid ![0,1,2,2,0,0,0,0] ![5,1,2,10,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2975,valid2976⟩
def node2978 : Tree := (.bad r240)
theorem valid2978 : node2978.valid ![0,1,2,2,0,5,0,0] ![5,1,2,10,6,5,3,3]=true := by decide +kernel
def node2979 : Tree := .branch 5 5 node2977 node2978
theorem valid2979 : node2979.valid ![0,1,2,2,0,0,0,0] ![5,1,2,10,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2977,valid2978⟩
def node2980 : Tree := (.bad r237)
theorem valid2980 : node2980.valid ![0,1,2,2,0,0,4,0] ![5,1,2,10,6,5,4,3]=true := by decide +kernel
def node2981 : Tree := .branch 6 4 node2979 node2980
theorem valid2981 : node2981.valid ![0,1,2,2,0,0,0,0] ![5,1,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2979,valid2980⟩
def node2982 : Tree := .branch 3 2 node2898 node2981
theorem valid2982 : node2982.valid ![0,1,2,1,0,0,0,0] ![5,1,2,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2898,valid2981⟩
def node2983 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r301))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid2983 : node2983.valid ![0,2,2,1,0,0,0,0] ![0,2,2,1,0,5,4,3]=true := by decide +kernel
def node2984 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r67)) (.bad r300))))
theorem valid2984 : node2984.valid ![1,2,2,1,0,0,0,0] ![5,2,2,1,0,0,4,3]=true := by decide +kernel
def node2985 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))) (.bad r70)))
theorem valid2985 : node2985.valid ![1,2,2,1,0,1,0,0] ![1,2,2,1,0,5,3,2]=true := by decide +kernel
def node2986 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))) (.branch 5 5 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r72))) (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r302))) (.bad r71)) (.bad r226))))) (.bad r4544))) (.bad r70)))
theorem valid2986 : node2986.valid ![2,2,2,1,0,1,0,0] ![5,2,2,1,0,5,3,2]=true := by decide +kernel
def node2987 : Tree := .branch 0 2 node2985 node2986
theorem valid2987 : node2987.valid ![1,2,2,1,0,1,0,0] ![5,2,2,1,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2985,valid2986⟩
def node2988 : Tree := (.bad r68)
theorem valid2988 : node2988.valid ![1,2,2,1,0,1,4,0] ![5,2,2,1,0,5,4,2]=true := by decide +kernel
def node2989 : Tree := .branch 6 4 node2987 node2988
theorem valid2989 : node2989.valid ![1,2,2,1,0,1,0,0] ![5,2,2,1,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2987,valid2988⟩
def node2990 : Tree := (.bad r225)
theorem valid2990 : node2990.valid ![1,2,2,1,0,1,0,3] ![5,2,2,1,0,5,4,3]=true := by decide +kernel
def node2991 : Tree := .branch 7 3 node2989 node2990
theorem valid2991 : node2991.valid ![1,2,2,1,0,1,0,0] ![5,2,2,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2989,valid2990⟩
def node2992 : Tree := .branch 5 1 node2984 node2991
theorem valid2992 : node2992.valid ![1,2,2,1,0,0,0,0] ![5,2,2,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2984,valid2991⟩
def node2993 : Tree := .branch 0 1 node2983 node2992
theorem valid2993 : node2993.valid ![0,2,2,1,0,0,0,0] ![5,2,2,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2983,valid2992⟩
def node2994 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r233))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r311)) (.bad r898))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r310))) (.bad r234)) (.bad r897))) (.bad r309)) (.bad r308))) (.bad r232)) (.bad r306)))
theorem valid2994 : node2994.valid ![0,2,2,1,1,0,0,0] ![0,2,2,1,6,4,3,2]=true := by decide +kernel
def node2995 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304))) (.bad r228))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r305))) (.bad r78)) (.bad r304))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r305))) (.branch 5 3 (.branch 7 1 .skip (.bad r229)) (.bad r4545))) (.bad r78)) (.bad r304)))) (.bad r228))))
theorem valid2995 : node2995.valid ![1,2,2,1,1,0,0,0] ![5,2,2,1,1,4,3,2]=true := by decide +kernel
def node2996 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r898))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r310))) (.bad r234)) (.bad r897))) (.bad r309)) (.bad r308)))
theorem valid2996 : node2996.valid ![1,2,2,1,2,0,0,0] ![1,2,2,1,6,3,2,2]=true := by decide +kernel
def node2997 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r307))) (.bad r231))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r307))) (.bad r231)) (.bad r4546))))
theorem valid2997 : node2997.valid ![2,2,2,1,2,0,0,0] ![5,2,2,1,2,3,2,2]=true := by decide +kernel
def node2998 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r898))) (.branch 4 5 (.branch 7 1 .skip (.bad r235)) (.bad r3708))) (.bad r234)) (.bad r897))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r4548))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r311))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r898))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r310)) (.bad r3708))) (.bad r234)) (.bad r897)))) (.bad r309)) (.bad r308))
theorem valid2998 : node2998.valid ![2,2,2,1,3,0,0,0] ![5,2,2,1,6,3,2,2]=true := by decide +kernel
def node2999 : Tree := .branch 4 3 node2997 node2998
theorem valid2999 : node2999.valid ![2,2,2,1,2,0,0,0] ![5,2,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2997,valid2998⟩
def node3000 : Tree := .branch 0 2 node2996 node2999
theorem valid3000 : node3000.valid ![1,2,2,1,2,0,0,0] ![5,2,2,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2996,valid2999⟩
def node3001 : Tree := (.bad r232)
theorem valid3001 : node3001.valid ![1,2,2,1,2,4,0,0] ![5,2,2,1,6,4,2,2]=true := by decide +kernel
def node3002 : Tree := .branch 5 4 node3000 node3001
theorem valid3002 : node3002.valid ![1,2,2,1,2,0,0,0] ![5,2,2,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3000,valid3001⟩
def node3003 : Tree := (.bad r306)
theorem valid3003 : node3003.valid ![1,2,2,1,2,0,3,0] ![5,2,2,1,6,4,3,2]=true := by decide +kernel
def node3004 : Tree := .branch 6 3 node3002 node3003
theorem valid3004 : node3004.valid ![1,2,2,1,2,0,0,0] ![5,2,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3002,valid3003⟩
def node3005 : Tree := .branch 4 2 node2995 node3004
theorem valid3005 : node3005.valid ![1,2,2,1,1,0,0,0] ![5,2,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2995,valid3004⟩
def node3006 : Tree := .branch 0 1 node2994 node3005
theorem valid3006 : node3006.valid ![0,2,2,1,1,0,0,0] ![5,2,2,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2994,valid3005⟩
def node3007 : Tree := (.bad r80)
theorem valid3007 : node3007.valid ![0,2,2,1,1,5,0,0] ![5,2,2,1,6,5,3,2]=true := by decide +kernel
def node3008 : Tree := .branch 5 5 node3006 node3007
theorem valid3008 : node3008.valid ![0,2,2,1,1,0,0,0] ![5,2,2,1,6,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3006,valid3007⟩
def node3009 : Tree := (.bad r75)
theorem valid3009 : node3009.valid ![0,2,2,1,1,0,4,0] ![5,2,2,1,6,5,4,2]=true := by decide +kernel
def node3010 : Tree := .branch 6 4 node3008 node3009
theorem valid3010 : node3010.valid ![0,2,2,1,1,0,0,0] ![5,2,2,1,6,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3008,valid3009⟩
def node3011 : Tree := (.bad r303)
theorem valid3011 : node3011.valid ![0,2,2,1,1,0,0,3] ![5,2,2,1,6,5,4,3]=true := by decide +kernel
def node3012 : Tree := .branch 7 3 node3010 node3011
theorem valid3012 : node3012.valid ![0,2,2,1,1,0,0,0] ![5,2,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3010,valid3011⟩
def node3013 : Tree := .branch 4 1 node2993 node3012
theorem valid3013 : node3013.valid ![0,2,2,1,0,0,0,0] ![5,2,2,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2993,valid3012⟩
def node3014 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239))) (.bad r100)) (.bad r313))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r106)) (.bad r242))) (.bad r316))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r112)) (.bad r244))) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r246))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r901))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r900))) (.bad r115)) (.bad r319))) (.bad r111)) (.bad r899))) (.bad r317)) (.bad r105)))
theorem valid3014 : node3014.valid ![0,2,2,2,0,0,0,0] ![0,2,2,2,5,4,3,3]=true := by decide +kernel
def node3015 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239))) (.bad r100)) (.bad r313))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r238))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r314))) (.bad r239))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r238)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r314))) (.bad r239)) (.bad r4549)))) (.bad r100)) (.bad r313))))
theorem valid3015 : node3015.valid ![1,2,2,2,0,0,0,0] ![5,2,2,2,0,4,3,3]=true := by decide +kernel
def node3016 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r316))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r246)) (.bad r321)))) (.branch 4 4 (.branch 5 1 .skip (.bad r320)) (.bad r901))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r247)) (.bad r245)) (.bad r900))) (.bad r115)) (.bad r319))) (.bad r111)) (.bad r899)))
theorem valid3016 : node3016.valid ![1,2,2,2,1,0,0,0] ![1,2,2,2,5,3,3,2]=true := by decide +kernel
def node3017 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r315))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r316))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r241)) (.bad r315)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r242)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r4552))) (.bad r316))) (.bad r4551)))
theorem valid3017 : node3017.valid ![2,2,2,2,1,0,0,0] ![5,2,2,2,1,3,3,2]=true := by decide +kernel
def node3018 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r244))) (.bad r243))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r3710))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r900))) (.bad r115)) (.bad r319)) (.bad r3709))) (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r243)) (.bad r318)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r244))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r901))) (.branch 4 4 (.branch 7 1 .skip (.bad r245)) (.bad r3710))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r321)) (.bad r320)) (.bad r900))) (.bad r319)) (.bad r3709))) (.bad r4553))) (.bad r111)) (.bad r899))
theorem valid3018 : node3018.valid ![2,2,2,2,2,0,0,0] ![5,2,2,2,5,3,3,2]=true := by decide +kernel
def node3019 : Tree := .branch 4 2 node3017 node3018
theorem valid3019 : node3019.valid ![2,2,2,2,1,0,0,0] ![5,2,2,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3017,valid3018⟩
def node3020 : Tree := .branch 0 2 node3016 node3019
theorem valid3020 : node3020.valid ![1,2,2,2,1,0,0,0] ![5,2,2,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3016,valid3019⟩
def node3021 : Tree := (.bad r317)
theorem valid3021 : node3021.valid ![1,2,2,2,1,4,0,0] ![5,2,2,2,5,4,3,2]=true := by decide +kernel
def node3022 : Tree := .branch 5 4 node3020 node3021
theorem valid3022 : node3022.valid ![1,2,2,2,1,0,0,0] ![5,2,2,2,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3020,valid3021⟩
def node3023 : Tree := (.bad r105)
theorem valid3023 : node3023.valid ![1,2,2,2,1,0,0,3] ![5,2,2,2,5,4,3,3]=true := by decide +kernel
def node3024 : Tree := .branch 7 3 node3022 node3023
theorem valid3024 : node3024.valid ![1,2,2,2,1,0,0,0] ![5,2,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3022,valid3023⟩
def node3025 : Tree := .branch 4 1 node3015 node3024
theorem valid3025 : node3025.valid ![1,2,2,2,0,0,0,0] ![5,2,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3015,valid3024⟩
def node3026 : Tree := .branch 0 1 node3014 node3025
theorem valid3026 : node3026.valid ![0,2,2,2,0,0,0,0] ![5,2,2,2,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3014,valid3025⟩
def node3027 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 7 2 .skip (.bad r127)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r903))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r711))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r905))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r904))) (.bad r251)))
theorem valid3027 : node3027.valid ![0,2,2,3,0,0,0,0] ![0,2,2,3,4,3,3,2]=true := by decide +kernel
def node3028 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r903))) (.bad r132)) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r327))) (.branch 5 1 (.branch 4 4 .skip (.bad r256)) (.bad r905))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r255))) (.bad r328)) (.bad r326))) (.bad r254)) (.bad r253)) (.bad r904))) (.bad r251)))
theorem valid3028 : node3028.valid ![1,2,2,3,0,0,0,0] ![1,2,2,3,4,3,3,2]=true := by decide +kernel
def node3029 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r250))) (.bad r249))) (.bad r126))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 2 .skip (.bad r322)))) (.bad r4554))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r249)) (.bad r323)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r250))) (.bad r126)) (.bad r4555))))
theorem valid3029 : node3029.valid ![2,2,2,3,0,0,0,0] ![5,2,2,3,0,3,3,2]=true := by decide +kernel
def node3030 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r711)))) (.branch 4 3 (.branch 5 1 .skip (.bad r905)) (.bad r3713))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r3712))) (.bad r253)) (.bad r904)))
theorem valid3030 : node3030.valid ![2,2,2,3,1,0,0,0] ![2,2,2,3,4,2,2,2]=true := by decide +kernel
def node3031 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r252)) (.bad r325))) (.bad r324))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r252))) (.branch 6 1 (.branch 7 1 .skip (.bad r325)) (.bad r903))) (.bad r132)) (.bad r324))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r324)) (.bad r903)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r252))) (.bad r325))) (.bad r6598)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r327)) (.bad r711)))) (.branch 4 3 (.branch 5 1 .skip (.bad r905)) (.bad r3713))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r328)) (.bad r326)) (.bad r3712))) (.bad r253)) (.bad r904)))
theorem valid3031 : node3031.valid ![3,2,2,3,1,0,0,0] ![5,2,2,3,4,2,2,2]=true := by decide +kernel
def node3032 : Tree := .branch 0 3 node3030 node3031
theorem valid3032 : node3032.valid ![2,2,2,3,1,0,0,0] ![5,2,2,3,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3030,valid3031⟩
def node3033 : Tree := (.bad r251)
theorem valid3033 : node3033.valid ![2,2,2,3,1,0,3,0] ![5,2,2,3,4,2,3,2]=true := by decide +kernel
def node3034 : Tree := .branch 6 3 node3032 node3033
theorem valid3034 : node3034.valid ![2,2,2,3,1,0,0,0] ![5,2,2,3,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3032,valid3033⟩
def node3035 : Tree := (.bad r3711)
theorem valid3035 : node3035.valid ![2,2,2,3,1,3,0,0] ![5,2,2,3,4,3,3,2]=true := by decide +kernel
def node3036 : Tree := .branch 5 3 node3034 node3035
theorem valid3036 : node3036.valid ![2,2,2,3,1,0,0,0] ![5,2,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3034,valid3035⟩
def node3037 : Tree := .branch 4 1 node3029 node3036
theorem valid3037 : node3037.valid ![2,2,2,3,0,0,0,0] ![5,2,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3029,valid3036⟩
def node3038 : Tree := .branch 0 2 node3028 node3037
theorem valid3038 : node3038.valid ![1,2,2,3,0,0,0,0] ![5,2,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3028,valid3037⟩
def node3039 : Tree := .branch 0 1 node3027 node3038
theorem valid3039 : node3039.valid ![0,2,2,3,0,0,0,0] ![5,2,2,3,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3027,valid3038⟩
def node3040 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r908))) (.bad r259)) (.bad r907))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r909))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r713))) (.branch 4 3 (.branch 7 1 .skip (.bad r263)) (.bad r910))) (.bad r262)) (.bad r712))) (.bad r332)) (.bad r331)))
theorem valid3040 : node3040.valid ![0,2,2,4,0,0,0,0] ![0,2,2,4,4,3,2,2]=true := by decide +kernel
def node3041 : Tree := (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r265))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r913))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r339)) (.bad r338)) (.bad r715))) (.bad r337)) (.bad r912))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r342)) (.bad r344)))) (.branch 4 1 (.branch 5 1 .skip (.bad r718)) (.bad r915))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r343)) (.bad r341)) (.bad r914))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 .skip (.bad r916))) (.branch 3 8 (.branch 4 1 .skip (.bad r347)) (.bad r349))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r348)) (.bad r721))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r351)) (.bad r276)) (.bad r345)) (.bad r720))) (.bad r346))) (.bad r719)) (.bad r717))) (.bad r340)) (.bad r714)) (.bad r911))
theorem valid3041 : node3041.valid ![0,2,2,5,0,0,0,0] ![0,2,2,9,4,3,2,2]=true := by decide +kernel
def node3042 : Tree := .branch 3 5 node3040 node3041
theorem valid3042 : node3042.valid ![0,2,2,4,0,0,0,0] ![0,2,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3040,valid3041⟩
def node3043 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r148))) (.bad r908))) (.bad r259)) (.bad r907))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r262)) (.bad r333)) (.bad r713))) (.bad r712))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r152)) (.bad r263))) (.bad r334)) (.bad r909))) (.bad r332)) (.bad r331)))
theorem valid3043 : node3043.valid ![1,2,2,4,0,0,0,0] ![1,2,2,4,3,3,2,2]=true := by decide +kernel
def node3044 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r908)) (.bad r3714))) (.bad r259)) (.bad r907))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r712))) (.branch 5 1 (.branch 4 3 .skip (.bad r334)) (.bad r3716))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r333))) (.bad r713)) (.bad r909))) (.bad r332)) (.bad r331)) (.bad r3715)))
theorem valid3044 : node3044.valid ![2,2,2,4,0,0,0,0] ![2,2,2,4,3,3,2,2]=true := by decide +kernel
def node3045 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r908))) (.branch 5 2 (.branch 7 1 .skip (.bad r330)) (.bad r3714))) (.bad r259)) (.bad r907))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r712)) (.bad r910)))) (.branch 5 1 (.branch 4 3 .skip (.bad r334)) (.bad r3716))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r261)) (.bad r333)) (.bad r5282))) (.bad r713)) (.bad r909))) (.bad r332)) (.bad r331)) (.bad r3715)))
theorem valid3045 : node3045.valid ![3,2,2,4,0,0,0,0] ![5,2,2,4,3,3,2,2]=true := by decide +kernel
def node3046 : Tree := .branch 0 3 node3044 node3045
theorem valid3046 : node3046.valid ![2,2,2,4,0,0,0,0] ![5,2,2,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3044,valid3045⟩
def node3047 : Tree := .branch 0 2 node3043 node3046
theorem valid3047 : node3047.valid ![1,2,2,4,0,0,0,0] ![5,2,2,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3043,valid3046⟩
def node3048 : Tree := (.branch 3 6 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r913))) (.branch 4 2 (.branch 7 1 .skip (.bad r338)) (.bad r2708))) (.bad r337)) (.bad r912))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r2710))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r344)) (.bad r718)) (.bad r914))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r721))) (.branch 3 8 (.branch 6 1 .skip (.bad r345)) (.bad r2656))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r348)) (.bad r720)) (.bad r916))) (.bad r2655)) (.bad r2711))) (.bad r719)) (.bad r717)) (.bad r2709)))
theorem valid3048 : node3048.valid ![1,2,2,5,0,0,0,0] ![1,2,2,9,3,2,2,1]=true := by decide +kernel
def node3049 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r3717))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r716))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r913))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r338)) (.bad r715)) (.bad r2708))) (.bad r337)) (.bad r912))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r336)))) (.branch 6 1 (.branch 5 2 .skip (.bad r266)) (.bad r3717))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5286))) (.bad r716))) (.branch 4 2 (.branch 7 1 .skip (.bad r267)) (.bad r913))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r338)) (.bad r715)) (.bad r2708))) (.bad r337)) (.bad r912))))
theorem valid3049 : node3049.valid ![2,2,2,5,0,0,0,0] ![5,2,2,5,3,2,2,1]=true := by decide +kernel
def node3050 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r273))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r2710))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r344)) (.bad r718)) (.bad r914))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r721))) (.branch 3 8 (.branch 6 1 .skip (.bad r345)) (.bad r2656))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r348)) (.bad r720)) (.bad r916))) (.bad r2655)) (.bad r2711))) (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r915))) (.branch 4 1 (.branch 7 1 .skip (.bad r341)) (.bad r2710))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r344)) (.bad r5287))) (.bad r718)) (.bad r914))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.branch 0 4 .skip (.bad r5191))) (.branch 0 4 (.branch 3 8 .skip (.bad r721)) (.bad r5289))) (.branch 0 4 (.branch 3 8 (.branch 6 1 .skip (.bad r345)) (.bad r2656)) (.bad r5290))) (.branch 3 8 (.branch 5 1 (.branch 6 1 .skip (.bad r348)) (.bad r720)) (.bad r916))) (.bad r2655)) (.bad r2711)))) (.bad r719)) (.bad r717)) (.bad r2709))
theorem valid3050 : node3050.valid ![2,2,2,6,0,0,0,0] ![5,2,2,9,3,2,2,1]=true := by decide +kernel
def node3051 : Tree := .branch 3 6 node3049 node3050
theorem valid3051 : node3051.valid ![2,2,2,5,0,0,0,0] ![5,2,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3049,valid3050⟩
def node3052 : Tree := .branch 0 2 node3048 node3051
theorem valid3052 : node3052.valid ![1,2,2,5,0,0,0,0] ![5,2,2,9,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3048,valid3051⟩
def node3053 : Tree := (.bad r714)
theorem valid3053 : node3053.valid ![1,2,2,5,0,3,0,0] ![5,2,2,9,3,3,2,1]=true := by decide +kernel
def node3054 : Tree := .branch 5 3 node3052 node3053
theorem valid3054 : node3054.valid ![1,2,2,5,0,0,0,0] ![5,2,2,9,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid3052,valid3053⟩
def node3055 : Tree := (.bad r911)
theorem valid3055 : node3055.valid ![1,2,2,5,0,0,0,2] ![5,2,2,9,3,3,2,2]=true := by decide +kernel
def node3056 : Tree := .branch 7 2 node3054 node3055
theorem valid3056 : node3056.valid ![1,2,2,5,0,0,0,0] ![5,2,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3054,valid3055⟩
def node3057 : Tree := .branch 3 5 node3047 node3056
theorem valid3057 : node3057.valid ![1,2,2,4,0,0,0,0] ![5,2,2,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3047,valid3056⟩
def node3058 : Tree := (.bad r2707)
theorem valid3058 : node3058.valid ![1,2,2,4,4,0,0,0] ![5,2,2,9,4,3,2,2]=true := by decide +kernel
def node3059 : Tree := .branch 4 4 node3057 node3058
theorem valid3059 : node3059.valid ![1,2,2,4,0,0,0,0] ![5,2,2,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid3057,valid3058⟩

end
end Profile61

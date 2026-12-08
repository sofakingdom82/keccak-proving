import Profile61Boxes9
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows29
import Profile61Rows31
import Profile61Rows32
import Profile61Rows35
import Profile61Rows36
import Profile61Rows38
import Profile61Rows5
import Profile61Rows6
import Profile61Rows8
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node900 : Tree := .branch 5 1 node898 node899
theorem valid900 : node900.valid ![2,6,0,2,0,0,0,0] ![5,9,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid898,valid899⟩
def node901 : Tree := .skip
theorem valid901 : node901.valid ![2,10,0,2,0,0,0,0] ![5,10,0,2,0,4,3,3]=true := by decide +kernel
def node902 : Tree := .branch 1 10 node900 node901
theorem valid902 : node902.valid ![2,6,0,2,0,0,0,0] ![5,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid900,valid901⟩
def node903 : Tree := .branch 0 2 node897 node902
theorem valid903 : node903.valid ![1,6,0,2,0,0,0,0] ![5,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid897,valid902⟩
def node904 : Tree := .branch 1 6 node890 node903
theorem valid904 : node904.valid ![1,5,0,2,0,0,0,0] ![5,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid890,valid903⟩
def node905 : Tree := .branch 0 1 node887 node904
theorem valid905 : node905.valid ![0,5,0,2,0,0,0,0] ![5,10,0,2,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid887,valid904⟩
def node906 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1254)) (.bad r1471))) (.bad r112)) (.bad r1253))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.bad r1473))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1048))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r119)) (.bad r120)) (.bad r1256))) (.bad r1047))) (.bad r117)) (.bad r115)) (.bad r1472))) (.bad r111)))
theorem valid906 : node906.valid ![0,5,0,2,1,0,0,0] ![0,5,0,2,6,3,3,2]=true := by decide +kernel
def node907 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1672))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r1673))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1254))) (.branch 5 2 (.branch 7 1 .skip (.bad r113)) (.bad r1471))) (.bad r112)) (.bad r1253))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r1255)) (.bad r1675))) (.branch 7 1 (.branch 4 4 .skip (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r1256))) (.bad r1473))) (.bad r115)) (.bad r1472)) (.bad r1674))) (.bad r111)))
theorem valid907 : node907.valid ![0,6,0,2,1,0,0,0] ![0,6,0,2,5,3,3,2]=true := by decide +kernel
def node908 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1469))) (.bad r1672))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1252))) (.bad r1890))) (.bad r1673)) (.bad r1889))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1469)) (.bad r1672)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2296))) (.bad r1890))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1252)) (.bad r2295))) (.bad r2080))) (.bad r1673)) (.bad r1889))) (.bad r2079)))
theorem valid908 : node908.valid ![0,7,0,2,1,0,0,0] ![0,10,0,2,1,3,3,2]=true := by decide +kernel
def node909 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1891))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r113))) (.branch 6 1 (.branch 7 1 .skip (.bad r1254)) (.bad r1471))) (.bad r112)) (.bad r1253))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1894))) (.branch 4 4 (.branch 7 1 .skip (.bad r1255)) (.bad r1675))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1256)) (.bad r1473)) (.bad r1893))) (.bad r115)) (.bad r1472)) (.bad r1674)))
theorem valid909 : node909.valid ![0,7,0,2,2,0,0,0] ![0,7,0,2,5,2,2,2]=true := by decide +kernel
def node910 : Tree := (.branch 7 2 (.branch 4 5 (.branch 7 1 (.branch 1 9 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1893))) (.branch 5 1 (.branch 6 1 .skip (.bad r1675)) (.bad r2082))) (.bad r1472)) (.bad r1674))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r2082)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1675)) (.bad r2299))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r2479))) (.branch 4 3 (.branch 6 1 .skip (.bad r2299)) (.bad r2480))) (.bad r2478))) (.bad r2297))) (.branch 6 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2298))) (.branch 1 9 (.branch 5 1 .skip (.bad r1473)) (.bad r2300))) (.bad r1254)) (.bad r1894)) (.bad r1891))) (.bad r2083)) (.bad r2081))
theorem valid910 : node910.valid ![0,8,0,2,2,0,0,0] ![0,10,0,2,5,2,2,2]=true := by decide +kernel
def node911 : Tree := .branch 1 8 node909 node910
theorem valid911 : node911.valid ![0,7,0,2,2,0,0,0] ![0,10,0,2,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid909,valid910⟩
def node912 : Tree := (.bad r111)
theorem valid912 : node912.valid ![0,7,0,2,2,0,3,0] ![0,10,0,2,5,2,3,2]=true := by decide +kernel
def node913 : Tree := .branch 6 3 node911 node912
theorem valid913 : node913.valid ![0,7,0,2,2,0,0,0] ![0,10,0,2,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid911,valid912⟩
def node914 : Tree := (.bad r1892)
theorem valid914 : node914.valid ![0,7,0,2,2,3,0,0] ![0,10,0,2,5,3,3,2]=true := by decide +kernel
def node915 : Tree := .branch 5 3 node913 node914
theorem valid915 : node915.valid ![0,7,0,2,2,0,0,0] ![0,10,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid913,valid914⟩
def node916 : Tree := .branch 4 2 node908 node915
theorem valid916 : node916.valid ![0,7,0,2,1,0,0,0] ![0,10,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid908,valid915⟩
def node917 : Tree := .branch 1 7 node907 node916
theorem valid917 : node917.valid ![0,6,0,2,1,0,0,0] ![0,10,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid907,valid916⟩
def node918 : Tree := (.bad r1676)
theorem valid918 : node918.valid ![0,6,0,2,6,0,0,0] ![0,10,0,2,6,3,3,2]=true := by decide +kernel
def node919 : Tree := .branch 4 6 node917 node918
theorem valid919 : node919.valid ![0,6,0,2,1,0,0,0] ![0,10,0,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid917,valid918⟩
def node920 : Tree := .branch 1 6 node906 node919
theorem valid920 : node920.valid ![0,5,0,2,1,0,0,0] ![0,10,0,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid906,valid919⟩
def node921 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r1254))) (.bad r1253))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1047)) (.bad r1256)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1473)) (.bad r2917))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1048)) (.bad r1255)) (.bad r2916))) (.bad r115)) (.bad r1472))) (.bad r111)) (.bad r2915)))
theorem valid921 : node921.valid ![1,5,0,2,1,0,0,0] ![1,5,0,2,5,3,3,2]=true := by decide +kernel
def node922 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r4020))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r4021))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1469))) (.bad r4020))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107)) (.bad r5778))) (.bad r109))) (.bad r106)) (.bad r4021))))
theorem valid922 : node922.valid ![2,5,0,2,1,0,0,0] ![5,5,0,2,1,3,3,2]=true := by decide +kernel
def node923 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r1254))) (.bad r1253))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1047)) (.bad r1256)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1473)) (.bad r2917))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1048)) (.bad r1255)) (.bad r2916))) (.bad r115)) (.bad r1472)))
theorem valid923 : node923.valid ![2,5,0,2,2,0,0,0] ![2,5,0,2,5,2,2,2]=true := by decide +kernel
def node924 : Tree := (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r113))) (.branch 6 1 (.branch 7 1 .skip (.bad r1254)) (.bad r1471))) (.bad r112)) (.bad r1253))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r1254))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1254)) (.bad r6972)))) (.bad r5779))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1047)) (.bad r5780))) (.bad r1256))) (.branch 4 4 (.branch 5 1 .skip (.bad r1473)) (.bad r2917))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r1048)) (.bad r5781))) (.bad r1255)) (.bad r2916))) (.bad r115)) (.bad r1472)))
theorem valid924 : node924.valid ![3,5,0,2,2,0,0,0] ![5,5,0,2,5,2,2,2]=true := by decide +kernel
def node925 : Tree := .branch 0 3 node923 node924
theorem valid925 : node925.valid ![2,5,0,2,2,0,0,0] ![5,5,0,2,5,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid923,valid924⟩
def node926 : Tree := (.bad r111)
theorem valid926 : node926.valid ![2,5,0,2,2,0,3,0] ![5,5,0,2,5,2,3,2]=true := by decide +kernel
def node927 : Tree := .branch 6 3 node925 node926
theorem valid927 : node927.valid ![2,5,0,2,2,0,0,0] ![5,5,0,2,5,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid925,valid926⟩
def node928 : Tree := (.bad r2915)
theorem valid928 : node928.valid ![2,5,0,2,2,3,0,0] ![5,5,0,2,5,3,3,2]=true := by decide +kernel
def node929 : Tree := .branch 5 3 node927 node928
theorem valid929 : node929.valid ![2,5,0,2,2,0,0,0] ![5,5,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid927,valid928⟩
def node930 : Tree := .branch 4 2 node922 node929
theorem valid930 : node930.valid ![2,5,0,2,1,0,0,0] ![5,5,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid922,valid929⟩
def node931 : Tree := .branch 0 2 node921 node930
theorem valid931 : node931.valid ![1,5,0,2,1,0,0,0] ![5,5,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid921,valid930⟩
def node932 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1672))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r3067))) (.bad r1673))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r1254))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r1255)) (.bad r1675))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1256)) (.bad r1473)) (.bad r2916))) (.bad r1472)) (.bad r1674))) (.bad r2915)) (.bad r3068)))
theorem valid932 : node932.valid ![1,6,0,2,1,0,0,0] ![1,6,0,2,5,3,2,2]=true := by decide +kernel
def node933 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1469)) (.bad r1672)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1252))) (.bad r1890))) (.bad r1673)) (.bad r1889))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2477)) (.bad r1469))) (.bad r1672))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r2296))) (.bad r1890))) (.branch 5 2 (.branch 7 1 .skip (.bad r2080)) (.bad r3308))) (.bad r1673)) (.bad r1889))))
theorem valid933 : node933.valid ![1,7,0,2,1,0,0,0] ![1,10,0,2,1,3,2,2]=true := by decide +kernel
def node934 : Tree := (.branch 7 2 (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1254)) (.bad r1891))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1894))) (.branch 4 4 (.branch 7 1 .skip (.bad r1255)) (.bad r1675))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1473)) (.bad r1893)) (.bad r3191))) (.bad r1472)) (.bad r1674))) (.branch 6 2 (.branch 4 5 (.branch 6 1 (.branch 7 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r2478))) (.branch 5 2 (.branch 1 10 .skip (.bad r2480)) (.bad r1674))) (.bad r2082))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1894)) (.bad r2300))) (.bad r3310))) (.branch 7 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2299))) (.branch 1 9 (.branch 5 1 .skip (.bad r1893)) (.bad r3406))) (.bad r1471)) (.bad r1675)) (.bad r1891))) (.bad r2083)) (.bad r3309))) (.bad r1892)) (.bad r3068))
theorem valid934 : node934.valid ![1,7,0,2,2,0,0,0] ![1,10,0,2,5,3,2,2]=true := by decide +kernel
def node935 : Tree := .branch 4 2 node933 node934
theorem valid935 : node935.valid ![1,7,0,2,1,0,0,0] ![1,10,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid933,valid934⟩
def node936 : Tree := .branch 1 7 node932 node935
theorem valid936 : node936.valid ![1,6,0,2,1,0,0,0] ![1,10,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid932,valid935⟩
def node937 : Tree := (.branch 1 7 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1469))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r3067))) (.bad r1673))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1469)) (.bad r1672)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r2296))) (.bad r1890))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1252)) (.bad r3308))) (.bad r3067))) (.bad r1673)) (.bad r1889))))
theorem valid937 : node937.valid ![2,6,0,2,1,0,0,0] ![2,9,0,2,1,3,2,2]=true := by decide +kernel
def node938 : Tree := (.branch 1 9 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1469))) (.bad r1672))) (.branch 7 2 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r1252)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r4214))) (.bad r4933))) (.bad r1889))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r5997))) (.bad r5995)) .skip)) (.branch 6 1 (.branch 5 2 .skip (.branch 0 4 (.branch 1 7 (.branch 5 3 .skip (.bad r109)) (.bad r1890)) (.bad r5996))) (.bad r3067))) (.bad r1673))) .skip)
theorem valid938 : node938.valid ![3,6,0,2,1,0,0,0] ![5,9,0,2,1,3,2,2]=true := by decide +kernel
def node939 : Tree := .branch 0 3 node937 node938
theorem valid939 : node939.valid ![2,6,0,2,1,0,0,0] ![5,9,0,2,1,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid937,valid938⟩
def node940 : Tree := (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r1254))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r2917))) (.branch 4 4 (.branch 7 1 .skip (.bad r1255)) (.bad r1675))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1256)) (.bad r1473)) (.bad r2916))) (.bad r1472)) (.bad r1674)))
theorem valid940 : node940.valid ![2,6,0,2,2,0,0,0] ![2,6,0,2,5,2,2,1]=true := by decide +kernel
def node941 : Tree := (.branch 4 5 (.branch 7 1 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1253)) (.bad r1471)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1893))) (.branch 5 1 (.branch 6 1 .skip (.bad r1675)) (.bad r3191))) (.bad r1472)) (.bad r1674))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1674)) (.bad r2082)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1675)) (.bad r4215))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r3406))) (.branch 4 3 (.branch 6 1 .skip (.bad r2299)) (.bad r4297))) (.bad r3405))) (.bad r3309))) (.branch 6 1 (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 8 .skip (.bad r3310))) (.branch 1 8 (.branch 5 1 .skip (.bad r1473)) (.bad r4216))) (.bad r1254)) (.bad r1894)) (.bad r1891))) (.bad r4148))
theorem valid941 : node941.valid ![2,7,0,2,2,0,0,0] ![2,9,0,2,5,2,2,1]=true := by decide +kernel
def node942 : Tree := .branch 1 7 node940 node941
theorem valid942 : node942.valid ![2,6,0,2,2,0,0,0] ![2,9,0,2,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid940,valid941⟩
def node943 : Tree := (.branch 1 9 (.branch 4 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3309))) (.branch 6 2 (.branch 1 8 .skip (.bad r4215)) (.bad r1253))) (.bad r1471))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r1471)) (.bad r7069))) (.bad r5999))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1891)) (.bad r5998))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r113)) (.bad r4935)) (.bad r6000))) (.bad r110)) (.bad r1254))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4148)) (.bad r6001))) (.branch 4 4 (.branch 0 5 (.branch 1 8 .skip (.bad r4216)) (.bad r7070)) (.bad r2917))) (.branch 4 4 (.branch 7 1 (.branch 1 8 .skip (.bad r5036)) (.bad r1255)) (.bad r1675))) (.branch 4 4 (.branch 6 1 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1473)) (.bad r2916)) (.bad r4839))) (.bad r1472)) (.bad r1674))) .skip)
theorem valid943 : node943.valid ![3,6,0,2,2,0,0,0] ![5,9,0,2,5,2,2,1]=true := by decide +kernel
def node944 : Tree := .branch 0 3 node942 node943
theorem valid944 : node944.valid ![2,6,0,2,2,0,0,0] ![5,9,0,2,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid942,valid943⟩
def node945 : Tree := (.bad r2915)
theorem valid945 : node945.valid ![2,6,0,2,2,3,0,0] ![5,9,0,2,5,3,2,1]=true := by decide +kernel
def node946 : Tree := .branch 5 3 node944 node945
theorem valid946 : node946.valid ![2,6,0,2,2,0,0,0] ![5,9,0,2,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid944,valid945⟩
def node947 : Tree := (.bad r3068)
theorem valid947 : node947.valid ![2,6,0,2,2,0,0,2] ![5,9,0,2,5,3,2,2]=true := by decide +kernel
def node948 : Tree := .branch 7 2 node946 node947
theorem valid948 : node948.valid ![2,6,0,2,2,0,0,0] ![5,9,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid946,valid947⟩
def node949 : Tree := .branch 4 2 node939 node948
theorem valid949 : node949.valid ![2,6,0,2,1,0,0,0] ![5,9,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid939,valid948⟩
def node950 : Tree := .skip
theorem valid950 : node950.valid ![2,10,0,2,1,0,0,0] ![5,10,0,2,5,3,2,2]=true := by decide +kernel
def node951 : Tree := .branch 1 10 node949 node950
theorem valid951 : node951.valid ![2,6,0,2,1,0,0,0] ![5,10,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid949,valid950⟩
def node952 : Tree := .branch 0 2 node936 node951
theorem valid952 : node952.valid ![1,6,0,2,1,0,0,0] ![5,10,0,2,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid936,valid951⟩
def node953 : Tree := (.bad r3066)
theorem valid953 : node953.valid ![1,6,0,2,1,0,3,0] ![5,10,0,2,5,3,3,2]=true := by decide +kernel
def node954 : Tree := .branch 6 3 node952 node953
theorem valid954 : node954.valid ![1,6,0,2,1,0,0,0] ![5,10,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid952,valid953⟩
def node955 : Tree := .branch 1 6 node931 node954
theorem valid955 : node955.valid ![1,5,0,2,1,0,0,0] ![5,10,0,2,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid931,valid954⟩
def node956 : Tree := (.bad r2832)
theorem valid956 : node956.valid ![1,5,0,2,6,0,0,0] ![5,10,0,2,6,3,3,2]=true := by decide +kernel
def node957 : Tree := .branch 4 6 node955 node956
theorem valid957 : node957.valid ![1,5,0,2,1,0,0,0] ![5,10,0,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid955,valid956⟩
def node958 : Tree := .branch 0 1 node920 node957
theorem valid958 : node958.valid ![0,5,0,2,1,0,0,0] ![5,10,0,2,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid920,valid957⟩
def node959 : Tree := (.bad r1470)
theorem valid959 : node959.valid ![0,5,0,2,1,4,0,0] ![5,10,0,2,6,4,3,2]=true := by decide +kernel
def node960 : Tree := .branch 5 4 node958 node959
theorem valid960 : node960.valid ![0,5,0,2,1,0,0,0] ![5,10,0,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid958,valid959⟩
def node961 : Tree := (.bad r105)
theorem valid961 : node961.valid ![0,5,0,2,1,0,0,3] ![5,10,0,2,6,4,3,3]=true := by decide +kernel
def node962 : Tree := .branch 7 3 node960 node961
theorem valid962 : node962.valid ![0,5,0,2,1,0,0,0] ![5,10,0,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid960,valid961⟩
def node963 : Tree := .branch 4 1 node905 node962
theorem valid963 : node963.valid ![0,5,0,2,0,0,0,0] ![5,10,0,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid905,valid962⟩
def node964 : Tree := (.bad r1466)
theorem valid964 : node964.valid ![0,5,0,2,0,0,4,0] ![5,10,0,2,6,4,4,3]=true := by decide +kernel
def node965 : Tree := .branch 6 4 node963 node964
theorem valid965 : node965.valid ![0,5,0,2,0,0,0,0] ![5,10,0,2,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid963,valid964⟩
def node966 : Tree := .branch 1 5 node882 node965
theorem valid966 : node966.valid ![0,4,0,2,0,0,0,0] ![5,10,0,2,6,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid882,valid965⟩
def node967 : Tree := (.bad r1251)
theorem valid967 : node967.valid ![0,4,0,2,0,5,0,0] ![5,10,0,2,6,5,4,3]=true := by decide +kernel
def node968 : Tree := .branch 5 5 node966 node967
theorem valid968 : node968.valid ![0,4,0,2,0,0,0,0] ![5,10,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid966,valid967⟩
def node969 : Tree := .branch 1 4 node855 node968
theorem valid969 : node969.valid ![0,3,0,2,0,0,0,0] ![5,10,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid855,valid968⟩
def node970 : Tree := .branch 1 3 node824 node969
theorem valid970 : node970.valid ![0,2,0,2,0,0,0,0] ![5,10,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid824,valid969⟩
def node971 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r128))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140))) (.branch 7 1 (.branch 4 5 (.branch 5 2 .skip (.bad r116)) (.bad r142)) (.bad r138))) (.bad r117)) (.bad r115)) (.bad r139))) (.bad r111))) (.bad r134)) (.bad r105)))
theorem valid971 : node971.valid ![0,2,0,3,0,0,0,0] ![0,2,0,3,5,4,3,3]=true := by decide +kernel
def node972 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r128))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127)))) (.bad r100)) (.bad r126))))
theorem valid972 : node972.valid ![1,2,0,3,0,0,0,0] ![5,2,0,3,0,4,3,3]=true := by decide +kernel
def node973 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 7 1 .skip (.bad r77)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r143))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r140))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r142)) (.bad r138))) (.bad r117)) (.bad r115)) (.bad r139))) (.bad r111)))
theorem valid973 : node973.valid ![1,2,0,3,1,0,0,0] ![1,2,0,3,5,3,3,2]=true := by decide +kernel
def node974 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r106)) (.bad r133))) (.bad r132))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r132))))
theorem valid974 : node974.valid ![2,2,0,3,1,0,0,0] ![5,2,0,3,1,3,3,2]=true := by decide +kernel
def node975 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r141))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r140))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r142)) (.bad r138))) (.bad r117)) (.bad r115)) (.bad r139)))
theorem valid975 : node975.valid ![2,2,0,3,2,0,0,0] ![2,2,0,3,5,3,2,2]=true := by decide +kernel
def node976 : Tree := (.branch 5 3 (.branch 4 3 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r136))) (.bad r135))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r136))) (.bad r135))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r113))) (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r141)) (.bad r143)))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r4515))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r4514))) (.bad r115)) (.bad r139))) (.bad r4513))
theorem valid976 : node976.valid ![3,2,0,3,2,0,0,0] ![5,2,0,3,5,3,2,2]=true := by decide +kernel
def node977 : Tree := .branch 0 3 node975 node976
theorem valid977 : node977.valid ![2,2,0,3,2,0,0,0] ![5,2,0,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid975,valid976⟩
def node978 : Tree := (.bad r111)
theorem valid978 : node978.valid ![2,2,0,3,2,0,3,0] ![5,2,0,3,5,3,3,2]=true := by decide +kernel
def node979 : Tree := .branch 6 3 node977 node978
theorem valid979 : node979.valid ![2,2,0,3,2,0,0,0] ![5,2,0,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid977,valid978⟩
def node980 : Tree := .branch 4 2 node974 node979
theorem valid980 : node980.valid ![2,2,0,3,1,0,0,0] ![5,2,0,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid974,valid979⟩
def node981 : Tree := .branch 0 2 node973 node980
theorem valid981 : node981.valid ![1,2,0,3,1,0,0,0] ![5,2,0,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid973,valid980⟩
def node982 : Tree := (.bad r134)
theorem valid982 : node982.valid ![1,2,0,3,1,4,0,0] ![5,2,0,3,5,4,3,2]=true := by decide +kernel
def node983 : Tree := .branch 5 4 node981 node982
theorem valid983 : node983.valid ![1,2,0,3,1,0,0,0] ![5,2,0,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid981,valid982⟩
def node984 : Tree := (.bad r105)
theorem valid984 : node984.valid ![1,2,0,3,1,0,0,3] ![5,2,0,3,5,4,3,3]=true := by decide +kernel
def node985 : Tree := .branch 7 3 node983 node984
theorem valid985 : node985.valid ![1,2,0,3,1,0,0,0] ![5,2,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid983,valid984⟩
def node986 : Tree := .branch 4 1 node972 node985
theorem valid986 : node986.valid ![1,2,0,3,0,0,0,0] ![5,2,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid972,valid985⟩
def node987 : Tree := .branch 0 1 node971 node986
theorem valid987 : node987.valid ![0,2,0,3,0,0,0,0] ![5,2,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid971,valid986⟩
def node988 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 4 4 (.branch 6 1 .skip (.bad r156)) (.bad r868))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153))) (.bad r134)) (.bad r149)))
theorem valid988 : node988.valid ![0,2,0,4,0,0,0,0] ![0,2,0,4,5,4,3,2]=true := by decide +kernel
def node989 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))) (.bad r126)))
theorem valid989 : node989.valid ![1,2,0,4,0,0,0,0] ![1,2,0,4,0,4,3,2]=true := by decide +kernel

end
end Profile61

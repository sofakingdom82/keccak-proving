import Profile60Boxes9
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows15
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows20
import Profile60Rows21
import Profile60Rows3
import Profile60Rows4
import Profile60Rows5
import Profile60Rows6
import Profile60Rows7
import Profile60Rows8
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node900 : Tree := (.bad r1605)
theorem valid900 : node900.valid ![1,4,1,5,0,0,2] ![5,4,1,9,3,2,2]=true := by decide +kernel
def node901 : Tree := .branch 6 2 node899 node900
theorem valid901 : node901.valid ![1,4,1,5,0,0,0] ![5,4,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid899,valid900⟩
def node902 : Tree := .branch 3 5 node894 node901
theorem valid902 : node902.valid ![1,4,1,4,0,0,0] ![5,4,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid894,valid901⟩
def node903 : Tree := (.bad r1553)
theorem valid903 : node903.valid ![1,4,1,4,4,0,0] ![5,4,1,9,4,2,2]=true := by decide +kernel
def node904 : Tree := .branch 4 4 node902 node903
theorem valid904 : node904.valid ![1,4,1,4,0,0,0] ![5,4,1,9,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid902,valid903⟩
def node905 : Tree := (.bad r1603)
theorem valid905 : node905.valid ![1,4,1,4,0,3,0] ![5,4,1,9,4,3,2]=true := by decide +kernel
def node906 : Tree := .branch 5 3 node904 node905
theorem valid906 : node906.valid ![1,4,1,4,0,0,0] ![5,4,1,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid904,valid905⟩
def node907 : Tree := .branch 0 1 node893 node906
theorem valid907 : node907.valid ![0,4,1,4,0,0,0] ![5,4,1,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid893,valid906⟩
def node908 : Tree := (.bad r117)
theorem valid908 : node908.valid ![0,4,1,4,0,0,3] ![5,4,1,9,4,3,3]=true := by decide +kernel
def node909 : Tree := .branch 6 3 node907 node908
theorem valid909 : node909.valid ![0,4,1,4,0,0,0] ![5,4,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid907,valid908⟩
def node910 : Tree := .branch 3 4 node892 node909
theorem valid910 : node910.valid ![0,4,1,3,0,0,0] ![5,4,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid892,valid909⟩
def node911 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r829))) (.branch 5 1 (.branch 4 4 .skip (.bad r116)) (.bad r711))) (.bad r587))) (.bad r710)))
theorem valid911 : node911.valid ![0,5,1,3,0,0,0] ![0,5,1,3,4,3,2]=true := by decide +kernel
def node912 : Tree := (.branch 4 4 (.branch 3 5 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r589))) (.bad r712))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r590))) (.bad r831))) (.bad r713)) (.bad r830))) (.branch 4 3 (.branch 5 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r832))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r474))) (.branch 5 1 (.branch 6 1 .skip (.bad r592)) (.bad r811))) (.bad r122)) (.bad r591))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r695)) (.bad r594)))) (.branch 3 7 (.branch 4 1 .skip (.bad r813)) (.bad r716))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r696)) (.bad r593)) (.bad r715))) (.bad r475)) (.bad r812))) (.bad r473)) (.bad r714))) (.bad r810))
theorem valid912 : node912.valid ![0,5,1,4,0,0,0] ![0,5,1,8,4,3,2]=true := by decide +kernel
def node913 : Tree := .branch 3 4 node911 node912
theorem valid913 : node913.valid ![0,5,1,3,0,0,0] ![0,5,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid911,valid912⟩
def node914 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r938))) (.branch 6 2 (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r586))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r918))) (.branch 4 3 (.branch 6 1 .skip (.bad r711)) (.bad r829))) (.bad r917))) (.bad r710)) (.bad r939))) (.branch 4 4 (.branch 1 8 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1042))) (.bad r938))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r829)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r586)) (.bad r711))) (.bad r918))) (.bad r710)) (.bad r939))) (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1403)) (.bad r1042))) (.bad r938))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r1300))) (.bad r1169))) (.branch 6 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r829)) (.bad r1299))) (.bad r1167))) (.bad r939)) (.bad r1168))) (.bad r1166))) (.bad r1058)))
theorem valid914 : node914.valid ![0,6,1,3,0,0,0] ![0,10,1,3,4,3,2]=true := by decide +kernel
def node915 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r472))) (.branch 6 1 (.branch 4 3 .skip (.bad r590)) (.bad r921))) (.bad r713)) (.bad r830))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r591)) (.bad r811)))) (.branch 5 1 (.branch 4 2 .skip (.bad r592)) (.bad r832))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r593)) (.bad r941))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r813)) (.bad r715)) (.bad r942))) (.bad r812)) (.bad r940))) (.bad r714)) (.bad r923)))
theorem valid915 : node915.valid ![0,6,1,4,0,0,0] ![0,6,1,8,3,2,2]=true := by decide +kernel
def node916 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r921))) (.branch 5 1 (.branch 6 1 .skip (.bad r831)) (.bad r1059))) (.bad r713)) (.bad r830))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r942)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1062)) (.bad r1064))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r941)) (.bad r832)) (.bad r1063))) (.bad r923)) (.bad r1061)))
theorem valid916 : node916.valid ![0,7,1,4,0,0,0] ![0,7,1,7,2,2,2]=true := by decide +kernel
def node917 : Tree := (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 1 9 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r1059)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1405))) (.bad r1303))) (.bad r1301))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 9 (.branch 4 2 .skip (.bad r831)) (.bad r1302))) (.bad r1171))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 1 9 .skip (.bad r1305))) (.branch 1 9 (.branch 3 6 .skip (.bad r1064)) (.bad r1304))) (.branch 3 6 (.branch 6 1 (.branch 1 10 .skip (.bad r1406)) (.bad r832)) (.bad r1173))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r1062)) (.bad r1063)) (.bad r1174))) (.bad r1061)) (.bad r1172))) (.bad r1170))
theorem valid917 : node917.valid ![0,8,1,4,0,0,0] ![0,10,1,7,2,2,2]=true := by decide +kernel
def node918 : Tree := .branch 1 8 node916 node917
theorem valid918 : node918.valid ![0,7,1,4,0,0,0] ![0,10,1,7,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid916,valid917⟩
def node919 : Tree := (.bad r1065)
theorem valid919 : node919.valid ![0,7,1,8,0,0,0] ![0,10,1,8,2,2,2]=true := by decide +kernel
def node920 : Tree := .branch 3 8 node918 node919
theorem valid920 : node920.valid ![0,7,1,4,0,0,0] ![0,10,1,8,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid918,valid919⟩
def node921 : Tree := (.bad r1060)
theorem valid921 : node921.valid ![0,7,1,4,3,0,0] ![0,10,1,8,3,2,2]=true := by decide +kernel
def node922 : Tree := .branch 4 3 node920 node921
theorem valid922 : node922.valid ![0,7,1,4,0,0,0] ![0,10,1,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid920,valid921⟩
def node923 : Tree := .branch 1 7 node915 node922
theorem valid923 : node923.valid ![0,6,1,4,0,0,0] ![0,10,1,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid915,valid922⟩
def node924 : Tree := (.bad r810)
theorem valid924 : node924.valid ![0,6,1,4,4,0,0] ![0,10,1,8,4,2,2]=true := by decide +kernel
def node925 : Tree := .branch 4 4 node923 node924
theorem valid925 : node925.valid ![0,6,1,4,0,0,0] ![0,10,1,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid923,valid924⟩
def node926 : Tree := (.bad r920)
theorem valid926 : node926.valid ![0,6,1,4,0,3,0] ![0,10,1,8,4,3,2]=true := by decide +kernel
def node927 : Tree := .branch 5 3 node925 node926
theorem valid927 : node927.valid ![0,6,1,4,0,0,0] ![0,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid925,valid926⟩
def node928 : Tree := .branch 3 4 node914 node927
theorem valid928 : node928.valid ![0,6,1,3,0,0,0] ![0,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid914,valid927⟩
def node929 : Tree := .branch 1 6 node913 node928
theorem valid929 : node929.valid ![0,5,1,3,0,0,0] ![0,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid913,valid928⟩
def node930 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r116))) (.branch 4 3 (.branch 6 1 .skip (.bad r711)) (.bad r829))) (.bad r587)) (.bad r1601))) (.bad r710)))
theorem valid930 : node930.valid ![1,5,1,3,0,0,0] ![1,5,1,3,4,3,2]=true := by decide +kernel
def node931 : Tree := (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r113)) (.bad r3337))) (.bad r1656)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1602))) (.branch 4 3 (.branch 6 1 .skip (.bad r711)) (.bad r829))) (.bad r587)) (.bad r1601))) (.branch 4 4 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r586)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r711))) (.branch 5 1 (.branch 6 1 .skip (.bad r1602)) (.bad r829))) (.bad r587)) (.bad r1601))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1601)) (.bad r829)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1602)) (.bad r3340))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r829))) (.bad r4005))) (.bad r4004))) (.bad r3339))) (.bad r2707))) (.bad r710)))
theorem valid931 : node931.valid ![2,5,1,3,0,0,0] ![5,5,1,3,4,3,2]=true := by decide +kernel
def node932 : Tree := .branch 0 2 node930 node931
theorem valid932 : node932.valid ![1,5,1,3,0,0,0] ![5,5,1,3,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid930,valid931⟩
def node933 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r590))) (.bad r831))) (.bad r713)) (.bad r830))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r591)) (.bad r811)))) (.branch 5 1 (.branch 4 2 .skip (.bad r592)) (.bad r832))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r593)) (.bad r1658))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.bad r594)) (.bad r813)) (.bad r715))) (.bad r812)) (.bad r1657))) (.bad r714)) (.bad r1605)))
theorem valid933 : node933.valid ![1,5,1,4,0,0,0] ![1,5,1,8,3,2,2]=true := by decide +kernel
def node934 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r472))) (.branch 6 1 (.branch 4 3 .skip (.bad r590)) (.bad r1604))) (.bad r713)) (.bad r830))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3342))) (.bad r831))) (.branch 4 2 (.branch 6 1 .skip (.bad r1604)) (.bad r2708))) (.bad r713)) (.bad r830))))
theorem valid934 : node934.valid ![2,5,1,4,0,0,0] ![5,5,1,4,3,2,2]=true := by decide +kernel
def node935 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r591)) (.bad r811)))) (.branch 5 1 (.branch 4 2 .skip (.bad r592)) (.bad r832))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r716))) (.branch 3 7 (.branch 6 1 .skip (.bad r593)) (.bad r1658))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r813)) (.bad r715)) (.bad r2295))) (.bad r812)) (.bad r1657))) (.branch 5 2 (.branch 3 8 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r1657)) (.bad r2295)))) (.branch 4 1 (.branch 3 6 .skip (.branch 0 4 (.branch 3 7 .skip (.bad r716)) (.bad r3345))) (.bad r2710))) (.branch 6 1 (.branch 3 7 (.branch 4 1 .skip (.branch 0 4 (.branch 3 6 (.branch 4 2 .skip (.bad r811)) (.bad r715)) (.bad r3343))) (.bad r1658)) (.bad r832))) (.bad r2711)) (.bad r2709))) (.bad r714)) (.bad r1605))
theorem valid935 : node935.valid ![2,5,1,5,0,0,0] ![5,5,1,8,3,2,2]=true := by decide +kernel
def node936 : Tree := .branch 3 5 node934 node935
theorem valid936 : node936.valid ![2,5,1,4,0,0,0] ![5,5,1,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid934,valid935⟩
def node937 : Tree := .branch 0 2 node933 node936
theorem valid937 : node937.valid ![1,5,1,4,0,0,0] ![5,5,1,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid933,valid936⟩
def node938 : Tree := (.bad r810)
theorem valid938 : node938.valid ![1,5,1,4,4,0,0] ![5,5,1,8,4,2,2]=true := by decide +kernel
def node939 : Tree := .branch 4 4 node937 node938
theorem valid939 : node939.valid ![1,5,1,4,0,0,0] ![5,5,1,8,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid937,valid938⟩
def node940 : Tree := (.bad r1603)
theorem valid940 : node940.valid ![1,5,1,4,0,3,0] ![5,5,1,8,4,3,2]=true := by decide +kernel
def node941 : Tree := .branch 5 3 node939 node940
theorem valid941 : node941.valid ![1,5,1,4,0,0,0] ![5,5,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid939,valid940⟩
def node942 : Tree := .branch 3 4 node932 node941
theorem valid942 : node942.valid ![1,5,1,3,0,0,0] ![5,5,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid932,valid941⟩
def node943 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r938))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r829)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r586)) (.bad r711))) (.bad r918))) (.bad r710)) (.bad r939))) (.branch 5 3 (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r831))) (.branch 4 2 (.branch 6 1 .skip (.bad r921)) (.bad r1742))) (.bad r713)) (.bad r830))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r942)))) (.branch 4 1 (.branch 3 7 .skip (.bad r716)) (.bad r1744))) (.branch 6 1 (.branch 3 7 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r811)) (.bad r715))) (.bad r941)) (.bad r832))) (.bad r714)) (.bad r923)) (.bad r1743))) (.bad r920)))
theorem valid943 : node943.valid ![1,6,1,3,0,0,0] ![1,6,1,7,3,3,2]=true := by decide +kernel
def node944 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1042)) (.bad r938)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r829)))) (.branch 5 1 (.branch 4 3 .skip (.bad r918)) (.bad r1812))) (.bad r939))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1403))) (.branch 6 2 (.branch 1 10 .skip (.bad r1404)) (.bad r1042))) (.bad r938))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r1300))) (.bad r1169))) (.branch 4 2 (.branch 6 1 .skip (.bad r1167)) (.bad r1884))) (.bad r939)) (.bad r1168))))
theorem valid944 : node944.valid ![1,7,1,3,0,0,0] ![1,10,1,3,3,2,2]=true := by decide +kernel
def node945 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r1059)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r712)) (.bad r921))) (.bad r831))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r1064))) (.branch 3 6 (.branch 6 1 .skip (.bad r832)) (.bad r1815))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r942)) (.bad r1062)) (.bad r1063))) (.bad r1061)) (.bad r1814))) (.branch 5 2 (.branch 3 7 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 6 (.branch 3 5 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1405))) (.branch 4 2 (.branch 1 10 .skip (.bad r1407)) (.bad r1172))) (.bad r1174))) (.branch 4 1 (.branch 3 5 .skip (.branch 1 9 (.branch 3 6 .skip (.bad r1064)) (.bad r1304))) (.bad r1886))) (.branch 6 1 (.branch 3 6 (.branch 4 2 (.branch 3 5 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r1303))) (.branch 1 9 (.branch 4 1 .skip (.bad r1063)) (.bad r1940))) (.bad r1059)) (.bad r1173)) (.bad r1171))) (.bad r1887)) (.bad r1885))) (.bad r1060)) (.bad r1813))
theorem valid945 : node945.valid ![1,7,1,4,0,0,0] ![1,10,1,7,3,2,2]=true := by decide +kernel
def node946 : Tree := .branch 3 4 node944 node945
theorem valid946 : node946.valid ![1,7,1,3,0,0,0] ![1,10,1,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid944,valid945⟩
def node947 : Tree := (.bad r1811)
theorem valid947 : node947.valid ![1,7,1,3,0,3,0] ![1,10,1,7,3,3,2]=true := by decide +kernel
def node948 : Tree := .branch 5 3 node946 node947
theorem valid948 : node948.valid ![1,7,1,3,0,0,0] ![1,10,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid946,valid947⟩
def node949 : Tree := .branch 1 7 node943 node948
theorem valid949 : node949.valid ![1,6,1,3,0,0,0] ![1,10,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid943,valid948⟩
def node950 : Tree := (.branch 1 7 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1656))) (.bad r938))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r829)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r586)) (.bad r711))) (.bad r918))) (.bad r710)) (.bad r939))) (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 9 .skip (.bad r1938)) (.bad r1042))) (.bad r938))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r1300))) (.bad r2368))) (.branch 6 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r829)) (.bad r1884))) (.bad r1812))) (.bad r939)) (.bad r2367))) (.bad r1811)))
theorem valid950 : node950.valid ![2,6,1,3,0,0,0] ![2,9,1,3,3,3,2]=true := by decide +kernel
def node951 : Tree := (.branch 1 9 (.branch 5 3 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 6 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1656))) (.bad r938))) (.branch 6 2 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r917)) (.bad r829)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 3 .skip (.bad r2414))) (.bad r2818))) (.bad r2367))) (.branch 1 8 (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3462))) (.bad r3460)) .skip)) (.branch 5 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r918)) (.bad r2368)) (.bad r3461))) (.bad r2757))) (.bad r939))) (.bad r2756)) .skip)
theorem valid951 : node951.valid ![3,6,1,3,0,0,0] ![5,9,1,3,3,3,2]=true := by decide +kernel
def node952 : Tree := .branch 0 3 node950 node951
theorem valid952 : node952.valid ![2,6,1,3,0,0,0] ![5,9,1,3,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid950,valid951⟩
def node953 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r589)) (.bad r712)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r921))) (.branch 5 1 (.branch 6 1 .skip (.bad r831)) (.bad r1742))) (.bad r713)) (.bad r830))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.branch 4 1 .skip (.branch 3 7 (.branch 4 2 .skip (.bad r940)) (.bad r942)))) (.branch 3 6 (.branch 4 1 .skip (.bad r1744)) (.bad r2330))) (.branch 4 1 (.branch 6 1 (.branch 3 7 .skip (.bad r941)) (.bad r832)) (.bad r2329))) (.bad r923)) (.bad r1743)))
theorem valid953 : node953.valid ![2,6,1,4,0,0,0] ![2,6,1,7,2,2,2]=true := by decide +kernel
def node954 : Tree := (.branch 6 2 (.branch 3 5 (.branch 6 1 (.branch 1 8 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r830)) (.bad r1059)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r1939))) (.bad r2415))) (.bad r1885))) (.branch 5 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r831)) (.bad r1886))) (.bad r2369))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 1 8 .skip (.bad r1887))) (.branch 1 8 (.branch 3 6 .skip (.bad r1064)) (.bad r2416))) (.branch 3 6 (.branch 6 1 (.branch 1 9 .skip (.bad r1940)) (.bad r832)) (.bad r1815))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r1062)) (.bad r1063)) (.bad r2370))) (.bad r1061)) (.bad r1814))) (.bad r1813))
theorem valid954 : node954.valid ![2,7,1,4,0,0,0] ![2,9,1,7,2,2,2]=true := by decide +kernel
def node955 : Tree := .branch 1 7 node953 node954
theorem valid955 : node955.valid ![2,6,1,4,0,0,0] ![2,9,1,7,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid953,valid954⟩
def node956 : Tree := (.branch 6 2 (.branch 1 9 (.branch 3 5 (.branch 6 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 2 (.branch 4 1 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r1885))) (.branch 5 2 (.branch 1 8 .skip (.bad r2415)) (.bad r830))) (.bad r1742))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 1 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r1742)) (.bad r3559))) (.bad r3464))) .skip)) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2369)) (.bad r3463))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r921)) (.bad r2820)) (.bad r3465))) (.bad r712)) (.bad r831))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 1 7 .skip (.bad r2821))) (.branch 3 6 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2416)) (.bad r3560))) (.bad r2330))) (.branch 3 6 (.branch 6 1 (.branch 1 8 .skip (.bad r2876)) (.bad r832)) (.bad r2760))) (.branch 5 1 (.branch 6 1 (.branch 3 7 (.branch 3 6 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2370)) (.bad r3466))) (.bad r942)) (.bad r1744)) (.bad r2329))) (.bad r1743)) (.bad r2759))) .skip) (.bad r2758))
theorem valid956 : node956.valid ![3,6,1,4,0,0,0] ![5,9,1,7,2,2,2]=true := by decide +kernel
def node957 : Tree := .branch 0 3 node955 node956
theorem valid957 : node957.valid ![2,6,1,4,0,0,0] ![5,9,1,7,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid955,valid956⟩
def node958 : Tree := (.bad r920)
theorem valid958 : node958.valid ![2,6,1,4,0,3,0] ![5,9,1,7,2,3,2]=true := by decide +kernel
def node959 : Tree := .branch 5 3 node957 node958
theorem valid959 : node959.valid ![2,6,1,4,0,0,0] ![5,9,1,7,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid957,valid958⟩
def node960 : Tree := (.bad r2328)
theorem valid960 : node960.valid ![2,6,1,4,3,0,0] ![5,9,1,7,3,3,2]=true := by decide +kernel
def node961 : Tree := .branch 4 3 node959 node960
theorem valid961 : node961.valid ![2,6,1,4,0,0,0] ![5,9,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid959,valid960⟩
def node962 : Tree := .branch 3 4 node952 node961
theorem valid962 : node962.valid ![2,6,1,3,0,0,0] ![5,9,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid952,valid961⟩
def node963 : Tree := .skip
theorem valid963 : node963.valid ![2,10,1,3,0,0,0] ![5,10,1,7,3,3,2]=true := by decide +kernel
def node964 : Tree := .branch 1 10 node962 node963
theorem valid964 : node964.valid ![2,6,1,3,0,0,0] ![5,10,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid962,valid963⟩
def node965 : Tree := .branch 0 2 node949 node964
theorem valid965 : node965.valid ![1,6,1,3,0,0,0] ![5,10,1,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid949,valid964⟩
def node966 : Tree := (.bad r1745)
theorem valid966 : node966.valid ![1,6,1,8,0,0,0] ![5,10,1,8,3,3,2]=true := by decide +kernel
def node967 : Tree := .branch 3 8 node965 node966
theorem valid967 : node967.valid ![1,6,1,3,0,0,0] ![5,10,1,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid965,valid966⟩
def node968 : Tree := (.bad r1741)
theorem valid968 : node968.valid ![1,6,1,3,4,0,0] ![5,10,1,8,4,3,2]=true := by decide +kernel
def node969 : Tree := .branch 4 4 node967 node968
theorem valid969 : node969.valid ![1,6,1,3,0,0,0] ![5,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid967,valid968⟩
def node970 : Tree := .branch 1 6 node942 node969
theorem valid970 : node970.valid ![1,5,1,3,0,0,0] ![5,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid942,valid969⟩
def node971 : Tree := .branch 0 1 node929 node970
theorem valid971 : node971.valid ![0,5,1,3,0,0,0] ![5,10,1,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid929,valid970⟩
def node972 : Tree := (.bad r833)
theorem valid972 : node972.valid ![0,5,1,9,0,0,0] ![5,10,1,9,4,3,2]=true := by decide +kernel
def node973 : Tree := .branch 3 9 node971 node972
theorem valid973 : node973.valid ![0,5,1,3,0,0,0] ![5,10,1,9,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid971,valid972⟩
def node974 : Tree := (.bad r828)
theorem valid974 : node974.valid ![0,5,1,3,0,0,3] ![5,10,1,9,4,3,3]=true := by decide +kernel
def node975 : Tree := .branch 6 3 node973 node974
theorem valid975 : node975.valid ![0,5,1,3,0,0,0] ![5,10,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid973,valid974⟩
def node976 : Tree := .branch 1 5 node910 node975
theorem valid976 : node976.valid ![0,4,1,3,0,0,0] ![5,10,1,9,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid910,valid975⟩
def node977 : Tree := (.bad r588)
theorem valid977 : node977.valid ![0,4,1,3,5,0,0] ![5,10,1,9,5,3,3]=true := by decide +kernel
def node978 : Tree := .branch 4 5 node976 node977
theorem valid978 : node978.valid ![0,4,1,3,0,0,0] ![5,10,1,9,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid976,valid977⟩
def node979 : Tree := (.bad r585)
theorem valid979 : node979.valid ![0,4,1,3,0,4,0] ![5,10,1,9,5,4,3]=true := by decide +kernel
def node980 : Tree := .branch 5 4 node978 node979
theorem valid980 : node980.valid ![0,4,1,3,0,0,0] ![5,10,1,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid978,valid979⟩
def node981 : Tree := .branch 3 3 node889 node980
theorem valid981 : node981.valid ![0,4,1,2,0,0,0] ![5,10,1,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid889,valid980⟩
def node982 : Tree := .branch 1 4 node850 node981
theorem valid982 : node982.valid ![0,3,1,2,0,0,0] ![5,10,1,9,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid850,valid981⟩
def node983 : Tree := (.bad r579)
theorem valid983 : node983.valid ![0,3,1,10,0,0,0] ![5,10,1,10,5,4,3]=true := by decide +kernel
def node984 : Tree := .branch 3 10 node982 node983
theorem valid984 : node984.valid ![0,3,1,2,0,0,0] ![5,10,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid982,valid983⟩
def node985 : Tree := .branch 1 3 node821 node984
theorem valid985 : node985.valid ![0,2,1,2,0,0,0] ![5,10,1,10,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid821,valid984⟩
def node986 : Tree := (.bad r469)
theorem valid986 : node986.valid ![0,2,1,2,6,0,0] ![5,10,1,10,6,4,3]=true := by decide +kernel
def node987 : Tree := .branch 4 6 node985 node986
theorem valid987 : node987.valid ![0,2,1,2,0,0,0] ![5,10,1,10,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid985,valid986⟩
def node988 : Tree := (.bad r40)
theorem valid988 : node988.valid ![0,2,1,2,0,5,0] ![5,10,1,10,6,5,3]=true := by decide +kernel
def node989 : Tree := .branch 5 5 node987 node988
theorem valid989 : node989.valid ![0,2,1,2,0,0,0] ![5,10,1,10,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid987,valid988⟩

end
end Profile60

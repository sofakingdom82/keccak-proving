import Profile60Boxes27
import Profile60Boxes28
import Profile60Boxes29
import Profile60Boxes30
import Profile60Boxes31
import Profile60Rows1
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows15
import Profile60Rows16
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
def node2880 : Tree := (.bad r1014)
theorem valid2880 : node2880.valid ![0,6,7,4,0,0,0] ![0,10,12,4,3,2,2]=true := by decide +kernel
def node2881 : Tree := .branch 3 4 node2879 node2880
theorem valid2881 : node2881.valid ![0,6,7,0,0,0,0] ![0,10,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2879,valid2880⟩
def node2882 : Tree := .branch 1 6 node2862 node2881
theorem valid2882 : node2882.valid ![0,5,7,0,0,0,0] ![0,10,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2862,valid2881⟩
def node2883 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1706))) (.branch 4 2 (.branch 6 1 .skip (.bad r879)) (.bad r1707))) (.bad r653)) (.bad r1705))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r883)) (.bad r1711)))) (.branch 4 1 (.branch 3 3 .skip (.bad r884)) (.bad r1710))) (.branch 6 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r767)) (.bad r882))) (.bad r885)) (.bad r1708))) (.bad r881)) (.bad r880)) (.bad r1709)))
theorem valid2883 : node2883.valid ![1,5,7,0,0,0,0] ![1,5,7,3,3,2,2]=true := by decide +kernel
def node2884 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r761)) (.bad r652)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r879))) (.branch 5 1 (.branch 6 1 .skip (.bad r1706)) (.bad r1707))) (.bad r653)) (.bad r1705))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r883)) (.bad r1711)))) (.branch 3 2 (.branch 4 1 .skip (.bad r1710)) (.bad r2319))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.bad r885)) (.bad r1708)) (.bad r2318))) (.bad r880)) (.bad r1709)))
theorem valid2884 : node2884.valid ![2,5,7,0,0,0,0] ![2,5,7,3,2,2,2]=true := by decide +kernel
def node2885 : Tree := (.branch 6 2 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1705)) (.bad r1707)))) (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r652)) (.bad r879)) (.bad r3410))) (.bad r1706))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 3 (.branch 3 2 (.branch 4 2 .skip (.branch 0 4 .skip (.bad r3411))) (.branch 4 2 (.branch 0 5 .skip (.bad r4030)) (.bad r883))) (.bad r1711))) (.branch 3 2 (.branch 4 1 .skip (.bad r1710)) (.bad r2319))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.branch 0 4 (.branch 3 3 .skip (.bad r885)) (.bad r3412))) (.bad r1708)) (.bad r2318))) (.bad r1709))) (.bad r2741))
theorem valid2885 : node2885.valid ![3,5,7,0,0,0,0] ![5,5,7,3,2,2,2]=true := by decide +kernel
def node2886 : Tree := .branch 0 3 node2884 node2885
theorem valid2886 : node2886.valid ![2,5,7,0,0,0,0] ![5,5,7,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2884,valid2885⟩
def node2887 : Tree := (.bad r2317)
theorem valid2887 : node2887.valid ![2,5,7,0,3,0,0] ![5,5,7,3,3,2,2]=true := by decide +kernel
def node2888 : Tree := .branch 4 3 node2886 node2887
theorem valid2888 : node2888.valid ![2,5,7,0,0,0,0] ![5,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2886,valid2887⟩
def node2889 : Tree := .branch 0 2 node2883 node2888
theorem valid2889 : node2889.valid ![1,5,7,0,0,0,0] ![5,5,7,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2883,valid2888⟩
def node2890 : Tree := (.branch 2 9 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r772)) (.bad r886)))) (.branch 5 1 (.branch 4 2 .skip (.bad r773)) (.bad r1714))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r891))) (.branch 3 2 (.branch 6 1 .skip (.bad r774)) (.bad r1716))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r889)) (.bad r890)) (.bad r1717))) (.bad r888)) (.bad r1715))) (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r1720))) (.branch 3 1 (.branch 6 1 .skip (.bad r893)) (.bad r1721))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r896)) (.bad r895)) (.bad r1718))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 11 .skip (.bad r902))) (.branch 2 11 (.branch 5 1 .skip (.bad r786)) (.bad r1724))) (.branch 4 1 (.branch 5 1 (.branch 2 12 .skip (.bad r903)) (.bad r899)) (.bad r900))) (.bad r1723)) (.bad r1722))) (.bad r897)) (.bad r894)) (.bad r1719)))
theorem valid2890 : node2890.valid ![1,5,8,0,0,0,0] ![1,5,12,3,2,2,1]=true := by decide +kernel
def node2891 : Tree := (.branch 0 3 (.branch 3 1 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r773))) (.branch 6 1 (.branch 4 2 .skip (.bad r886)) (.bad r1714))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r891))) (.branch 3 2 (.branch 6 1 .skip (.bad r774)) (.bad r1716))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r889)) (.bad r890)) (.bad r1717))) (.bad r1715))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.branch 3 1 (.branch 0 5 .skip (.bad r4031)) (.bad r1715))) (.bad r1717))) (.branch 4 1 (.branch 3 1 .skip (.branch 0 4 (.branch 3 2 .skip (.bad r891)) (.bad r3414))) (.bad r2321))) (.branch 6 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 .skip (.branch 0 4 .skip (.bad r3413))) (.branch 4 1 (.branch 0 5 .skip (.bad r4032)) (.bad r890))) (.bad r886)) (.bad r1716)) (.bad r1714))) (.bad r2742)))
theorem valid2891 : node2891.valid ![2,5,8,0,0,0,0] ![5,5,8,3,2,1,1]=true := by decide +kernel
def node2892 : Tree := (.branch 4 2 (.branch 3 3 (.branch 0 3 (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r1720))) (.branch 3 1 (.branch 6 1 .skip (.bad r893)) (.bad r1721))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r896)) (.bad r895)) (.bad r1718))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 11 .skip (.bad r902))) (.branch 2 11 (.branch 5 1 .skip (.bad r786)) (.bad r1724))) (.branch 2 11 (.branch 4 1 (.branch 5 1 .skip (.bad r899)) (.bad r900)) (.bad r2322))) (.bad r1723)) (.bad r1722))) (.branch 2 12 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 2 11 (.branch 2 10 (.branch 3 2 .skip (.branch 0 4 .skip (.bad r3415))) (.branch 3 2 (.branch 0 5 .skip (.bad r4034)) (.bad r1723))) (.bad r2322))) (.branch 2 10 (.branch 3 1 (.branch 0 5 .skip (.bad r4033)) (.bad r1720)) (.bad r1722))) (.branch 2 10 (.branch 3 1 (.branch 6 1 .skip (.bad r893)) (.bad r1721)) (.bad r2744))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 10 .skip (.branch 0 4 (.branch 2 11 .skip (.bad r1724)) (.bad r3416))) (.bad r895)) (.bad r1718)) (.bad r2743))) (.bad r2745))) (.bad r897)) (.bad r1719))
theorem valid2892 : node2892.valid ![2,5,9,0,0,0,0] ![5,5,12,3,2,1,1]=true := by decide +kernel
def node2893 : Tree := .branch 2 9 node2891 node2892
theorem valid2893 : node2893.valid ![2,5,8,0,0,0,0] ![5,5,12,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2891,valid2892⟩
def node2894 : Tree := (.bad r2320)
theorem valid2894 : node2894.valid ![2,5,8,0,0,2,0] ![5,5,12,3,2,2,1]=true := by decide +kernel
def node2895 : Tree := .branch 5 2 node2893 node2894
theorem valid2895 : node2895.valid ![2,5,8,0,0,0,0] ![5,5,12,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2893,valid2894⟩
def node2896 : Tree := .branch 0 2 node2890 node2895
theorem valid2896 : node2896.valid ![1,5,8,0,0,0,0] ![5,5,12,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2890,valid2895⟩
def node2897 : Tree := (.bad r887)
theorem valid2897 : node2897.valid ![1,5,8,0,3,0,0] ![5,5,12,3,3,2,1]=true := by decide +kernel
def node2898 : Tree := .branch 4 3 node2896 node2897
theorem valid2898 : node2898.valid ![1,5,8,0,0,0,0] ![5,5,12,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2896,valid2897⟩
def node2899 : Tree := (.bad r1713)
theorem valid2899 : node2899.valid ![1,5,8,0,0,0,2] ![5,5,12,3,3,2,2]=true := by decide +kernel
def node2900 : Tree := .branch 6 2 node2898 node2899
theorem valid2900 : node2900.valid ![1,5,8,0,0,0,0] ![5,5,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2898,valid2899⟩
def node2901 : Tree := .branch 2 8 node2889 node2900
theorem valid2901 : node2901.valid ![1,5,7,0,0,0,0] ![5,5,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2889,valid2900⟩
def node2902 : Tree := (.branch 2 8 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1007)) (.bad r1009)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r652)) (.bad r879))) (.bad r1008))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1786))) (.branch 3 2 (.branch 6 1 .skip (.bad r1010)) (.bad r1787))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r1013)) (.bad r1012)) (.bad r1784))) (.bad r1011)) (.bad r1785))) (.branch 5 2 (.branch 3 3 (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1017)) (.bad r1019)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1789)) (.bad r1791))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r1018)) (.bad r1016)) (.bad r1790))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 10 .skip (.branch 3 1 .skip (.branch 2 11 (.branch 3 2 .skip (.bad r1025)) (.bad r1027)))) (.branch 2 10 (.branch 3 1 .skip (.bad r1022)) (.bad r1024))) (.branch 2 10 (.branch 3 1 (.branch 6 1 .skip (.bad r893)) (.bad r1023)) (.bad r1794))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.bad r1026)) (.bad r895)) (.bad r1020)) (.bad r1793))) (.bad r1021))) (.bad r1792)) (.bad r1788)))
theorem valid2902 : node2902.valid ![1,6,7,0,0,0,0] ![1,6,11,3,2,2,1]=true := by decide +kernel
def node2903 : Tree := (.branch 1 8 (.branch 3 1 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r1008))) (.branch 6 1 (.branch 4 2 .skip (.bad r1009)) (.bad r1859))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1123))) (.branch 3 2 (.branch 6 1 .skip (.bad r1010)) (.bad r1124))) (.branch 3 2 (.branch 5 1 (.branch 6 1 .skip (.bad r1012)) (.bad r1121)) (.bad r1862))) (.bad r1122))) (.branch 4 2 (.branch 3 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 10 .skip (.branch 3 2 .skip (.bad r1451))) (.branch 3 1 (.branch 1 10 .skip (.bad r1450)) (.bad r1250))) (.branch 3 1 (.branch 6 1 .skip (.bad r1246)) (.bad r1916))) (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 1 9 (.branch 3 2 .skip (.bad r1251)) (.bad r1361))) (.bad r1248)) (.bad r1249))) (.bad r1252)) (.bad r1915)))
theorem valid2903 : node2903.valid ![1,7,7,0,0,0,0] ![1,10,7,3,2,1,1]=true := by decide +kernel
def node2904 : Tree := (.branch 4 2 (.branch 3 3 (.branch 1 8 (.branch 2 9 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 .skip (.bad r1128))) (.branch 3 1 (.branch 6 1 .skip (.bad r1016)) (.bad r1864))) (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.bad r1019)) (.bad r1126)) (.bad r1127))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 2 10 .skip (.bad r1132))) (.branch 2 10 (.branch 5 1 .skip (.bad r1020)) (.bad r1133))) (.branch 2 10 (.branch 4 1 (.branch 5 1 .skip (.bad r1023)) (.bad r1130)) (.bad r1866))) (.bad r1131)) (.bad r1865))) (.branch 6 1 (.branch 3 2 (.branch 2 11 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 10 .skip (.branch 1 9 .skip (.bad r1365))) (.branch 1 9 (.branch 2 9 .skip (.bad r1258)) (.bad r1363))) (.branch 1 9 (.branch 2 9 (.branch 5 1 .skip (.bad r1127)) (.bad r1259)) (.bad r1964))) (.branch 2 9 (.branch 4 1 (.branch 5 1 (.branch 1 10 .skip (.bad r1453)) (.bad r1254)) (.bad r1255)) (.bad r1918))) (.bad r1261)) (.bad r1256)) (.bad r1917))) (.bad r1129)) (.bad r1863))
theorem valid2904 : node2904.valid ![1,7,8,0,0,0,0] ![1,10,11,3,2,1,1]=true := by decide +kernel
def node2905 : Tree := .branch 2 8 node2903 node2904
theorem valid2905 : node2905.valid ![1,7,7,0,0,0,0] ![1,10,11,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2903,valid2904⟩
def node2906 : Tree := (.bad r1860)
theorem valid2906 : node2906.valid ![1,7,7,0,0,2,0] ![1,10,11,3,2,2,1]=true := by decide +kernel
def node2907 : Tree := .branch 5 2 node2905 node2906
theorem valid2907 : node2907.valid ![1,7,7,0,0,0,0] ![1,10,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2905,valid2906⟩
def node2908 : Tree := .branch 1 7 node2902 node2907
theorem valid2908 : node2908.valid ![1,6,7,0,0,0,0] ![1,10,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2902,valid2907⟩
def node2909 : Tree := (.branch 1 7 (.branch 3 1 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1007)) (.bad r1009)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1008)) (.bad r2357))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 .skip (.bad r1786))) (.branch 3 2 (.branch 6 1 .skip (.bad r1010)) (.bad r1787))) (.branch 5 1 (.branch 6 1 (.branch 3 3 .skip (.bad r1013)) (.bad r1012)) (.bad r1784))) (.bad r1011)) (.bad r1785))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 1 8 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1122)) (.bad r1862)))) (.branch 4 2 (.branch 3 1 .skip (.branch 4 1 (.branch 1 9 .skip (.branch 3 2 .skip (.bad r1963))) (.bad r2443))) (.bad r1915))) (.branch 4 1 (.branch 1 9 (.branch 3 1 .skip (.branch 1 8 (.branch 3 2 .skip (.bad r1123)) (.bad r1250))) (.bad r2485)) (.bad r1861))) (.branch 6 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 .skip (.branch 1 8 .skip (.bad r1249))) (.branch 1 8 (.branch 4 1 .skip (.bad r1121)) (.bad r1916))) (.bad r1009)) (.bad r1124)) (.bad r1859))) (.bad r2395)) (.bad r1860)))
theorem valid2909 : node2909.valid ![2,6,7,0,0,0,0] ![2,9,7,3,2,2,1]=true := by decide +kernel
def node2910 : Tree := (.branch 5 2 (.branch 1 9 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r1915)) (.bad r3594))) (.bad r4072))) (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2795))) (.branch 6 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r1009)) (.bad r2851)) (.bad r3512))) (.bad r2357))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 3 3 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2395)) (.bad r3514)))) (.branch 0 4 (.branch 1 7 (.branch 3 2 .skip (.bad r1786)) (.bad r2852)) (.bad r3513))) (.branch 3 2 (.branch 6 1 (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r1916)) (.bad r3595))) (.bad r4073)) (.bad r1010)) (.bad r1787))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2443)) (.bad r3596))) (.bad r1012)) (.bad r1784)) (.bad r2796))) (.bad r1785))) .skip) (.bad r2794))
theorem valid2910 : node2910.valid ![3,6,7,0,0,0,0] ![5,9,7,3,2,2,1]=true := by decide +kernel
def node2911 : Tree := .branch 0 3 node2909 node2910
theorem valid2911 : node2911.valid ![2,6,7,0,0,0,0] ![5,9,7,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2909,valid2910⟩
def node2912 : Tree := (.branch 2 9 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r1017)) (.bad r1019)))) (.branch 3 1 (.branch 4 1 .skip (.bad r1789)) (.bad r1791))) (.branch 4 1 (.branch 6 1 (.branch 3 2 .skip (.bad r1018)) (.bad r1016)) (.bad r1790))) (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 10 .skip (.bad r1024))) (.branch 2 10 (.branch 6 1 .skip (.bad r893)) (.bad r1794))) (.branch 2 10 (.branch 5 1 (.branch 6 1 .skip (.bad r895)) (.bad r1020)) (.bad r2359))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 11 .skip (.bad r1027)) (.bad r1022)) (.bad r1023)) (.bad r1793))) (.bad r1021)) (.bad r2358)))
theorem valid2912 : node2912.valid ![2,6,8,0,0,0,0] ![2,6,11,2,2,1,1]=true := by decide +kernel
def node2913 : Tree := (.branch 4 2 (.branch 2 11 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 8 (.branch 2 9 .skip (.branch 3 1 .skip (.branch 2 10 (.branch 3 2 .skip (.bad r1131)) (.bad r1866)))) (.branch 3 2 (.branch 2 9 .skip (.branch 3 1 (.branch 1 9 .skip (.branch 2 10 .skip (.bad r1365))) (.bad r1918))) (.bad r1256))) (.branch 1 8 (.branch 2 9 (.branch 3 1 .skip (.bad r1128)) (.bad r1865)) (.bad r1917))) (.branch 1 8 (.branch 2 9 (.branch 3 1 (.branch 6 1 .skip (.bad r1016)) (.bad r1864)) (.bad r2397)) (.bad r2444))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 2 9 .skip (.branch 1 8 (.branch 2 10 .skip (.bad r1133)) (.bad r1259))) (.bad r1964)) (.bad r1126)) (.bad r1127)) (.bad r2396))) (.bad r2398)) (.bad r1863))
theorem valid2913 : node2913.valid ![2,7,8,0,0,0,0] ![2,9,11,2,2,1,1]=true := by decide +kernel
def node2914 : Tree := .branch 1 7 node2912 node2913
theorem valid2914 : node2914.valid ![2,6,8,0,0,0,0] ![2,9,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2912,valid2913⟩
def node2915 : Tree := (.branch 1 9 (.branch 2 9 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 3 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 7 (.branch 0 5 .skip (.bad r4075)) (.bad r2853)))) (.branch 3 1 (.branch 0 5 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r1917)) (.bad r3597))) (.bad r4074)) (.bad r1791))) (.branch 3 1 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2444)) (.bad r3598))) (.bad r1016)) (.bad r2798))) (.branch 5 1 (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2396)) (.bad r3515))) (.bad r1019)) (.bad r1789)) (.bad r1790))) (.branch 6 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 2 10 .skip (.branch 1 8 (.branch 1 7 (.branch 2 11 .skip (.branch 0 4 .skip (.bad r3517))) (.branch 2 11 (.branch 0 5 .skip .skip) (.bad r2398))) (.bad r2899))) (.branch 0 4 (.branch 1 7 (.branch 2 10 .skip (.bad r1794)) (.bad r2397)) (.bad r3516))) (.branch 1 7 (.branch 2 10 (.branch 5 1 (.branch 0 5 .skip (.bad r4076)) (.bad r1020)) (.bad r2359)) (.bad r2854))) (.branch 2 10 (.branch 4 1 (.branch 5 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r1918)) (.bad r3599))) (.bad r1023)) (.bad r1793)) (.bad r2800))) (.bad r2358)) (.bad r2799))) .skip)
theorem valid2915 : node2915.valid ![3,6,8,0,0,0,0] ![5,9,11,2,1,1,1]=true := by decide +kernel
def node2916 : Tree := (.bad r2797)
theorem valid2916 : node2916.valid ![3,6,8,0,2,0,0] ![5,9,11,2,2,1,1]=true := by decide +kernel
def node2917 : Tree := .branch 4 2 node2915 node2916
theorem valid2917 : node2917.valid ![3,6,8,0,0,0,0] ![5,9,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2915,valid2916⟩
def node2918 : Tree := .branch 0 3 node2914 node2917
theorem valid2918 : node2918.valid ![2,6,8,0,0,0,0] ![5,9,11,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2914,valid2917⟩
def node2919 : Tree := (.bad r1792)
theorem valid2919 : node2919.valid ![2,6,8,3,0,0,0] ![5,9,11,3,2,1,1]=true := by decide +kernel
def node2920 : Tree := .branch 3 3 node2918 node2919
theorem valid2920 : node2920.valid ![2,6,8,0,0,0,0] ![5,9,11,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2918,valid2919⟩
def node2921 : Tree := (.bad r1788)
theorem valid2921 : node2921.valid ![2,6,8,0,0,2,0] ![5,9,11,3,2,2,1]=true := by decide +kernel
def node2922 : Tree := .branch 5 2 node2920 node2921
theorem valid2922 : node2922.valid ![2,6,8,0,0,0,0] ![5,9,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2920,valid2921⟩
def node2923 : Tree := .branch 2 8 node2911 node2922
theorem valid2923 : node2923.valid ![2,6,7,0,0,0,0] ![5,9,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2911,valid2922⟩
def node2924 : Tree := .skip
theorem valid2924 : node2924.valid ![2,10,7,0,0,0,0] ![5,10,11,3,2,2,1]=true := by decide +kernel
def node2925 : Tree := .branch 1 10 node2923 node2924
theorem valid2925 : node2925.valid ![2,6,7,0,0,0,0] ![5,10,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2923,valid2924⟩
def node2926 : Tree := .branch 0 2 node2908 node2925
theorem valid2926 : node2926.valid ![1,6,7,0,0,0,0] ![5,10,11,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2908,valid2925⟩
def node2927 : Tree := (.bad r1795)
theorem valid2927 : node2927.valid ![1,6,12,0,0,0,0] ![5,10,12,3,2,2,1]=true := by decide +kernel
def node2928 : Tree := .branch 2 12 node2926 node2927
theorem valid2928 : node2928.valid ![1,6,7,0,0,0,0] ![5,10,12,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2926,valid2927⟩
def node2929 : Tree := (.bad r1783)
theorem valid2929 : node2929.valid ![1,6,7,0,3,0,0] ![5,10,12,3,3,2,1]=true := by decide +kernel
def node2930 : Tree := .branch 4 3 node2928 node2929
theorem valid2930 : node2930.valid ![1,6,7,0,0,0,0] ![5,10,12,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2928,valid2929⟩
def node2931 : Tree := (.bad r1782)
theorem valid2931 : node2931.valid ![1,6,7,0,0,0,2] ![5,10,12,3,3,2,2]=true := by decide +kernel
def node2932 : Tree := .branch 6 2 node2930 node2931
theorem valid2932 : node2932.valid ![1,6,7,0,0,0,0] ![5,10,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2930,valid2931⟩
def node2933 : Tree := .branch 1 6 node2901 node2932
theorem valid2933 : node2933.valid ![1,5,7,0,0,0,0] ![5,10,12,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2901,valid2932⟩
def node2934 : Tree := (.bad r1712)
theorem valid2934 : node2934.valid ![1,5,7,4,0,0,0] ![5,10,12,4,3,2,2]=true := by decide +kernel
def node2935 : Tree := .branch 3 4 node2933 node2934
theorem valid2935 : node2935.valid ![1,5,7,0,0,0,0] ![5,10,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2933,valid2934⟩
def node2936 : Tree := .branch 0 1 node2882 node2935
theorem valid2936 : node2936.valid ![0,5,7,0,0,0,0] ![5,10,12,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2882,valid2935⟩
def node2937 : Tree := (.bad r904)
theorem valid2937 : node2937.valid ![0,5,13,0,0,0,0] ![5,10,13,4,3,2,2]=true := by decide +kernel
def node2938 : Tree := .branch 2 13 node2936 node2937
theorem valid2938 : node2938.valid ![0,5,7,0,0,0,0] ![5,10,13,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2936,valid2937⟩
def node2939 : Tree := (.bad r878)
theorem valid2939 : node2939.valid ![0,5,7,0,0,3,0] ![5,10,13,4,3,3,2]=true := by decide +kernel
def node2940 : Tree := .branch 5 3 node2938 node2939
theorem valid2940 : node2940.valid ![0,5,7,0,0,0,0] ![5,10,13,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2938,valid2939⟩
def node2941 : Tree := .branch 1 5 node2853 node2940
theorem valid2941 : node2941.valid ![0,4,7,0,0,0,0] ![5,10,13,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2853,valid2940⟩
def node2942 : Tree := (.bad r793)
theorem valid2942 : node2942.valid ![0,4,14,0,0,0,0] ![5,10,14,4,3,3,2]=true := by decide +kernel
def node2943 : Tree := .branch 2 14 node2941 node2942
theorem valid2943 : node2943.valid ![0,4,7,0,0,0,0] ![5,10,14,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2941,valid2942⟩
def node2944 : Tree := (.bad r771)
theorem valid2944 : node2944.valid ![0,4,7,5,0,0,0] ![5,10,14,5,3,3,2]=true := by decide +kernel
def node2945 : Tree := .branch 3 5 node2943 node2944
theorem valid2945 : node2945.valid ![0,4,7,0,0,0,0] ![5,10,14,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2943,valid2944⟩
def node2946 : Tree := (.bad r766)
theorem valid2946 : node2946.valid ![0,4,7,0,4,0,0] ![5,10,14,5,4,3,2]=true := by decide +kernel
def node2947 : Tree := .branch 4 4 node2945 node2946
theorem valid2947 : node2947.valid ![0,4,7,0,0,0,0] ![5,10,14,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2945,valid2946⟩
def node2948 : Tree := .branch 1 4 node2814 node2947
theorem valid2948 : node2948.valid ![0,3,7,0,0,0,0] ![5,10,14,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2814,valid2947⟩
def node2949 : Tree := (.bad r656)
theorem valid2949 : node2949.valid ![0,3,7,6,0,0,0] ![5,10,14,6,4,3,2]=true := by decide +kernel
def node2950 : Tree := .branch 3 6 node2948 node2949
theorem valid2950 : node2950.valid ![0,3,7,0,0,0,0] ![5,10,14,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2948,valid2949⟩
def node2951 : Tree := (.bad r540)
theorem valid2951 : node2951.valid ![0,3,7,0,0,0,3] ![5,10,14,6,4,3,3]=true := by decide +kernel
def node2952 : Tree := .branch 6 3 node2950 node2951
theorem valid2952 : node2952.valid ![0,3,7,0,0,0,0] ![5,10,14,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2950,valid2951⟩
def node2953 : Tree := .branch 2 7 node2757 node2952
theorem valid2953 : node2953.valid ![0,3,6,0,0,0,0] ![5,10,14,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2757,valid2952⟩
def node2954 : Tree := (.bad r640)
theorem valid2954 : node2954.valid ![0,3,6,0,5,0,0] ![5,10,14,6,5,3,3]=true := by decide +kernel
def node2955 : Tree := .branch 4 5 node2953 node2954
theorem valid2955 : node2955.valid ![0,3,6,0,0,0,0] ![5,10,14,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2953,valid2954⟩
def node2956 : Tree := .branch 1 3 node2652 node2955
theorem valid2956 : node2956.valid ![0,2,6,0,0,0,0] ![5,10,14,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2652,valid2955⟩
def node2957 : Tree := (.bad r566)
theorem valid2957 : node2957.valid ![0,2,15,0,0,0,0] ![5,10,15,6,5,3,3]=true := by decide +kernel
def node2958 : Tree := .branch 2 15 node2956 node2957
theorem valid2958 : node2958.valid ![0,2,6,0,0,0,0] ![5,10,15,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2956,valid2957⟩
def node2959 : Tree := (.bad r532)
theorem valid2959 : node2959.valid ![0,2,6,0,0,4,0] ![5,10,15,6,5,4,3]=true := by decide +kernel
def node2960 : Tree := .branch 5 4 node2958 node2959
theorem valid2960 : node2960.valid ![0,2,6,0,0,0,0] ![5,10,15,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2958,valid2959⟩
def node2961 : Tree := .branch 1 2 node2555 node2960
theorem valid2961 : node2961.valid ![0,1,6,0,0,0,0] ![5,10,15,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2555,valid2960⟩
def node2962 : Tree := (.bad r461)
theorem valid2962 : node2962.valid ![0,1,16,0,0,0,0] ![5,10,16,6,5,4,3]=true := by decide +kernel
def node2963 : Tree := .branch 2 16 node2961 node2962
theorem valid2963 : node2963.valid ![0,1,6,0,0,0,0] ![5,10,16,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2961,valid2962⟩
def node2964 : Tree := .branch 1 1 node2442 node2963
theorem valid2964 : node2964.valid ![0,0,6,0,0,0,0] ![5,10,16,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2442,valid2963⟩
def node2965 : Tree := (.bad r283)
theorem valid2965 : node2965.valid ![0,0,6,7,0,0,0] ![5,10,16,7,5,4,3]=true := by decide +kernel
def node2966 : Tree := .branch 3 7 node2964 node2965
theorem valid2966 : node2966.valid ![0,0,6,0,0,0,0] ![5,10,16,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2964,valid2965⟩
def node2967 : Tree := (.bad r283)
theorem valid2967 : node2967.valid ![0,0,6,8,0,0,0] ![5,10,16,8,5,4,3]=true := by decide +kernel
def node2968 : Tree := .branch 3 8 node2966 node2967
theorem valid2968 : node2968.valid ![0,0,6,0,0,0,0] ![5,10,16,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2966,valid2967⟩
def node2969 : Tree := (.bad r283)
theorem valid2969 : node2969.valid ![0,0,6,9,0,0,0] ![5,10,16,9,5,4,3]=true := by decide +kernel

end
end Profile60

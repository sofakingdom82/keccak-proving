import Profile61Boxes10
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows15
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows24
import Profile61Rows25
import Profile61Rows29
import Profile61Rows33
import Profile61Rows34
import Profile61Rows4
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
def node990 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r147))) (.bad r146))) (.branch 0 5 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r127)) (.bad r128)) (.bad r147))) (.bad r146))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r128))) (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))))) (.bad r4516))) (.bad r126)))
theorem valid990 : node990.valid ![2,2,0,4,0,0,0,0] ![5,2,0,4,0,4,3,2]=true := by decide +kernel
def node991 : Tree := .branch 0 2 node989 node990
theorem valid991 : node991.valid ![1,2,0,4,0,0,0,0] ![5,2,0,4,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid989,valid990⟩
def node992 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r868))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153)))
theorem valid992 : node992.valid ![1,2,0,4,1,0,0,0] ![1,2,0,4,5,3,2,2]=true := by decide +kernel
def node993 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r139)) (.bad r156)) (.bad r159))) (.bad r157))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r136)) (.bad r140))) (.bad r158)) (.bad r154))) (.bad r155)) (.bad r153)))
theorem valid993 : node993.valid ![2,2,0,4,1,0,0,0] ![2,2,0,4,4,3,2,2]=true := by decide +kernel
def node994 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r152))) (.branch 5 2 (.branch 7 1 .skip (.bad r150)) (.bad r4517))) (.bad r132)) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r868)))) (.branch 5 1 (.branch 4 4 .skip (.bad r158)) (.bad r4519))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r137)) (.bad r156))) (.bad r159)) (.bad r154))) (.bad r155)) (.bad r153)) (.bad r4518)))
theorem valid994 : node994.valid ![3,2,0,4,1,0,0,0] ![5,2,0,4,4,3,2,2]=true := by decide +kernel
def node995 : Tree := .branch 0 3 node993 node994
theorem valid995 : node995.valid ![2,2,0,4,1,0,0,0] ![5,2,0,4,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid993,valid994⟩
def node996 : Tree := (.bad r3692)
theorem valid996 : node996.valid ![2,2,0,4,5,0,0,0] ![5,2,0,4,5,3,2,2]=true := by decide +kernel
def node997 : Tree := .branch 4 5 node995 node996
theorem valid997 : node997.valid ![2,2,0,4,1,0,0,0] ![5,2,0,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid995,valid996⟩
def node998 : Tree := .branch 0 2 node992 node997
theorem valid998 : node998.valid ![1,2,0,4,1,0,0,0] ![5,2,0,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid992,valid997⟩
def node999 : Tree := (.bad r134)
theorem valid999 : node999.valid ![1,2,0,4,1,4,0,0] ![5,2,0,4,5,4,2,2]=true := by decide +kernel
def node1000 : Tree := .branch 5 4 node998 node999
theorem valid1000 : node1000.valid ![1,2,0,4,1,0,0,0] ![5,2,0,4,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid998,valid999⟩
def node1001 : Tree := (.bad r149)
theorem valid1001 : node1001.valid ![1,2,0,4,1,0,3,0] ![5,2,0,4,5,4,3,2]=true := by decide +kernel
def node1002 : Tree := .branch 6 3 node1000 node1001
theorem valid1002 : node1002.valid ![1,2,0,4,1,0,0,0] ![5,2,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1000,valid1001⟩
def node1003 : Tree := .branch 4 1 node991 node1002
theorem valid1003 : node1003.valid ![1,2,0,4,0,0,0,0] ![5,2,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid991,valid1002⟩
def node1004 : Tree := .branch 0 1 node988 node1003
theorem valid1004 : node1004.valid ![0,2,0,4,0,0,0,0] ![5,2,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid988,valid1003⟩
def node1005 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r167))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r172)) (.bad r870))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170)) (.bad r171))) (.bad r169)) (.bad r869))) (.bad r168)) (.bad r166)))
theorem valid1005 : node1005.valid ![0,2,0,5,0,0,0,0] ![0,2,0,5,4,3,2,2]=true := by decide +kernel
def node1006 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r151))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r870))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170)) (.bad r171))) (.bad r169)) (.bad r869))) (.bad r168)) (.bad r166)))
theorem valid1006 : node1006.valid ![1,2,0,5,0,0,0,0] ![1,2,0,5,4,3,2,2]=true := by decide +kernel
def node1007 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r147))) (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r164))) (.bad r163)) (.bad r4520))))
theorem valid1007 : node1007.valid ![2,2,0,5,0,0,0,0] ![5,2,0,5,0,3,2,2]=true := by decide +kernel
def node1008 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r870))) (.branch 4 3 (.branch 7 1 .skip (.bad r170)) (.bad r3693))) (.bad r169)) (.bad r869))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 1 (.branch 5 2 .skip (.bad r152)) (.bad r4522))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r172))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r870))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r170)) (.bad r171)) (.bad r3693))) (.bad r169)) (.bad r869)))) (.bad r168)) (.bad r166))
theorem valid1008 : node1008.valid ![2,2,0,5,1,0,0,0] ![5,2,0,5,4,3,2,2]=true := by decide +kernel
def node1009 : Tree := .branch 4 1 node1007 node1008
theorem valid1009 : node1009.valid ![2,2,0,5,0,0,0,0] ![5,2,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1007,valid1008⟩
def node1010 : Tree := .branch 0 2 node1006 node1009
theorem valid1010 : node1010.valid ![1,2,0,5,0,0,0,0] ![5,2,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1006,valid1009⟩
def node1011 : Tree := .branch 0 1 node1005 node1010
theorem valid1011 : node1011.valid ![0,2,0,5,0,0,0,0] ![5,2,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1005,valid1010⟩
def node1012 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r163)) (.bad r176))) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r181))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r873))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r182)) (.bad r178)) (.bad r872))) (.bad r166)) (.bad r179)))
theorem valid1012 : node1012.valid ![0,2,0,6,0,0,0,0] ![0,2,0,6,3,2,2,2]=true := by decide +kernel
def node1013 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r697))) (.branch 5 1 (.branch 4 2 .skip (.bad r189)) (.bad r875))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r187))) (.bad r190)) (.bad r185))) (.branch 5 2 (.branch 3 9 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad r189))) (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r699))) (.branch 4 1 (.branch 7 1 .skip (.bad r193)) (.bad r877))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 10 .skip (.bad r204))) (.branch 3 10 (.branch 5 1 .skip (.bad r200)) (.bad r701))) (.bad r201)) (.bad r700)) (.bad r878))) (.bad r698))) (.bad r876)) (.bad r184)) (.bad r874))
theorem valid1013 : node1013.valid ![0,2,0,7,0,0,0,0] ![0,2,0,11,3,2,2,2]=true := by decide +kernel
def node1014 : Tree := .branch 3 7 node1012 node1013
theorem valid1014 : node1014.valid ![0,2,0,6,0,0,0,0] ![0,2,0,11,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1012,valid1013⟩
def node1015 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r176))) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r181)) (.bad r183)))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r873))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r182)) (.bad r178)) (.bad r872))) (.bad r166)) (.bad r179)))
theorem valid1015 : node1015.valid ![1,2,0,6,0,0,0,0] ![1,2,0,6,3,2,2,2]=true := by decide +kernel
def node1016 : Tree := (.branch 6 2 (.branch 7 2 (.branch 4 3 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r188))) (.branch 5 1 (.branch 4 2 .skip (.bad r189)) (.bad r875))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r187))) (.bad r190)) (.bad r185))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 10 .skip (.branch 7 1 .skip (.bad r202))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r878))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r2703))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r701)) (.bad r195)) (.bad r699)) (.bad r877))) (.bad r698)) (.bad r2702))) (.bad r876)) (.bad r184)) (.bad r874))
theorem valid1016 : node1016.valid ![1,2,0,7,0,0,0,0] ![1,2,0,10,3,2,2,2]=true := by decide +kernel
def node1017 : Tree := .branch 3 7 node1015 node1016
theorem valid1017 : node1017.valid ![1,2,0,6,0,0,0,0] ![1,2,0,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1015,valid1016⟩
def node1018 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r176))) (.bad r175))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r3695))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r872))) (.bad r166)) (.bad r179)) (.bad r3694))) (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r176))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r873))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r3695))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180)) (.bad r872))) (.bad r179)) (.bad r3694))) (.bad r4523)))
theorem valid1018 : node1018.valid ![2,2,0,6,0,0,0,0] ![5,2,0,6,3,2,2,2]=true := by decide +kernel
def node1019 : Tree := (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r697)))) (.branch 4 1 (.branch 5 1 .skip (.bad r875)) (.bad r3697))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r3696))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 9 .skip (.bad r700))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r878))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r2703))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r701)) (.bad r195)) (.bad r699)) (.bad r877))) (.bad r698)) (.bad r2702)))
theorem valid1019 : node1019.valid ![2,2,0,7,0,0,0,0] ![2,2,0,10,2,2,1,1]=true := by decide +kernel
def node1020 : Tree := (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r697)))) (.branch 4 1 (.branch 5 1 .skip (.bad r875)) (.bad r3697))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r190)) (.bad r185)) (.bad r3696))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 9 .skip (.bad r700))) (.branch 3 9 (.branch 7 1 .skip (.bad r185)) (.bad r878))) (.branch 3 9 (.branch 6 1 (.branch 7 1 .skip (.bad r193)) (.bad r194)) (.bad r2703))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 0 4 (.branch 3 10 .skip (.bad r701)) (.bad r5266))) (.bad r195)) (.bad r699)) (.bad r877))) (.bad r698)) (.bad r2702)))
theorem valid1020 : node1020.valid ![3,2,0,7,0,0,0,0] ![5,2,0,10,2,2,1,1]=true := by decide +kernel
def node1021 : Tree := .branch 0 3 node1019 node1020
theorem valid1021 : node1021.valid ![2,2,0,7,0,0,0,0] ![5,2,0,10,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1019,valid1020⟩
def node1022 : Tree := (.bad r876)
theorem valid1022 : node1022.valid ![2,2,0,7,3,0,0,0] ![5,2,0,10,3,2,1,1]=true := by decide +kernel
def node1023 : Tree := .branch 4 3 node1021 node1022
theorem valid1023 : node1023.valid ![2,2,0,7,0,0,0,0] ![5,2,0,10,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1021,valid1022⟩
def node1024 : Tree := (.bad r184)
theorem valid1024 : node1024.valid ![2,2,0,7,0,0,0,2] ![5,2,0,10,3,2,1,2]=true := by decide +kernel
def node1025 : Tree := .branch 7 2 node1023 node1024
theorem valid1025 : node1025.valid ![2,2,0,7,0,0,0,0] ![5,2,0,10,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1023,valid1024⟩
def node1026 : Tree := (.bad r874)
theorem valid1026 : node1026.valid ![2,2,0,7,0,0,2,0] ![5,2,0,10,3,2,2,2]=true := by decide +kernel
def node1027 : Tree := .branch 6 2 node1025 node1026
theorem valid1027 : node1027.valid ![2,2,0,7,0,0,0,0] ![5,2,0,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1025,valid1026⟩
def node1028 : Tree := .branch 3 7 node1018 node1027
theorem valid1028 : node1028.valid ![2,2,0,6,0,0,0,0] ![5,2,0,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1018,valid1027⟩
def node1029 : Tree := .branch 0 2 node1017 node1028
theorem valid1029 : node1029.valid ![1,2,0,6,0,0,0,0] ![5,2,0,10,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1017,valid1028⟩
def node1030 : Tree := (.bad r2653)
theorem valid1030 : node1030.valid ![1,2,0,11,0,0,0,0] ![5,2,0,11,3,2,2,2]=true := by decide +kernel
def node1031 : Tree := .branch 3 11 node1029 node1030
theorem valid1031 : node1031.valid ![1,2,0,6,0,0,0,0] ![5,2,0,11,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1029,valid1030⟩
def node1032 : Tree := .branch 0 1 node1014 node1031
theorem valid1032 : node1032.valid ![0,2,0,6,0,0,0,0] ![5,2,0,11,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1014,valid1031⟩
def node1033 : Tree := (.bad r696)
theorem valid1033 : node1033.valid ![0,2,0,6,4,0,0,0] ![5,2,0,11,4,2,2,2]=true := by decide +kernel
def node1034 : Tree := .branch 4 4 node1032 node1033
theorem valid1034 : node1034.valid ![0,2,0,6,0,0,0,0] ![5,2,0,11,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1032,valid1033⟩
def node1035 : Tree := (.bad r871)
theorem valid1035 : node1035.valid ![0,2,0,6,0,3,0,0] ![5,2,0,11,4,3,2,2]=true := by decide +kernel
def node1036 : Tree := .branch 5 3 node1034 node1035
theorem valid1036 : node1036.valid ![0,2,0,6,0,0,0,0] ![5,2,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1034,valid1035⟩
def node1037 : Tree := .branch 3 6 node1011 node1036
theorem valid1037 : node1037.valid ![0,2,0,5,0,0,0,0] ![5,2,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1011,valid1036⟩
def node1038 : Tree := (.bad r174)
theorem valid1038 : node1038.valid ![0,2,0,5,5,0,0,0] ![5,2,0,11,5,3,2,2]=true := by decide +kernel
def node1039 : Tree := .branch 4 5 node1037 node1038
theorem valid1039 : node1039.valid ![0,2,0,5,0,0,0,0] ![5,2,0,11,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1037,valid1038⟩
def node1040 : Tree := (.bad r165)
theorem valid1040 : node1040.valid ![0,2,0,5,0,4,0,0] ![5,2,0,11,5,4,2,2]=true := by decide +kernel
def node1041 : Tree := .branch 5 4 node1039 node1040
theorem valid1041 : node1041.valid ![0,2,0,5,0,0,0,0] ![5,2,0,11,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1039,valid1040⟩
def node1042 : Tree := (.bad r162)
theorem valid1042 : node1042.valid ![0,2,0,5,0,0,3,0] ![5,2,0,11,5,4,3,2]=true := by decide +kernel
def node1043 : Tree := .branch 6 3 node1041 node1042
theorem valid1043 : node1043.valid ![0,2,0,5,0,0,0,0] ![5,2,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1041,valid1042⟩
def node1044 : Tree := .branch 3 5 node1004 node1043
theorem valid1044 : node1044.valid ![0,2,0,4,0,0,0,0] ![5,2,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1004,valid1043⟩
def node1045 : Tree := (.bad r144)
theorem valid1045 : node1045.valid ![0,2,0,4,0,0,0,3] ![5,2,0,11,5,4,3,3]=true := by decide +kernel
def node1046 : Tree := .branch 7 3 node1044 node1045
theorem valid1046 : node1046.valid ![0,2,0,4,0,0,0,0] ![5,2,0,11,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1044,valid1045⟩
def node1047 : Tree := .branch 3 4 node987 node1046
theorem valid1047 : node1047.valid ![0,2,0,3,0,0,0,0] ![5,2,0,11,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid987,valid1046⟩
def node1048 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r102))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r106)) (.bad r133))) (.bad r132))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r112)) (.bad r136))) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r141))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r1051))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r1050))) (.bad r115)) (.bad r139))) (.bad r111)) (.bad r1049))) (.bad r134)) (.bad r105)))
theorem valid1048 : node1048.valid ![0,3,0,3,0,0,0,0] ![0,3,0,3,5,4,3,3]=true := by decide +kernel
def node1049 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r128))) (.bad r127)) (.bad r4604)))) (.bad r100)) (.bad r126))))
theorem valid1049 : node1049.valid ![1,3,0,3,0,0,0,0] ![5,3,0,3,0,4,3,3]=true := by decide +kernel
def node1050 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r132))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r136))) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r141)) (.bad r143)))) (.branch 4 4 (.branch 5 1 .skip (.bad r140)) (.bad r1051))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r142)) (.bad r138)) (.bad r1050))) (.bad r115)) (.bad r139))) (.bad r111)) (.bad r1049)))
theorem valid1050 : node1050.valid ![1,3,0,3,1,0,0,0] ![1,3,0,3,5,3,3,2]=true := by decide +kernel
def node1051 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r132))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r4607))) (.bad r132))) (.bad r4606)))
theorem valid1051 : node1051.valid ![2,3,0,3,1,0,0,0] ![5,3,0,3,1,3,3,2]=true := by decide +kernel
def node1052 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r112)) (.bad r113)) (.bad r136))) (.bad r135))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r3779))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r1050))) (.bad r115)) (.bad r139)) (.bad r3778))) (.branch 7 2 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1051))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r3779))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r1050))) (.bad r139)) (.bad r3778))) (.bad r4608))) (.bad r111)) (.bad r1049))
theorem valid1052 : node1052.valid ![2,3,0,3,2,0,0,0] ![5,3,0,3,5,3,3,2]=true := by decide +kernel
def node1053 : Tree := .branch 4 2 node1051 node1052
theorem valid1053 : node1053.valid ![2,3,0,3,1,0,0,0] ![5,3,0,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1051,valid1052⟩
def node1054 : Tree := .branch 0 2 node1050 node1053
theorem valid1054 : node1054.valid ![1,3,0,3,1,0,0,0] ![5,3,0,3,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1050,valid1053⟩
def node1055 : Tree := (.bad r134)
theorem valid1055 : node1055.valid ![1,3,0,3,1,4,0,0] ![5,3,0,3,5,4,3,2]=true := by decide +kernel
def node1056 : Tree := .branch 5 4 node1054 node1055
theorem valid1056 : node1056.valid ![1,3,0,3,1,0,0,0] ![5,3,0,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1054,valid1055⟩
def node1057 : Tree := (.bad r105)
theorem valid1057 : node1057.valid ![1,3,0,3,1,0,0,3] ![5,3,0,3,5,4,3,3]=true := by decide +kernel
def node1058 : Tree := .branch 7 3 node1056 node1057
theorem valid1058 : node1058.valid ![1,3,0,3,1,0,0,0] ![5,3,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1056,valid1057⟩
def node1059 : Tree := .branch 4 1 node1049 node1058
theorem valid1059 : node1059.valid ![1,3,0,3,0,0,0,0] ![5,3,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1049,valid1058⟩
def node1060 : Tree := .branch 0 1 node1048 node1059
theorem valid1060 : node1060.valid ![0,3,0,3,0,0,0,0] ![5,3,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1048,valid1059⟩
def node1061 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r1258))) (.bad r127)) (.bad r1257))) (.bad r100)) (.bad r126))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1260))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r1263))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r1050))) (.bad r139)) (.bad r1262))) (.bad r1049)) (.bad r1261))) (.bad r134)) (.bad r105)) (.bad r1259)))
theorem valid1061 : node1061.valid ![0,4,0,3,0,0,0,0] ![0,4,0,3,5,4,3,3]=true := by decide +kernel
def node1062 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r1258))) (.bad r127)) (.bad r1257))) (.bad r100)) (.bad r126))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r98))) (.bad r99)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1258)) (.bad r3896))) (.bad r127)) (.bad r1257))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1258))) (.branch 5 3 (.branch 7 1 .skip (.bad r128)) (.bad r3896))) (.bad r127)) (.bad r1257)))) (.bad r100)) (.bad r126))))
theorem valid1062 : node1062.valid ![1,4,0,3,0,0,0,0] ![5,4,0,3,0,4,3,3]=true := by decide +kernel
def node1063 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r1260))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r1263))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r2833))) (.bad r139)) (.bad r1262))) (.bad r1049)) (.bad r1261)))
theorem valid1063 : node1063.valid ![1,4,0,3,1,0,0,0] ![1,4,0,3,5,3,2,2]=true := by decide +kernel
def node1064 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r3898))) (.bad r132)) (.bad r3897))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3898))) (.branch 7 1 (.branch 5 3 .skip (.bad r133)) (.bad r1260))) (.bad r132)) (.bad r3897))))
theorem valid1064 : node1064.valid ![2,4,0,3,1,0,0,0] ![5,4,0,3,1,3,2,2]=true := by decide +kernel
def node1065 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r3899))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1051))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r1263))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r1050)) (.bad r2833))) (.bad r139)) (.bad r1262))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r3899))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r5581))) (.bad r1051))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r1263))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r1050)) (.bad r2833))) (.bad r139)) (.bad r1262)))) (.bad r1049)) (.bad r1261))
theorem valid1065 : node1065.valid ![2,4,0,3,2,0,0,0] ![5,4,0,3,5,3,2,2]=true := by decide +kernel
def node1066 : Tree := .branch 4 2 node1064 node1065
theorem valid1066 : node1066.valid ![2,4,0,3,1,0,0,0] ![5,4,0,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1064,valid1065⟩
def node1067 : Tree := .branch 0 2 node1063 node1066
theorem valid1067 : node1067.valid ![1,4,0,3,1,0,0,0] ![5,4,0,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1063,valid1066⟩
def node1068 : Tree := (.bad r134)
theorem valid1068 : node1068.valid ![1,4,0,3,1,4,0,0] ![5,4,0,3,5,4,2,2]=true := by decide +kernel
def node1069 : Tree := .branch 5 4 node1067 node1068
theorem valid1069 : node1069.valid ![1,4,0,3,1,0,0,0] ![5,4,0,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1067,valid1068⟩
def node1070 : Tree := (.bad r105)
theorem valid1070 : node1070.valid ![1,4,0,3,1,0,0,3] ![5,4,0,3,5,4,2,3]=true := by decide +kernel
def node1071 : Tree := .branch 7 3 node1069 node1070
theorem valid1071 : node1071.valid ![1,4,0,3,1,0,0,0] ![5,4,0,3,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1069,valid1070⟩
def node1072 : Tree := (.bad r1259)
theorem valid1072 : node1072.valid ![1,4,0,3,1,0,3,0] ![5,4,0,3,5,4,3,3]=true := by decide +kernel
def node1073 : Tree := .branch 6 3 node1071 node1072
theorem valid1073 : node1073.valid ![1,4,0,3,1,0,0,0] ![5,4,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1071,valid1072⟩
def node1074 : Tree := .branch 4 1 node1062 node1073
theorem valid1074 : node1074.valid ![1,4,0,3,0,0,0,0] ![5,4,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1062,valid1073⟩
def node1075 : Tree := .branch 0 1 node1061 node1074
theorem valid1075 : node1075.valid ![0,4,0,3,0,0,0,0] ![5,4,0,3,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1061,valid1074⟩
def node1076 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1258)) (.bad r1475))) (.bad r127)) (.bad r1257))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r1477))) (.bad r132)) (.bad r1476))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r139)) (.bad r1050)) (.bad r1263))) (.bad r1262))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r136)) (.bad r140))) (.bad r1051)) (.bad r1478))) (.bad r1049)) (.bad r1261))) (.bad r134)) (.bad r1259)))
theorem valid1076 : node1076.valid ![0,5,0,3,0,0,0,0] ![0,5,0,3,4,4,3,2]=true := by decide +kernel
def node1077 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1258))) (.branch 5 3 (.branch 7 1 .skip (.bad r128)) (.bad r1475))) (.bad r127)) (.bad r1257))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r1260)) (.bad r1477))) (.bad r1476))) (.branch 7 2 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1679))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1050))) (.branch 5 1 (.branch 6 1 .skip (.bad r1263)) (.bad r1681))) (.bad r139)) (.bad r1262))) (.branch 4 3 (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r1478)) (.bad r1680))) (.bad r1261))) (.bad r1678)) (.bad r134)) (.bad r1259)))
theorem valid1077 : node1077.valid ![0,6,0,3,0,0,0,0] ![0,6,0,3,4,4,3,2]=true := by decide +kernel
def node1078 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1896))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r128))) (.branch 6 1 (.branch 7 1 .skip (.bad r1258)) (.bad r1475))) (.bad r127)) (.bad r1257)))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1677)) (.bad r2084)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1257)) (.bad r1475)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2481))) (.bad r2303))) (.bad r2301))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1258)) (.bad r2302))) (.bad r1896))) (.bad r2085))))
theorem valid1078 : node1078.valid ![0,7,0,3,0,0,0,0] ![0,10,0,3,0,3,2,2]=true := by decide +kernel
def node1079 : Tree := (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1476)) (.bad r1899)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r1260))) (.bad r1477))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1262)) (.bad r1681)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1901)) (.bad r1680))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1263)) (.bad r1478)) (.bad r1679))) (.bad r1900))) (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2305))) (.branch 6 2 (.branch 1 10 .skip (.bad r2482)) (.bad r1476))) (.bad r1899))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2304))) (.branch 1 9 (.branch 6 1 .skip (.bad r1260)) (.bad r2306))) (.bad r131)) (.bad r1477))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 9 .skip (.bad r2307))) (.branch 4 3 (.branch 1 10 .skip (.bad r2484)) (.bad r1680))) (.branch 4 3 (.branch 7 1 .skip (.bad r1478)) (.bad r2087))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1901)) (.bad r1679)) (.bad r2088))) (.bad r1900)) (.bad r2086)))) (.bad r1678))
theorem valid1079 : node1079.valid ![0,7,0,3,1,0,0,0] ![0,10,0,3,4,3,2,1]=true := by decide +kernel

end
end Profile61

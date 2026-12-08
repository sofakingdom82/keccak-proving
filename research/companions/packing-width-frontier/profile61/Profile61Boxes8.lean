import Profile61Boxes7
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows23
import Profile61Rows28
import Profile61Rows29
import Profile61Rows4
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node720 : Tree := .branch 7 3 node718 node719
theorem valid720 : node720.valid ![0,1,0,2,1,0,0,0] ![5,1,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid718,valid719⟩
def node721 : Tree := .branch 4 1 node701 node720
theorem valid721 : node721.valid ![0,1,0,2,0,0,0,0] ![5,1,0,2,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid701,valid720⟩
def node722 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r127))) (.bad r100)) (.bad r126)))
theorem valid722 : node722.valid ![0,1,0,3,0,0,0,0] ![0,1,0,3,0,4,3,3]=true := by decide +kernel
def node723 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.bad r127))) (.bad r100)) (.bad r126))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 0 5 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67)))) (.bad r98))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 4 .skip (.bad r104)) (.bad r128))) (.bad r127))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r102)) (.bad r104)))) (.branch 6 1 (.branch 5 4 .skip (.bad r103)) (.bad r128))) (.bad r127)))) (.bad r100)) (.bad r126))))
theorem valid723 : node723.valid ![1,1,0,3,0,0,0,0] ![5,1,0,3,0,4,3,3]=true := by decide +kernel
def node724 : Tree := .branch 0 1 node722 node723
theorem valid724 : node724.valid ![0,1,0,3,0,0,0,0] ![5,1,0,3,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid722,valid723⟩
def node725 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r113)) (.bad r136))) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r138))) (.branch 5 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r121)) (.bad r142))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r143))) (.bad r141))) (.bad r117)) (.bad r115)) (.bad r139))) (.bad r111)))
theorem valid725 : node725.valid ![0,1,0,3,1,0,0,0] ![0,1,0,3,6,3,3,2]=true := by decide +kernel
def node726 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r130))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r106)) (.bad r108))) (.bad r133))) (.bad r132))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r107))) (.bad r109))) (.bad r106)) (.bad r132)))))
theorem valid726 : node726.valid ![1,1,0,3,1,0,0,0] ![5,1,0,3,1,3,3,2]=true := by decide +kernel
def node727 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r140))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r142))) (.branch 4 5 (.branch 6 1 .skip (.bad r120)) (.bad r143))) (.bad r141))) (.bad r117)) (.bad r115)) (.bad r139)))
theorem valid727 : node727.valid ![1,1,0,3,2,0,0,0] ![1,1,0,3,6,3,2,2]=true := by decide +kernel
def node728 : Tree := (.branch 4 3 (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r136)) (.bad r137))) (.bad r112)) (.bad r135))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r110)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 5 2 (.branch 7 1 .skip (.bad r113)) (.bad r137))) (.bad r112)) (.bad r135)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r116))) (.bad r140))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r142))) (.branch 4 5 (.branch 7 1 .skip (.bad r119)) (.bad r143))) (.bad r141))) (.branch 4 6 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r141)) (.bad r143)))) (.branch 5 1 (.branch 4 5 .skip (.bad r121)) (.bad r140))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r116)) (.bad r120))) (.bad r142)) (.bad r138))) (.bad r4428))) (.bad r117)) (.bad r115)) (.bad r139)))
theorem valid728 : node728.valid ![2,1,0,3,2,0,0,0] ![5,1,0,3,6,3,2,2]=true := by decide +kernel
def node729 : Tree := .branch 0 2 node727 node728
theorem valid729 : node729.valid ![1,1,0,3,2,0,0,0] ![5,1,0,3,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid727,valid728⟩
def node730 : Tree := (.bad r111)
theorem valid730 : node730.valid ![1,1,0,3,2,0,3,0] ![5,1,0,3,6,3,3,2]=true := by decide +kernel
def node731 : Tree := .branch 6 3 node729 node730
theorem valid731 : node731.valid ![1,1,0,3,2,0,0,0] ![5,1,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid729,valid730⟩
def node732 : Tree := .branch 4 2 node726 node731
theorem valid732 : node732.valid ![1,1,0,3,1,0,0,0] ![5,1,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid726,valid731⟩
def node733 : Tree := .branch 0 1 node725 node732
theorem valid733 : node733.valid ![0,1,0,3,1,0,0,0] ![5,1,0,3,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid725,valid732⟩
def node734 : Tree := (.bad r134)
theorem valid734 : node734.valid ![0,1,0,3,1,4,0,0] ![5,1,0,3,6,4,3,2]=true := by decide +kernel
def node735 : Tree := .branch 5 4 node733 node734
theorem valid735 : node735.valid ![0,1,0,3,1,0,0,0] ![5,1,0,3,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid733,valid734⟩
def node736 : Tree := (.bad r105)
theorem valid736 : node736.valid ![0,1,0,3,1,0,0,3] ![5,1,0,3,6,4,3,3]=true := by decide +kernel
def node737 : Tree := .branch 7 3 node735 node736
theorem valid737 : node737.valid ![0,1,0,3,1,0,0,0] ![5,1,0,3,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid735,valid736⟩
def node738 : Tree := .branch 4 1 node724 node737
theorem valid738 : node738.valid ![0,1,0,3,0,0,0,0] ![5,1,0,3,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid724,valid737⟩
def node739 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r128)) (.bad r147))) (.bad r146))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r137)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r158)) (.bad r159))) (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153))) (.bad r134)) (.bad r149)))
theorem valid739 : node739.valid ![0,1,0,4,0,0,0,0] ![0,1,0,4,5,4,3,2]=true := by decide +kernel
def node740 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r147)) (.bad r148))) (.bad r127)) (.bad r146))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r103))) (.branch 5 3 (.branch 7 1 .skip (.bad r128)) (.bad r148))) (.bad r127)) (.bad r146)))) (.bad r126))))
theorem valid740 : node740.valid ![1,1,0,4,0,0,0,0] ![5,1,0,4,0,4,3,2]=true := by decide +kernel
def node741 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 .skip (.bad r150)) (.bad r152))) (.bad r151))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 7 1 (.branch 5 2 .skip (.bad r137)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r158)) (.bad r159))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.bad r155)) (.bad r153)))
theorem valid741 : node741.valid ![1,1,0,4,1,0,0,0] ![1,1,0,4,5,3,2,2]=true := by decide +kernel
def node742 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r133))) (.bad r152))) (.bad r132)) (.bad r151))))
theorem valid742 : node742.valid ![2,1,0,4,1,0,0,0] ![5,1,0,4,1,3,2,2]=true := by decide +kernel
def node743 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r156))) (.bad r139)) (.bad r157))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r158))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r159))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r156)) (.bad r4429))) (.bad r139)) (.bad r157)))) (.bad r155)) (.bad r153))
theorem valid743 : node743.valid ![2,1,0,4,2,0,0,0] ![5,1,0,4,5,3,2,2]=true := by decide +kernel
def node744 : Tree := .branch 4 2 node742 node743
theorem valid744 : node744.valid ![2,1,0,4,1,0,0,0] ![5,1,0,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid742,valid743⟩
def node745 : Tree := .branch 0 2 node741 node744
theorem valid745 : node745.valid ![1,1,0,4,1,0,0,0] ![5,1,0,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid741,valid744⟩
def node746 : Tree := (.bad r134)
theorem valid746 : node746.valid ![1,1,0,4,1,4,0,0] ![5,1,0,4,5,4,2,2]=true := by decide +kernel
def node747 : Tree := .branch 5 4 node745 node746
theorem valid747 : node747.valid ![1,1,0,4,1,0,0,0] ![5,1,0,4,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid745,valid746⟩
def node748 : Tree := (.bad r149)
theorem valid748 : node748.valid ![1,1,0,4,1,0,3,0] ![5,1,0,4,5,4,3,2]=true := by decide +kernel
def node749 : Tree := .branch 6 3 node747 node748
theorem valid749 : node749.valid ![1,1,0,4,1,0,0,0] ![5,1,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid747,valid748⟩
def node750 : Tree := .branch 4 1 node740 node749
theorem valid750 : node750.valid ![1,1,0,4,0,0,0,0] ![5,1,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid740,valid749⟩
def node751 : Tree := .branch 0 1 node739 node750
theorem valid751 : node751.valid ![0,1,0,4,0,0,0,0] ![5,1,0,4,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid739,valid750⟩
def node752 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r164))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r173))) (.branch 4 3 (.branch 5 1 .skip (.bad r170)) (.bad r172))) (.branch 5 1 (.branch 7 1 .skip (.bad r154)) (.bad r171))) (.bad r169))) (.bad r168)) (.bad r166)))
theorem valid752 : node752.valid ![0,1,0,5,0,0,0,0] ![0,1,0,5,4,3,2,2]=true := by decide +kernel
def node753 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r148)) (.bad r164))) (.bad r163))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.bad r167))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r157))) (.branch 4 3 (.branch 5 1 .skip (.bad r170)) (.bad r172))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r171))) (.bad r169))) (.bad r168)) (.bad r166)))
theorem valid753 : node753.valid ![1,1,0,5,0,0,0,0] ![1,1,0,5,4,3,2,2]=true := by decide +kernel
def node754 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r164))) (.bad r163))))
theorem valid754 : node754.valid ![2,1,0,5,0,0,0,0] ![5,1,0,5,0,3,2,2]=true := by decide +kernel
def node755 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r167))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r173)))) (.branch 4 3 (.branch 5 1 .skip (.bad r170)) (.bad r172))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r171))) (.bad r169))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r167)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r172))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r4431))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r173)) (.bad r170)) (.bad r171))) (.bad r169)) (.bad r4430)))) (.bad r168)) (.bad r166))
theorem valid755 : node755.valid ![2,1,0,5,1,0,0,0] ![5,1,0,5,4,3,2,2]=true := by decide +kernel
def node756 : Tree := .branch 4 1 node754 node755
theorem valid756 : node756.valid ![2,1,0,5,0,0,0,0] ![5,1,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid754,valid755⟩
def node757 : Tree := .branch 0 2 node753 node756
theorem valid757 : node757.valid ![1,1,0,5,0,0,0,0] ![5,1,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid753,valid756⟩
def node758 : Tree := .branch 0 1 node752 node757
theorem valid758 : node758.valid ![0,1,0,5,0,0,0,0] ![5,1,0,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid752,valid757⟩
def node759 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r161))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 (.branch 4 3 .skip (.bad r183)) (.bad r180))) (.branch 7 1 (.branch 4 3 (.branch 5 2 .skip (.bad r167)) (.bad r182)) (.bad r178))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid759 : node759.valid ![0,1,0,6,0,0,0,0] ![0,1,0,6,3,3,2,2]=true := by decide +kernel
def node760 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 8 (.branch 4 1 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r175))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r190))) (.branch 4 2 (.branch 6 1 .skip (.bad r187)) (.bad r697))) (.bad r179)) (.bad r188))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 9 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r195)) (.bad r699))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.bad r196)) (.bad r193)) (.bad r194))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 3 11 .skip (.branch 6 1 .skip (.bad r203))) (.branch 3 10 (.branch 6 1 .skip (.bad r194)) (.bad r204))) (.branch 3 10 (.branch 6 1 .skip (.bad r199)) (.bad r701))) (.bad r201)) (.bad r700))) (.bad r197)) (.bad r192)) (.bad r698))) (.bad r186)) (.bad r184))
theorem valid760 : node760.valid ![0,1,0,7,0,0,0,0] ![0,1,0,11,3,3,2,2]=true := by decide +kernel
def node761 : Tree := .branch 3 7 node759 node760
theorem valid761 : node761.valid ![0,1,0,6,0,0,0,0] ![0,1,0,11,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid759,valid760⟩
def node762 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r183))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r180))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r182)) (.bad r178))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid762 : node762.valid ![1,1,0,6,0,0,0,0] ![1,1,0,6,3,3,2,2]=true := by decide +kernel
def node763 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 8 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r190))) (.branch 4 2 (.branch 7 1 .skip (.bad r180)) (.bad r697))) (.bad r179)) (.bad r188))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.branch 4 1 .skip (.bad r701))) (.branch 3 9 (.branch 4 1 .skip (.bad r195)) (.bad r700))) (.branch 4 1 (.branch 7 1 (.branch 3 10 .skip (.bad r203)) (.bad r185)) (.bad r699))) (.branch 6 1 (.branch 7 1 (.branch 3 10 (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r196)) (.bad r200))) (.bad r204)) (.bad r193)) (.bad r194))) (.bad r197)) (.bad r192)) (.bad r698))) (.bad r186)) (.bad r184))
theorem valid763 : node763.valid ![1,1,0,7,0,0,0,0] ![1,1,0,10,3,3,2,2]=true := by decide +kernel
def node764 : Tree := .branch 3 7 node762 node763
theorem valid764 : node764.valid ![1,1,0,6,0,0,0,0] ![1,1,0,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid762,valid763⟩
def node765 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r181))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r180))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r182)) (.bad r178))) (.bad r168)) (.bad r166)) (.bad r179)))
theorem valid765 : node765.valid ![2,1,0,6,0,0,0,0] ![2,1,0,6,3,3,2,2]=true := by decide +kernel
def node766 : Tree := (.branch 5 3 (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r176))) (.bad r175))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r176))) (.bad r175))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r164))) (.branch 6 1 (.branch 7 1 .skip (.bad r176)) (.bad r177))) (.bad r163)) (.bad r175))))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r181)) (.bad r183)))) (.branch 4 2 (.branch 5 1 .skip (.bad r180)) (.bad r4434))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r182)) (.bad r178)) (.bad r4433))) (.bad r166)) (.bad r179))) (.bad r4432))
theorem valid766 : node766.valid ![3,1,0,6,0,0,0,0] ![5,1,0,6,3,3,2,2]=true := by decide +kernel
def node767 : Tree := .branch 0 3 node765 node766
theorem valid767 : node767.valid ![2,1,0,6,0,0,0,0] ![5,1,0,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid765,valid766⟩
def node768 : Tree := (.branch 3 8 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r179)) (.bad r187)) (.bad r190))) (.bad r188))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r176)) (.bad r180))) (.bad r189)) (.bad r185))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 9 .skip (.bad r201))) (.branch 3 9 (.branch 4 1 .skip (.bad r195)) (.bad r700))) (.branch 3 9 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r699)) (.bad r3623))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r204)) (.bad r193)) (.bad r194)) (.bad r3622))) (.bad r192)) (.bad r698)))
theorem valid768 : node768.valid ![2,1,0,7,0,0,0,0] ![2,1,0,10,2,2,2,1]=true := by decide +kernel
def node769 : Tree := (.branch 6 2 (.branch 3 8 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r188)) (.bad r697)))) (.branch 5 1 (.branch 4 2 .skip (.bad r189)) (.bad r4436))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r187))) (.bad r190)) (.bad r185))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 4 1 .skip (.branch 3 10 (.branch 4 2 .skip (.bad r201)) (.bad r701)))) (.branch 3 9 (.branch 4 1 .skip (.bad r195)) (.bad r700))) (.branch 3 9 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r699)) (.bad r3623))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 10 .skip (.bad r204)) (.bad r193)) (.bad r194)) (.bad r3622))) (.bad r698))) (.bad r4435))
theorem valid769 : node769.valid ![3,1,0,7,0,0,0,0] ![5,1,0,10,2,2,2,1]=true := by decide +kernel
def node770 : Tree := .branch 0 3 node768 node769
theorem valid770 : node770.valid ![2,1,0,7,0,0,0,0] ![5,1,0,10,2,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid768,valid769⟩
def node771 : Tree := (.bad r186)
theorem valid771 : node771.valid ![2,1,0,7,0,3,0,0] ![5,1,0,10,2,3,2,1]=true := by decide +kernel
def node772 : Tree := .branch 5 3 node770 node771
theorem valid772 : node772.valid ![2,1,0,7,0,0,0,0] ![5,1,0,10,2,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid770,valid771⟩
def node773 : Tree := (.bad r3621)
theorem valid773 : node773.valid ![2,1,0,7,3,0,0,0] ![5,1,0,10,3,3,2,1]=true := by decide +kernel
def node774 : Tree := .branch 4 3 node772 node773
theorem valid774 : node774.valid ![2,1,0,7,0,0,0,0] ![5,1,0,10,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid772,valid773⟩
def node775 : Tree := (.bad r184)
theorem valid775 : node775.valid ![2,1,0,7,0,0,0,2] ![5,1,0,10,3,3,2,2]=true := by decide +kernel
def node776 : Tree := .branch 7 2 node774 node775
theorem valid776 : node776.valid ![2,1,0,7,0,0,0,0] ![5,1,0,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid774,valid775⟩
def node777 : Tree := .branch 3 7 node767 node776
theorem valid777 : node777.valid ![2,1,0,6,0,0,0,0] ![5,1,0,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid767,valid776⟩
def node778 : Tree := .branch 0 2 node764 node777
theorem valid778 : node778.valid ![1,1,0,6,0,0,0,0] ![5,1,0,10,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid764,valid777⟩
def node779 : Tree := (.bad r2653)
theorem valid779 : node779.valid ![1,1,0,11,0,0,0,0] ![5,1,0,11,3,3,2,2]=true := by decide +kernel
def node780 : Tree := .branch 3 11 node778 node779
theorem valid780 : node780.valid ![1,1,0,6,0,0,0,0] ![5,1,0,11,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid778,valid779⟩
def node781 : Tree := .branch 0 1 node761 node780
theorem valid781 : node781.valid ![0,1,0,6,0,0,0,0] ![5,1,0,11,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid761,valid780⟩
def node782 : Tree := (.bad r696)
theorem valid782 : node782.valid ![0,1,0,6,4,0,0,0] ![5,1,0,11,4,3,2,2]=true := by decide +kernel
def node783 : Tree := .branch 4 4 node781 node782
theorem valid783 : node783.valid ![0,1,0,6,0,0,0,0] ![5,1,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid781,valid782⟩
def node784 : Tree := .branch 3 6 node758 node783
theorem valid784 : node784.valid ![0,1,0,5,0,0,0,0] ![5,1,0,11,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid758,valid783⟩
def node785 : Tree := (.bad r174)
theorem valid785 : node785.valid ![0,1,0,5,5,0,0,0] ![5,1,0,11,5,3,2,2]=true := by decide +kernel
def node786 : Tree := .branch 4 5 node784 node785
theorem valid786 : node786.valid ![0,1,0,5,0,0,0,0] ![5,1,0,11,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid784,valid785⟩
def node787 : Tree := (.bad r165)
theorem valid787 : node787.valid ![0,1,0,5,0,4,0,0] ![5,1,0,11,5,4,2,2]=true := by decide +kernel
def node788 : Tree := .branch 5 4 node786 node787
theorem valid788 : node788.valid ![0,1,0,5,0,0,0,0] ![5,1,0,11,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid786,valid787⟩
def node789 : Tree := (.bad r162)
theorem valid789 : node789.valid ![0,1,0,5,0,0,3,0] ![5,1,0,11,5,4,3,2]=true := by decide +kernel
def node790 : Tree := .branch 6 3 node788 node789
theorem valid790 : node790.valid ![0,1,0,5,0,0,0,0] ![5,1,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid788,valid789⟩
def node791 : Tree := .branch 3 5 node751 node790
theorem valid791 : node791.valid ![0,1,0,4,0,0,0,0] ![5,1,0,11,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid751,valid790⟩
def node792 : Tree := (.bad r160)
theorem valid792 : node792.valid ![0,1,0,4,6,0,0,0] ![5,1,0,11,6,4,3,2]=true := by decide +kernel
def node793 : Tree := .branch 4 6 node791 node792
theorem valid793 : node793.valid ![0,1,0,4,0,0,0,0] ![5,1,0,11,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid791,valid792⟩
def node794 : Tree := (.bad r144)
theorem valid794 : node794.valid ![0,1,0,4,0,0,0,3] ![5,1,0,11,6,4,3,3]=true := by decide +kernel
def node795 : Tree := .branch 7 3 node793 node794
theorem valid795 : node795.valid ![0,1,0,4,0,0,0,0] ![5,1,0,11,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid793,valid794⟩
def node796 : Tree := .branch 3 4 node738 node795
theorem valid796 : node796.valid ![0,1,0,3,0,0,0,0] ![5,1,0,11,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid738,valid795⟩
def node797 : Tree := (.bad r129)
theorem valid797 : node797.valid ![0,1,0,3,0,5,0,0] ![5,1,0,11,6,5,3,3]=true := by decide +kernel
def node798 : Tree := .branch 5 5 node796 node797
theorem valid798 : node798.valid ![0,1,0,3,0,0,0,0] ![5,1,0,11,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid796,valid797⟩
def node799 : Tree := (.bad r124)
theorem valid799 : node799.valid ![0,1,0,3,0,0,4,0] ![5,1,0,11,6,5,4,3]=true := by decide +kernel
def node800 : Tree := .branch 6 4 node798 node799
theorem valid800 : node800.valid ![0,1,0,3,0,0,0,0] ![5,1,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid798,valid799⟩
def node801 : Tree := .branch 3 3 node721 node800
theorem valid801 : node801.valid ![0,1,0,2,0,0,0,0] ![5,1,0,11,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid721,valid800⟩
def node802 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 .skip (.bad r72)) (.bad r103))) (.bad r102))) (.bad r70))) (.bad r68)) (.bad r100)))
theorem valid802 : node802.valid ![0,2,0,2,0,0,0,0] ![0,2,0,2,0,5,4,3]=true := by decide +kernel
def node803 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r98))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r103)) (.bad r104))) (.bad r71)) (.bad r102))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 4 (.branch 7 1 .skip (.bad r72)) (.bad r104))) (.bad r71)) (.bad r102)))) (.bad r70)))) (.bad r68)) (.bad r100)))
theorem valid803 : node803.valid ![1,2,0,2,0,0,0,0] ![5,2,0,2,0,5,4,3]=true := by decide +kernel
def node804 : Tree := .branch 0 1 node802 node803
theorem valid804 : node804.valid ![0,2,0,2,0,0,0,0] ![5,2,0,2,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid802,valid803⟩
def node805 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r113))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r122))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 .skip (.bad r91)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115))) (.bad r114)) (.bad r111)))
theorem valid805 : node805.valid ![0,2,0,2,1,0,0,0] ![0,2,0,2,6,4,3,2]=true := by decide +kernel
def node806 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r74))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r107)) (.bad r109))) (.bad r108))) (.bad r106))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r109))) (.bad r78)) (.bad r108)))) (.bad r106))))
theorem valid806 : node806.valid ![1,2,0,2,1,0,0,0] ![5,2,0,2,1,4,3,2]=true := by decide +kernel
def node807 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r113))) (.bad r112))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r116))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r120))) (.bad r118))) (.bad r117)) (.bad r115)))
theorem valid807 : node807.valid ![1,2,0,2,2,0,0,0] ![1,2,0,2,6,3,2,2]=true := by decide +kernel
def node808 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r110))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r113))) (.bad r112))))
theorem valid808 : node808.valid ![2,2,0,2,2,0,0,0] ![5,2,0,2,2,3,2,2]=true := by decide +kernel
def node809 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r116))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r122)))) (.branch 4 5 (.branch 5 1 .skip (.bad r119)) (.bad r121))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r120))) (.bad r118))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r116)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r121))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r4512))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r122)) (.bad r119)) (.bad r120))) (.bad r118)) (.bad r4511)))) (.bad r117)) (.bad r115))
theorem valid809 : node809.valid ![2,2,0,2,3,0,0,0] ![5,2,0,2,6,3,2,2]=true := by decide +kernel

end
end Profile61

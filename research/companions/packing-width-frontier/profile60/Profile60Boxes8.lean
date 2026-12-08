import Profile60Boxes7
import Profile60Rows0
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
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
def node720 : Tree := (.bad r27)
theorem valid720 : node720.valid ![0,2,1,1,1,0,4] ![5,2,1,1,6,5,4]=true := by decide +kernel
def node721 : Tree := .branch 6 4 node719 node720
theorem valid721 : node721.valid ![0,2,1,1,1,0,0] ![5,2,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid719,valid720⟩
def node722 : Tree := .branch 4 1 node714 node721
theorem valid722 : node722.valid ![0,2,1,1,0,0,0] ![5,2,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid714,valid721⟩
def node723 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 4 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r102))) (.bad r1))))
theorem valid723 : node723.valid ![0,3,1,1,0,0,0] ![5,3,1,1,0,5,4]=true := by decide +kernel
def node724 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r11))) (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r582))) (.bad r34)) (.bad r581))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid724 : node724.valid ![0,3,1,1,1,0,0] ![0,3,1,1,6,4,3]=true := by decide +kernel
def node725 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.bad r8)) (.bad r103))) (.bad r28)))) (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r32))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 6 1 (.branch 4 6 .skip (.branch 5 1 .skip (.bad r37))) (.bad r582))) (.bad r34)) (.bad r581))) (.bad r105))) (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r582)) (.bad r2156))) (.bad r34)) (.bad r581))) (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r582))) (.branch 4 5 (.branch 6 1 .skip (.bad r106)) (.bad r2156))) (.bad r34)) (.bad r581)))) (.bad r105)))) (.bad r31)) (.bad r104)))
theorem valid725 : node725.valid ![1,3,1,1,1,0,0] ![5,3,1,1,6,4,3]=true := by decide +kernel
def node726 : Tree := .branch 0 1 node724 node725
theorem valid726 : node726.valid ![0,3,1,1,1,0,0] ![5,3,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid724,valid725⟩
def node727 : Tree := (.bad r29)
theorem valid727 : node727.valid ![0,3,1,1,1,5,0] ![5,3,1,1,6,5,3]=true := by decide +kernel
def node728 : Tree := .branch 5 5 node726 node727
theorem valid728 : node728.valid ![0,3,1,1,1,0,0] ![5,3,1,1,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid726,valid727⟩
def node729 : Tree := (.bad r27)
theorem valid729 : node729.valid ![0,3,1,1,1,0,4] ![5,3,1,1,6,5,4]=true := by decide +kernel
def node730 : Tree := .branch 6 4 node728 node729
theorem valid730 : node730.valid ![0,3,1,1,1,0,0] ![5,3,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid728,valid729⟩
def node731 : Tree := .branch 4 1 node723 node730
theorem valid731 : node731.valid ![0,3,1,1,0,0,0] ![5,3,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid723,valid730⟩
def node732 : Tree := (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.bad r1)) (.bad r25))) (.bad r26))) (.bad r102))))
theorem valid732 : node732.valid ![0,4,1,1,0,0,0] ![5,4,1,1,0,4,4]=true := by decide +kernel
def node733 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r582)) (.bad r705))) (.bad r34)) (.bad r581))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid733 : node733.valid ![0,4,1,1,1,0,0] ![0,4,1,1,6,4,3]=true := by decide +kernel
def node734 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r103))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r30)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r32)) (.bad r33)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r34)) (.bad r106)) (.bad r582))) (.bad r581))) (.bad r105))) (.bad r31)) (.bad r104)))
theorem valid734 : node734.valid ![1,4,1,1,1,0,0] ![1,4,1,1,5,4,3]=true := by decide +kernel
def node735 : Tree := (.branch 5 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r703)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2225))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r581))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106))) (.bad r582))) (.bad r105)) (.bad r2226))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r704))) (.bad r2225))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r581)) (.bad r705)))) (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r106)) (.bad r3206))) (.bad r582))) (.bad r105)) (.bad r2226)))) (.bad r104))) (.bad r2224))
theorem valid735 : node735.valid ![2,4,1,1,1,0,0] ![5,4,1,1,5,4,3]=true := by decide +kernel
def node736 : Tree := .branch 0 2 node734 node735
theorem valid736 : node736.valid ![1,4,1,1,1,0,0] ![5,4,1,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid734,valid735⟩
def node737 : Tree := (.bad r1599)
theorem valid737 : node737.valid ![1,4,1,1,6,0,0] ![5,4,1,1,6,4,3]=true := by decide +kernel
def node738 : Tree := .branch 4 6 node736 node737
theorem valid738 : node738.valid ![1,4,1,1,1,0,0] ![5,4,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid736,valid737⟩
def node739 : Tree := .branch 0 1 node733 node738
theorem valid739 : node739.valid ![0,4,1,1,1,0,0] ![5,4,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid733,valid738⟩
def node740 : Tree := (.bad r27)
theorem valid740 : node740.valid ![0,4,1,1,1,0,4] ![5,4,1,1,6,4,4]=true := by decide +kernel
def node741 : Tree := .branch 6 4 node739 node740
theorem valid741 : node741.valid ![0,4,1,1,1,0,0] ![5,4,1,1,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid739,valid740⟩
def node742 : Tree := .branch 4 1 node732 node741
theorem valid742 : node742.valid ![0,4,1,1,0,0,0] ![5,4,1,1,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid732,valid741⟩
def node743 : Tree := (.branch 5 1 .skip (.branch 1 6 (.branch 6 2 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 3 .skip (.bad r25))) (.bad r26))) (.branch 6 3 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r102)))) (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r1055))) (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 5 4 .skip (.branch 1 9 .skip (.bad r1290))) (.bad r1055))) (.bad r1140))))) (.bad r933))))
theorem valid743 : node743.valid ![0,5,1,1,0,0,0] ![0,10,1,1,0,4,3]=true := by decide +kernel
def node744 : Tree := (.branch 1 6 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 0 2 (.branch 5 2 .skip (.bad r25)) (.bad r2294))) (.bad r26))) (.bad r102)))) (.branch 0 2 (.branch 1 7 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.bad r1739))) (.branch 5 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1395))) (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 4 .skip (.bad r1290))) (.bad r1055))) (.bad r1739))) (.bad r933)))) (.branch 1 10 (.branch 5 1 (.branch 6 3 .skip (.branch 1 8 .skip (.branch 0 4 (.branch 1 9 .skip (.bad r2459)) .skip))) (.branch 6 3 (.branch 0 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 1 7 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r102))) (.branch 6 1 (.branch 5 4 .skip (.branch 1 8 .skip (.bad r1879))) (.bad r1055)))) (.bad r1739))) (.branch 1 9 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1055)) (.bad r3450))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r102)) (.bad r2813)) (.bad r3451)))) (.bad r1739))) .skip)) (.bad r933))) .skip)))
theorem valid744 : node744.valid ![1,5,1,1,0,0,0] ![5,10,1,1,0,4,3]=true := by decide +kernel
def node745 : Tree := .branch 0 1 node743 node744
theorem valid745 : node745.valid ![0,5,1,1,0,0,0] ![5,10,1,1,0,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid743,valid744⟩
def node746 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r823))) (.branch 6 2 (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r33))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r582))) (.branch 4 5 (.branch 6 1 .skip (.bad r106)) (.bad r705))) (.bad r581))) (.bad r105)) (.bad r824))) (.bad r104)))
theorem valid746 : node746.valid ![0,5,1,1,1,0,0] ![0,5,1,1,6,3,3]=true := by decide +kernel
def node747 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r703)))) (.branch 6 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r704))) (.bad r823))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r705))) (.bad r935))) (.bad r824)) (.bad r934))) (.bad r104)))
theorem valid747 : node747.valid ![0,6,1,1,1,0,0] ![0,6,1,1,5,3,3]=true := by decide +kernel
def node748 : Tree := (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r703))) (.bad r1056))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1291))) (.branch 1 9 (.branch 6 1 .skip (.bad r703)) (.bad r1292)))) (.bad r1056))) (.bad r1141)))
theorem valid748 : node748.valid ![0,7,1,1,1,0,0] ![0,10,1,1,1,3,3]=true := by decide +kernel
def node749 : Tree := (.branch 5 3 (.branch 6 3 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r582))) (.branch 6 1 (.branch 4 5 .skip (.bad r705)) (.bad r1035))) (.bad r824)) (.bad r934))) (.branch 4 5 (.branch 1 9 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1035))) (.branch 5 1 (.branch 6 1 .skip (.bad r935)) (.bad r1161))) (.bad r824)) (.bad r934))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r1161)))) (.branch 5 1 (.branch 4 4 .skip (.bad r935)) (.bad r1294))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1397))) (.branch 4 3 (.branch 6 1 .skip (.bad r1294)) (.bad r1398))) (.bad r1396))) (.bad r1293))) (.bad r1162))) (.bad r104)) (.bad r1034))
theorem valid749 : node749.valid ![0,7,1,1,2,0,0] ![0,10,1,1,5,3,3]=true := by decide +kernel
def node750 : Tree := .branch 4 2 node748 node749
theorem valid750 : node750.valid ![0,7,1,1,1,0,0] ![0,10,1,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid748,valid749⟩
def node751 : Tree := .branch 1 7 node747 node750
theorem valid751 : node751.valid ![0,6,1,1,1,0,0] ![0,10,1,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid747,valid750⟩
def node752 : Tree := (.bad r913)
theorem valid752 : node752.valid ![0,6,1,1,6,0,0] ![0,10,1,1,6,3,3]=true := by decide +kernel
def node753 : Tree := .branch 4 6 node751 node752
theorem valid753 : node753.valid ![0,6,1,1,1,0,0] ![0,10,1,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid751,valid752⟩
def node754 : Tree := .branch 1 6 node746 node753
theorem valid754 : node754.valid ![0,5,1,1,1,0,0] ![0,10,1,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid746,valid753⟩
def node755 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r823))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r581)) (.bad r705)))) (.branch 5 1 (.branch 4 5 .skip (.bad r582)) (.bad r1652))) (.bad r824))) (.bad r104)) (.bad r1651)))
theorem valid755 : node755.valid ![1,5,1,1,1,0,0] ![1,5,1,1,5,3,3]=true := by decide +kernel
def node756 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r703)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r704))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r581)) (.bad r705)))) (.branch 5 1 (.branch 4 5 .skip (.bad r582)) (.bad r1652))) (.bad r824))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r581)) (.bad r3330))) (.bad r705))) (.branch 5 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r582)) (.bad r3331))) (.bad r1652))) (.bad r824)))) (.bad r104)) (.bad r1651)))
theorem valid756 : node756.valid ![2,5,1,1,1,0,0] ![5,5,1,1,5,3,3]=true := by decide +kernel
def node757 : Tree := .branch 0 2 node755 node756
theorem valid757 : node757.valid ![1,5,1,1,1,0,0] ![5,5,1,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid755,valid756⟩
def node758 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r703)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r705))) (.bad r935))) (.bad r824)) (.bad r934))) (.bad r1651)))
theorem valid758 : node758.valid ![1,6,1,1,1,0,0] ![1,6,1,1,5,3,2]=true := by decide +kernel
def node759 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r703))) (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1292))) (.bad r1880)))) (.bad r1056))) (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r935))) (.branch 4 4 (.branch 6 1 .skip (.bad r1035)) (.bad r1808))) (.bad r824)) (.bad r934))) (.branch 6 2 (.branch 4 5 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1396))) (.branch 5 2 (.branch 1 10 .skip (.bad r1398)) (.bad r934))) (.bad r1161))) (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1294))) (.branch 1 9 (.branch 5 1 .skip (.bad r1035)) (.bad r1935))) (.bad r823)) (.bad r935))) (.bad r1162)) (.bad r1881))) (.bad r1034)))
theorem valid759 : node759.valid ![1,7,1,1,1,0,0] ![1,10,1,1,5,3,2]=true := by decide +kernel
def node760 : Tree := .branch 1 7 node758 node759
theorem valid760 : node760.valid ![1,6,1,1,1,0,0] ![1,10,1,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid758,valid759⟩
def node761 : Tree := (.branch 0 3 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r703)))) (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r1880))) (.branch 1 8 (.branch 6 1 .skip (.bad r703)) (.bad r2410)))) (.bad r1056)))) (.branch 1 9 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r103)) (.bad r703)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r2410))) (.bad r2814))) (.bad r1056))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3453))) (.bad r3452)) .skip))) .skip))
theorem valid761 : node761.valid ![2,6,1,1,1,0,0] ![5,9,1,1,1,3,2]=true := by decide +kernel
def node762 : Tree := (.branch 1 7 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r582))) (.branch 6 1 (.branch 4 5 .skip (.bad r705)) (.bad r1652))) (.bad r824)) (.bad r934))) (.branch 4 5 (.branch 1 8 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r704)) (.bad r823)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1035))) (.branch 5 1 (.branch 6 1 .skip (.bad r935)) (.bad r1808))) (.bad r824)) (.bad r934))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r934)) (.bad r1161)))) (.branch 5 1 (.branch 4 4 .skip (.bad r935)) (.bad r2411))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1935))) (.branch 4 3 (.branch 6 1 .skip (.bad r1294)) (.bad r2460))) (.bad r1934))) (.bad r1881))) (.bad r2365)))
theorem valid762 : node762.valid ![2,6,1,1,2,0,0] ![2,9,1,1,5,2,2]=true := by decide +kernel
def node763 : Tree := (.branch 1 9 (.branch 4 3 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1881))) (.branch 6 2 (.branch 1 8 .skip (.bad r2411)) (.bad r704))) (.bad r823))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 0 5 (.branch 5 2 .skip (.bad r823)) (.bad r4051))) (.bad r3454))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2365)) (.bad r3455))) (.branch 4 4 (.branch 1 8 .skip (.bad r2871)) (.bad r935))) (.branch 4 4 (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1652)) (.bad r2753))) (.bad r824)) (.bad r934))) .skip)
theorem valid763 : node763.valid ![3,6,1,1,2,0,0] ![5,9,1,1,5,2,2]=true := by decide +kernel
def node764 : Tree := .branch 0 3 node762 node763
theorem valid764 : node764.valid ![2,6,1,1,2,0,0] ![5,9,1,1,5,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid762,valid763⟩
def node765 : Tree := (.bad r1651)
theorem valid765 : node765.valid ![2,6,1,1,2,3,0] ![5,9,1,1,5,3,2]=true := by decide +kernel
def node766 : Tree := .branch 5 3 node764 node765
theorem valid766 : node766.valid ![2,6,1,1,2,0,0] ![5,9,1,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid764,valid765⟩
def node767 : Tree := .branch 4 2 node761 node766
theorem valid767 : node767.valid ![2,6,1,1,1,0,0] ![5,9,1,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid761,valid766⟩
def node768 : Tree := .skip
theorem valid768 : node768.valid ![2,10,1,1,1,0,0] ![5,10,1,1,5,3,2]=true := by decide +kernel
def node769 : Tree := .branch 1 10 node767 node768
theorem valid769 : node769.valid ![2,6,1,1,1,0,0] ![5,10,1,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid767,valid768⟩
def node770 : Tree := .branch 0 2 node760 node769
theorem valid770 : node770.valid ![1,6,1,1,1,0,0] ![5,10,1,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid760,valid769⟩
def node771 : Tree := (.bad r1740)
theorem valid771 : node771.valid ![1,6,1,1,1,0,3] ![5,10,1,1,5,3,3]=true := by decide +kernel
def node772 : Tree := .branch 6 3 node770 node771
theorem valid772 : node772.valid ![1,6,1,1,1,0,0] ![5,10,1,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid770,valid771⟩
def node773 : Tree := .branch 1 6 node757 node772
theorem valid773 : node773.valid ![1,5,1,1,1,0,0] ![5,10,1,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid757,valid772⟩
def node774 : Tree := (.bad r1599)
theorem valid774 : node774.valid ![1,5,1,1,6,0,0] ![5,10,1,1,6,3,3]=true := by decide +kernel
def node775 : Tree := .branch 4 6 node773 node774
theorem valid775 : node775.valid ![1,5,1,1,1,0,0] ![5,10,1,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid773,valid774⟩
def node776 : Tree := .branch 0 1 node754 node775
theorem valid776 : node776.valid ![0,5,1,1,1,0,0] ![5,10,1,1,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid754,valid775⟩
def node777 : Tree := (.bad r822)
theorem valid777 : node777.valid ![0,5,1,1,1,4,0] ![5,10,1,1,6,4,3]=true := by decide +kernel
def node778 : Tree := .branch 5 4 node776 node777
theorem valid778 : node778.valid ![0,5,1,1,1,0,0] ![5,10,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid776,valid777⟩
def node779 : Tree := .branch 4 1 node745 node778
theorem valid779 : node779.valid ![0,5,1,1,0,0,0] ![5,10,1,1,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid745,valid778⟩
def node780 : Tree := (.bad r821)
theorem valid780 : node780.valid ![0,5,1,1,0,0,4] ![5,10,1,1,6,4,4]=true := by decide +kernel
def node781 : Tree := .branch 6 4 node779 node780
theorem valid781 : node781.valid ![0,5,1,1,0,0,0] ![5,10,1,1,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid779,valid780⟩
def node782 : Tree := .branch 1 5 node742 node781
theorem valid782 : node782.valid ![0,4,1,1,0,0,0] ![5,10,1,1,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid742,valid781⟩
def node783 : Tree := (.bad r702)
theorem valid783 : node783.valid ![0,4,1,1,0,5,0] ![5,10,1,1,6,5,4]=true := by decide +kernel
def node784 : Tree := .branch 5 5 node782 node783
theorem valid784 : node784.valid ![0,4,1,1,0,0,0] ![5,10,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid782,valid783⟩
def node785 : Tree := .branch 1 4 node731 node784
theorem valid785 : node785.valid ![0,3,1,1,0,0,0] ![5,10,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid731,valid784⟩
def node786 : Tree := .branch 1 3 node722 node785
theorem valid786 : node786.valid ![0,2,1,1,0,0,0] ![5,10,1,1,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid722,valid785⟩
def node787 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 .skip (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 4 4 (.branch 6 1 .skip (.bad r33)) (.bad r47))) (.bad r112))) (.bad r111))) (.bad r43))) (.bad r109)))
theorem valid787 : node787.valid ![0,2,1,2,0,0,0] ![0,2,1,2,5,4,3]=true := by decide +kernel
def node788 : Tree := (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26))) (.bad r39))))
theorem valid788 : node788.valid ![1,2,1,2,0,0,0] ![5,2,1,2,0,4,3]=true := by decide +kernel
def node789 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r41))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 5 (.branch 5 3 (.branch 6 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r45)) (.bad r112))) (.bad r111))) (.bad r43))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r41))) (.bad r42)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r110))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r47))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r33)) (.bad r46))) (.bad r48))) (.bad r45)) (.bad r111))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r110)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r47)) (.bad r112)))) (.branch 5 1 (.branch 4 5 .skip (.bad r48)) (.bad r2583))) (.bad r111))) (.bad r2582))) (.bad r43)))) (.bad r109))
theorem valid789 : node789.valid ![1,2,1,2,1,0,0] ![5,2,1,2,5,4,3]=true := by decide +kernel
def node790 : Tree := .branch 4 1 node788 node789
theorem valid790 : node790.valid ![1,2,1,2,0,0,0] ![5,2,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid788,valid789⟩
def node791 : Tree := .branch 0 1 node787 node790
theorem valid791 : node791.valid ![0,2,1,2,0,0,0] ![5,2,1,2,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid787,valid790⟩
def node792 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r39))) (.bad r51))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r44))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r116)) (.bad r470))) (.bad r56)) (.bad r115))) (.bad r55))) (.bad r53)) (.bad r52)))
theorem valid792 : node792.valid ![0,2,1,3,0,0,0] ![0,2,1,3,5,4,3]=true := by decide +kernel
def node793 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r50)) (.bad r51))) (.bad r113))))
theorem valid793 : node793.valid ![1,2,1,3,0,0,0] ![5,2,1,3,0,4,3]=true := by decide +kernel
def node794 : Tree := (.branch 6 3 (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r116)) (.bad r470))) (.bad r56)) (.bad r115))) (.bad r55))) (.branch 4 5 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r41)) (.bad r42)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r44)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r56)) (.bad r57)) (.bad r116))) (.bad r115))) (.bad r55))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 0 5 .skip (.branch 5 1 .skip (.branch 6 2 .skip (.bad r114)))) (.bad r2585))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r115)) (.bad r470)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r54)) (.bad r57))) (.bad r116))) (.bad r55)) (.bad r2586)))) (.bad r2103))) (.bad r53)) (.bad r52))
theorem valid794 : node794.valid ![1,2,1,3,1,0,0] ![5,2,1,3,5,4,3]=true := by decide +kernel
def node795 : Tree := .branch 4 1 node793 node794
theorem valid795 : node795.valid ![1,2,1,3,0,0,0] ![5,2,1,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid793,valid794⟩
def node796 : Tree := .branch 0 1 node792 node795
theorem valid796 : node796.valid ![0,2,1,3,0,0,0] ![5,2,1,3,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid792,valid795⟩
def node797 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r51))) (.branch 5 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r63))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r472))) (.bad r64)) (.bad r471))) (.bad r118)))
theorem valid797 : node797.valid ![0,2,1,4,0,0,0] ![0,2,1,4,4,3,2]=true := by decide +kernel
def node798 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r62))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r67))) (.bad r472))) (.bad r64)) (.bad r471))) (.bad r118))) (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r60)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r472)) (.bad r2104))) (.bad r64)) (.bad r471))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r62)) (.bad r63)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r472))) (.branch 4 3 (.branch 6 1 .skip (.bad r119)) (.bad r2104))) (.bad r64)) (.bad r471)))) (.bad r118))))
theorem valid798 : node798.valid ![1,2,1,4,0,0,0] ![5,2,1,4,4,3,2]=true := by decide +kernel
def node799 : Tree := .branch 0 1 node797 node798
theorem valid799 : node799.valid ![0,2,1,4,0,0,0] ![5,2,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid797,valid798⟩
def node800 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r72))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r474))) (.bad r122))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 5 1 .skip (.branch 4 2 (.branch 6 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r366))) (.branch 5 2 (.branch 3 8 (.branch 4 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r368)) (.bad r477))) (.branch 6 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 .skip (.branch 3 9 .skip (.bad r131))) (.branch 3 9 (.branch 5 1 .skip (.bad r128)) (.bad r369))) (.bad r129)) (.bad r478))) (.bad r367))) (.bad r476)) (.bad r475)))
theorem valid800 : node800.valid ![0,2,1,5,0,0,0] ![0,2,1,10,3,2,2]=true := by decide +kernel
def node801 : Tree := (.branch 3 6 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r121))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r72)) (.bad r123)))) (.branch 5 1 (.branch 4 3 .skip (.bad r73)) (.bad r474))) (.bad r122))) (.branch 6 2 (.branch 4 3 (.branch 3 7 (.branch 6 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r124))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r75)) (.bad r78))) (.bad r125))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r1517))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r369)) (.bad r368)) (.bad r477))) (.bad r367)) (.bad r1516))) (.bad r476)) (.bad r475)))
theorem valid801 : node801.valid ![1,2,1,5,0,0,0] ![1,2,1,9,3,2,2]=true := by decide +kernel
def node802 : Tree := (.branch 0 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r69))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r123))) (.bad r2106))) (.bad r122)) (.bad r2105))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r69)) (.bad r121)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2106))) (.branch 6 1 (.branch 4 3 .skip (.bad r123)) (.bad r474))) (.bad r122)) (.bad r2105))))
theorem valid802 : node802.valid ![2,2,1,5,0,0,0] ![5,2,1,5,3,2,2]=true := by decide +kernel
def node803 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r366)))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r2107))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 9 .skip (.branch 6 1 .skip (.bad r130))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r1517))) (.branch 5 1 (.branch 6 1 (.branch 3 9 .skip (.bad r369)) (.bad r368)) (.bad r477))) (.bad r367)) (.bad r1516))) (.branch 3 7 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r124)) (.bad r366)))) (.branch 5 1 (.branch 4 2 .skip (.bad r125)) (.bad r2107))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 8 .skip (.bad r478))) (.branch 3 8 (.branch 6 1 .skip (.bad r126)) (.bad r1517))) (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 0 4 (.branch 3 9 .skip (.bad r369)) (.bad r3008))) (.bad r368)) (.bad r477))) (.bad r367)) (.bad r1516)))) (.bad r476)) (.bad r475))
theorem valid803 : node803.valid ![2,2,1,6,0,0,0] ![5,2,1,9,3,2,2]=true := by decide +kernel
def node804 : Tree := .branch 3 6 node802 node803
theorem valid804 : node804.valid ![2,2,1,5,0,0,0] ![5,2,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid802,valid803⟩
def node805 : Tree := .branch 0 2 node801 node804
theorem valid805 : node805.valid ![1,2,1,5,0,0,0] ![5,2,1,9,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid801,valid804⟩
def node806 : Tree := (.bad r1485)
theorem valid806 : node806.valid ![1,2,1,10,0,0,0] ![5,2,1,10,3,2,2]=true := by decide +kernel
def node807 : Tree := .branch 3 10 node805 node806
theorem valid807 : node807.valid ![1,2,1,5,0,0,0] ![5,2,1,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid805,valid806⟩
def node808 : Tree := .branch 0 1 node800 node807
theorem valid808 : node808.valid ![0,2,1,5,0,0,0] ![5,2,1,10,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid800,valid807⟩
def node809 : Tree := (.bad r365)
theorem valid809 : node809.valid ![0,2,1,5,4,0,0] ![5,2,1,10,4,2,2]=true := by decide +kernel

end
end Profile60

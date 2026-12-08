import Profile61Boxes52
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows13
import Profile61Rows14
import Profile61Rows16
import Profile61Rows17
import Profile61Rows18
import Profile61Rows19
import Profile61Rows2
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows23
import Profile61Rows24
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows3
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
import Profile61Rows34
import Profile61Rows35
import Profile61Rows36
import Profile61Rows37
import Profile61Rows38
import Profile61Rows4
import Profile61Rows5
import Profile61Rows6
import Profile61Rows7
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node4770 : Tree := (.branch 0 3 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r750))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r2724))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r752)) (.bad r962)) (.bad r2723))) (.bad r961)) (.bad r1171))) (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448)) (.bad r5504))) (.bad r750))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r5507))) (.bad r2724))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r962)) (.bad r2723)) (.bad r4649))) (.bad r961)) (.bad r1171))))
theorem valid4770 : node4770.valid ![2,3,4,3,0,0,0,0] ![5,3,4,3,3,2,2,1]=true := by decide +kernel
def node4771 : Tree := .branch 0 2 node4769 node4770
theorem valid4771 : node4771.valid ![1,3,4,3,0,0,0,0] ![5,3,4,3,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4769,valid4770⟩
def node4772 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r1149)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2726)) (.bad r1174))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r755)) (.bad r963)) (.bad r1173))) (.branch 5 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r757))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r1151))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756)) (.bad r965))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 7 .skip (.branch 5 1 (.branch 3 8 .skip (.row 20)) (.bad r941))) (.branch 3 7 (.branch 5 1 .skip (.bad r469)) (.bad r758))) (.bad r940)) (.bad r1152)) (.bad r966))) (.bad r1150)))
theorem valid4772 : node4772.valid ![1,3,4,4,0,0,0,0] ![1,3,4,8,2,2,1,1]=true := by decide +kernel
def node4773 : Tree := (.branch 3 5 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r754)) (.bad r1149)))) (.branch 4 1 (.branch 5 1 .skip (.bad r2726)) (.bad r1174))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r755)) (.bad r963)) (.bad r1173))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 6 .skip (.bad r1152))) (.branch 3 6 (.branch 7 1 .skip (.bad r462)) (.bad r966))) (.branch 3 6 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756)) (.bad r3836))) (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r757)) (.bad r1151)) (.bad r965)) (.bad r3837))) (.bad r1150)) (.bad r3835)))
theorem valid4773 : node4773.valid ![2,3,4,4,0,0,0,0] ![2,3,4,7,2,2,1,1]=true := by decide +kernel
def node4774 : Tree := (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r1174))) (.branch 4 1 (.branch 7 1 .skip (.bad r963)) (.bad r4651))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r1149)) (.bad r5508))) (.bad r2726)) (.bad r1173))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 0 4 .skip (.bad r5331))) (.branch 0 4 (.branch 3 6 .skip (.bad r966)) (.bad r5510))) (.branch 0 4 (.branch 3 6 (.branch 6 1 .skip (.bad r756)) (.bad r3836)) (.bad r5511))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r1151)) (.bad r965)) (.bad r3837))) (.bad r3835)) (.bad r4652))) (.bad r4650))
theorem valid4774 : node4774.valid ![3,3,4,4,0,0,0,0] ![5,3,4,7,2,2,1,1]=true := by decide +kernel
def node4775 : Tree := .branch 0 3 node4773 node4774
theorem valid4775 : node4775.valid ![2,3,4,4,0,0,0,0] ![5,3,4,7,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4773,valid4774⟩
def node4776 : Tree := (.bad r3742)
theorem valid4776 : node4776.valid ![2,3,4,8,0,0,0,0] ![5,3,4,8,2,2,1,1]=true := by decide +kernel
def node4777 : Tree := .branch 3 8 node4775 node4776
theorem valid4777 : node4777.valid ![2,3,4,4,0,0,0,0] ![5,3,4,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4775,valid4776⟩
def node4778 : Tree := .branch 0 2 node4772 node4777
theorem valid4778 : node4778.valid ![1,3,4,4,0,0,0,0] ![5,3,4,8,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4772,valid4777⟩
def node4779 : Tree := (.bad r964)
theorem valid4779 : node4779.valid ![1,3,4,4,3,0,0,0] ![5,3,4,8,3,2,1,1]=true := by decide +kernel
def node4780 : Tree := .branch 4 3 node4778 node4779
theorem valid4780 : node4780.valid ![1,3,4,4,0,0,0,0] ![5,3,4,8,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4778,valid4779⟩
def node4781 : Tree := (.bad r2725)
theorem valid4781 : node4781.valid ![1,3,4,4,0,0,2,0] ![5,3,4,8,3,2,2,1]=true := by decide +kernel
def node4782 : Tree := .branch 6 2 node4780 node4781
theorem valid4782 : node4782.valid ![1,3,4,4,0,0,0,0] ![5,3,4,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4780,valid4781⟩
def node4783 : Tree := .branch 3 4 node4771 node4782
theorem valid4783 : node4783.valid ![1,3,4,3,0,0,0,0] ![5,3,4,8,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4771,valid4782⟩
def node4784 : Tree := (.bad r2722)
theorem valid4784 : node4784.valid ![1,3,4,3,0,3,0,0] ![5,3,4,8,3,3,2,1]=true := by decide +kernel
def node4785 : Tree := .branch 5 3 node4783 node4784
theorem valid4785 : node4785.valid ![1,3,4,3,0,0,0,0] ![5,3,4,8,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4783,valid4784⟩
def node4786 : Tree := (.bad r2803)
theorem valid4786 : node4786.valid ![1,3,4,3,0,0,0,2] ![5,3,4,8,3,3,2,2]=true := by decide +kernel
def node4787 : Tree := .branch 7 2 node4785 node4786
theorem valid4787 : node4787.valid ![1,3,4,3,0,0,0,0] ![5,3,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4785,valid4786⟩
def node4788 : Tree := .branch 0 1 node4768 node4787
theorem valid4788 : node4788.valid ![0,3,4,3,0,0,0,0] ![5,3,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4768,valid4787⟩
def node4789 : Tree := (.bad r1147)
theorem valid4789 : node4789.valid ![0,3,4,3,4,0,0,0] ![5,3,4,8,4,3,2,2]=true := by decide +kernel
def node4790 : Tree := .branch 4 4 node4788 node4789
theorem valid4790 : node4790.valid ![0,3,4,3,0,0,0,0] ![5,3,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4788,valid4789⟩
def node4791 : Tree := .branch 3 3 node4765 node4790
theorem valid4791 : node4791.valid ![0,3,4,2,0,0,0,0] ![5,3,4,8,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4765,valid4790⟩
def node4792 : Tree := (.bad r744)
theorem valid4792 : node4792.valid ![0,3,4,2,0,4,0,0] ![5,3,4,8,4,4,2,2]=true := by decide +kernel
def node4793 : Tree := .branch 5 4 node4791 node4792
theorem valid4793 : node4793.valid ![0,3,4,2,0,0,0,0] ![5,3,4,8,4,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4791,valid4792⟩
def node4794 : Tree := (.bad r1167)
theorem valid4794 : node4794.valid ![0,3,4,2,0,0,3,0] ![5,3,4,8,4,4,3,2]=true := by decide +kernel
def node4795 : Tree := .branch 6 3 node4793 node4794
theorem valid4795 : node4795.valid ![0,3,4,2,0,0,0,0] ![5,3,4,8,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4793,valid4794⟩
def node4796 : Tree := .branch 3 2 node4752 node4795
theorem valid4796 : node4796.valid ![0,3,4,1,0,0,0,0] ![5,3,4,8,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4752,valid4795⟩
def node4797 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r949))) (.branch 5 3 (.branch 7 1 .skip (.bad r430)) (.bad r1162))) (.bad r368)) (.bad r948))) (.bad r429))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r951)) (.bad r1164))) (.bad r1163))) (.branch 7 2 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1376))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r742))) (.branch 5 1 (.branch 6 1 .skip (.bad r954)) (.bad r1358))) (.bad r435)) (.bad r953))) (.branch 4 3 (.branch 6 1 (.branch 5 2 .skip (.bad r373)) (.bad r1165)) (.bad r1377))) (.bad r952))) (.bad r1375)) (.bad r433)) (.bad r950)))
theorem valid4797 : node4797.valid ![0,4,4,1,0,0,0,0] ![0,4,4,1,4,4,3,2]=true := by decide +kernel
def node4798 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2883))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r949))) (.bad r429)) (.bad r2884))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r951)) (.bad r1164))) (.bad r1163))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r953)) (.bad r1358)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2799)) (.bad r1377))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r954)) (.bad r1165)) (.bad r1376))) (.bad r952)) (.bad r2798))) (.bad r950)) (.bad r1375)))
theorem valid4798 : node4798.valid ![1,4,4,1,0,0,0,0] ![1,4,4,1,4,3,3,2]=true := by decide +kernel
def node4799 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2883))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r949))) (.bad r429)) (.bad r2884))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 6 3 .skip (.bad r5709))) (.bad r2883))) (.bad r1374))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 5 3 (.branch 6 1 .skip (.branch 0 4 (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430)) (.bad r5710))) (.bad r949))) (.bad r429)) (.bad r2884))))
theorem valid4799 : node4799.valid ![2,4,4,1,0,0,0,0] ![5,4,4,1,0,3,3,2]=true := by decide +kernel
def node4800 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r951))) (.branch 6 1 (.branch 7 1 .skip (.bad r1164)) (.bad r2797))) (.bad r432)) (.bad r1163))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r953)) (.bad r1358)))) (.branch 4 3 (.branch 5 1 .skip (.bad r2799)) (.bad r1377))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r954)) (.bad r1165)) (.bad r1376))) (.bad r952)) (.bad r2798)))
theorem valid4800 : node4800.valid ![2,4,4,1,1,0,0,0] ![2,4,4,1,4,2,2,2]=true := by decide +kernel
def node4801 : Tree := (.branch 4 2 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r951))) (.branch 6 1 (.branch 7 1 .skip (.bad r1164)) (.bad r2797))) (.bad r432)) (.bad r1163))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r2797)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1164)) (.bad r5714))) (.branch 6 2 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2797))) (.bad r6919))) (.bad r6918))) (.bad r5713))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r1165)) (.bad r4728))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1358)) (.bad r5715))) (.bad r2799)) (.bad r1376))) (.bad r952)) (.bad r2798)) (.bad r4727)))
theorem valid4801 : node4801.valid ![3,4,4,1,1,0,0,0] ![5,4,4,1,4,2,2,2]=true := by decide +kernel
def node4802 : Tree := .branch 0 3 node4800 node4801
theorem valid4802 : node4802.valid ![2,4,4,1,1,0,0,0] ![5,4,4,1,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4800,valid4801⟩
def node4803 : Tree := (.bad r950)
theorem valid4803 : node4803.valid ![2,4,4,1,1,0,3,0] ![5,4,4,1,4,2,3,2]=true := by decide +kernel
def node4804 : Tree := .branch 6 3 node4802 node4803
theorem valid4804 : node4804.valid ![2,4,4,1,1,0,0,0] ![5,4,4,1,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4802,valid4803⟩
def node4805 : Tree := (.bad r1375)
theorem valid4805 : node4805.valid ![2,4,4,1,1,3,0,0] ![5,4,4,1,4,3,3,2]=true := by decide +kernel
def node4806 : Tree := .branch 5 3 node4804 node4805
theorem valid4806 : node4806.valid ![2,4,4,1,1,0,0,0] ![5,4,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4804,valid4805⟩
def node4807 : Tree := .branch 4 1 node4799 node4806
theorem valid4807 : node4807.valid ![2,4,4,1,0,0,0,0] ![5,4,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4799,valid4806⟩
def node4808 : Tree := .branch 0 2 node4798 node4807
theorem valid4808 : node4808.valid ![1,4,4,1,0,0,0,0] ![5,4,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4798,valid4807⟩
def node4809 : Tree := (.bad r2796)
theorem valid4809 : node4809.valid ![1,4,4,1,0,4,0,0] ![5,4,4,1,4,4,3,2]=true := by decide +kernel
def node4810 : Tree := .branch 5 4 node4808 node4809
theorem valid4810 : node4810.valid ![1,4,4,1,0,0,0,0] ![5,4,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4808,valid4809⟩
def node4811 : Tree := .branch 0 1 node4797 node4810
theorem valid4811 : node4811.valid ![0,4,4,1,0,0,0,0] ![5,4,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4797,valid4810⟩
def node4812 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r224))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r430))) (.branch 6 1 (.branch 7 1 .skip (.bad r949)) (.bad r1162))) (.bad r368)) (.bad r948)))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r951))) (.bad r1164))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r953)) (.bad r1358)))) (.branch 4 3 (.branch 5 1 .skip (.bad r1564)) (.bad r1377))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r954)) (.bad r1165)) (.bad r1376))) (.bad r1563))) (.bad r1375)) (.bad r1578)))
theorem valid4812 : node4812.valid ![0,5,4,1,0,0,0,0] ![0,5,4,1,4,3,2,2]=true := by decide +kernel
def node4813 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 6 1 (.branch 5 3 .skip (.bad r949)) (.bad r1577))) (.bad r1757))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r951))) (.bad r1164))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r1165)) (.bad r1776))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1564)) (.bad r1376)) (.bad r1777))) (.bad r1563)) (.bad r1775))) (.bad r1375)) (.bad r1578)))
theorem valid4813 : node4813.valid ![0,6,4,1,0,0,0,0] ![0,6,4,1,4,3,2,2]=true := by decide +kernel
def node4814 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1993))) (.branch 5 2 (.branch 7 1 .skip (.bad r1577)) (.bad r1994))) (.bad r1757)) (.bad r1992))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1775)) (.bad r1777)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1377)) (.bad r1997))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1562)) (.bad r1376))) (.bad r1776)) (.bad r1995))) (.bad r1375)) (.bad r1578)) (.bad r1996)))
theorem valid4814 : node4814.valid ![0,7,4,1,0,0,0,0] ![0,7,4,1,3,3,2,2]=true := by decide +kernel
def node4815 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1993)) (.bad r1994))) (.bad r1757)) (.bad r1992))) (.branch 7 2 (.branch 1 10 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1992)) (.bad r1994)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1993)) (.bad r2414))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r2578))) (.branch 5 1 (.branch 7 1 .skip (.bad r2414)) (.bad r2579))) (.bad r2577))) (.bad r2413))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 4 3 .skip (.bad r2416))) (.bad r2202))) (.branch 4 2 (.branch 7 1 .skip (.bad r1995)) (.bad r2203))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 9 (.branch 4 3 .skip (.bad r1777)) (.bad r2415))) (.bad r1997)) (.bad r2200))) (.bad r1578)) (.bad r1996)) (.bad r2201))) (.bad r2199))
theorem valid4815 : node4815.valid ![0,8,4,1,0,0,0,0] ![0,10,4,1,3,3,2,2]=true := by decide +kernel
def node4816 : Tree := .branch 1 8 node4814 node4815
theorem valid4816 : node4816.valid ![0,7,4,1,0,0,0,0] ![0,10,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4814,valid4815⟩
def node4817 : Tree := (.bad r1998)
theorem valid4817 : node4817.valid ![0,7,4,1,4,0,0,0] ![0,10,4,1,4,3,2,2]=true := by decide +kernel
def node4818 : Tree := .branch 4 4 node4816 node4817
theorem valid4818 : node4818.valid ![0,7,4,1,0,0,0,0] ![0,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4816,valid4817⟩
def node4819 : Tree := .branch 1 7 node4813 node4818
theorem valid4819 : node4819.valid ![0,6,4,1,0,0,0,0] ![0,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4813,valid4818⟩
def node4820 : Tree := .branch 1 6 node4812 node4819
theorem valid4820 : node4820.valid ![0,5,4,1,0,0,0,0] ![0,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4812,valid4819⟩
def node4821 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1374))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 6 1 (.branch 5 3 .skip (.bad r949)) (.bad r1577))) (.bad r2884))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r951))) (.bad r1164))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r1165)) (.bad r2982))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1358)) (.bad r1564)) (.bad r1376))) (.bad r1563)) (.bad r2981))) (.bad r1375)) (.bad r1578)))
theorem valid4821 : node4821.valid ![1,5,4,1,0,0,0,0] ![1,5,4,1,4,3,2,2]=true := by decide +kernel
def node4822 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r2883)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 6 1 (.branch 5 3 .skip (.bad r949)) (.bad r1577))) (.bad r2884))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r2883)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r4809))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r1162)) (.bad r5924))) (.bad r1577))) (.bad r2884)) (.bad r4808))))
theorem valid4822 : node4822.valid ![2,5,4,1,0,0,0,0] ![5,5,4,1,0,3,2,2]=true := by decide +kernel
def node4823 : Tree := (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r951))) (.bad r1164))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1377))) (.branch 4 3 (.branch 7 1 .skip (.bad r1165)) (.bad r2982))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1564)) (.bad r1376)) (.bad r4050))) (.bad r1563)) (.bad r2981)))
theorem valid4823 : node4823.valid ![2,5,4,1,1,0,0,0] ![2,5,4,1,4,2,2,1]=true := by decide +kernel
def node4824 : Tree := (.branch 4 4 (.branch 7 1 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1376))) (.branch 5 1 (.branch 6 1 .skip (.bad r2982)) (.bad r4050))) (.bad r1563)) (.bad r2981))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2981)) (.bad r4050)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2982)) (.bad r5928))) (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2981)) (.bad r4050)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2982)) (.bad r5928)))) (.bad r5926))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r1164)) (.bad r1564)) (.bad r5927))) (.bad r1377)) (.bad r4810))) (.bad r4811))
theorem valid4824 : node4824.valid ![3,5,4,1,1,0,0,0] ![5,5,4,1,4,2,2,1]=true := by decide +kernel
def node4825 : Tree := .branch 0 3 node4823 node4824
theorem valid4825 : node4825.valid ![2,5,4,1,1,0,0,0] ![5,5,4,1,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4823,valid4824⟩
def node4826 : Tree := (.bad r1375)
theorem valid4826 : node4826.valid ![2,5,4,1,1,3,0,0] ![5,5,4,1,4,3,2,1]=true := by decide +kernel
def node4827 : Tree := .branch 5 3 node4825 node4826
theorem valid4827 : node4827.valid ![2,5,4,1,1,0,0,0] ![5,5,4,1,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4825,valid4826⟩
def node4828 : Tree := (.bad r1578)
theorem valid4828 : node4828.valid ![2,5,4,1,1,0,0,2] ![5,5,4,1,4,3,2,2]=true := by decide +kernel
def node4829 : Tree := .branch 7 2 node4827 node4828
theorem valid4829 : node4829.valid ![2,5,4,1,1,0,0,0] ![5,5,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4827,valid4828⟩
def node4830 : Tree := .branch 4 1 node4822 node4829
theorem valid4830 : node4830.valid ![2,5,4,1,0,0,0,0] ![5,5,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4822,valid4829⟩
def node4831 : Tree := .branch 0 2 node4821 node4830
theorem valid4831 : node4831.valid ![1,5,4,1,0,0,0,0] ![5,5,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4821,valid4830⟩
def node4832 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r949))) (.branch 7 1 (.branch 5 3 .skip (.bad r1162)) (.bad r1577))) (.bad r1757)) (.bad r3128))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1163)) (.bad r1562)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1376))) (.branch 5 1 (.branch 6 1 .skip (.bad r1776)) (.bad r1777))) (.bad r1563)) (.bad r1775))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1164)) (.bad r1564))) (.bad r1377)) (.bad r3130))) (.bad r1375)) (.bad r1578)))
theorem valid4832 : node4832.valid ![1,6,4,1,0,0,0,0] ![1,6,4,1,3,3,2,2]=true := by decide +kernel
def node4833 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1993)) (.bad r1994))) (.bad r1757)) (.bad r1992))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1775)) (.bad r1777)))) (.branch 4 2 (.branch 5 1 .skip (.bad r1997)) (.bad r3258))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r1776)) (.bad r1995)) (.bad r3257))) (.bad r1578)) (.bad r1996)))
theorem valid4833 : node4833.valid ![1,7,4,1,0,0,0,0] ![1,7,4,1,3,2,2,2]=true := by decide +kernel
def node4834 : Tree := (.branch 7 2 (.branch 4 1 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2577))) (.branch 6 2 (.branch 1 10 .skip (.bad r2579)) (.bad r1992))) (.bad r1994))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2414))) (.branch 1 9 (.branch 6 1 .skip (.bad r1577)) (.bad r3459))) (.bad r1756)) (.bad r1993))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r2416))) (.branch 4 2 (.branch 1 10 .skip (.bad r2580)) (.bad r2202))) (.branch 4 2 (.branch 7 1 .skip (.bad r1995)) (.bad r2203))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r1997)) (.bad r2200)) (.bad r3372))) (.bad r1996)) (.bad r2201))) (.bad r3371))
theorem valid4834 : node4834.valid ![1,8,4,1,0,0,0,0] ![1,10,4,1,3,2,2,2]=true := by decide +kernel
def node4835 : Tree := .branch 1 8 node4833 node4834
theorem valid4835 : node4835.valid ![1,7,4,1,0,0,0,0] ![1,10,4,1,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4833,valid4834⟩
def node4836 : Tree := (.bad r3256)
theorem valid4836 : node4836.valid ![1,7,4,1,0,3,0,0] ![1,10,4,1,3,3,2,2]=true := by decide +kernel
def node4837 : Tree := .branch 5 3 node4835 node4836
theorem valid4837 : node4837.valid ![1,7,4,1,0,0,0,0] ![1,10,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4835,valid4836⟩
def node4838 : Tree := .branch 1 7 node4832 node4837
theorem valid4838 : node4838.valid ![1,6,4,1,0,0,0,0] ![1,10,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4832,valid4837⟩
def node4839 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3129))) (.branch 5 2 (.branch 7 1 .skip (.bad r1577)) (.bad r4121))) (.bad r1757)) (.bad r3128))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1775)) (.bad r1777)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1377)) (.bad r4123))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1562)) (.bad r1376))) (.bad r1776)) (.bad r3130))) (.bad r1375)) (.bad r1578)) (.bad r4122)))
theorem valid4839 : node4839.valid ![2,6,4,1,0,0,0,0] ![2,6,4,1,3,3,2,2]=true := by decide +kernel
def node4840 : Tree := (.branch 5 3 (.branch 4 1 (.branch 1 8 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r1993)) (.bad r1994))) (.bad r1757)) (.bad r1992))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1992)) (.bad r1994)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1993)) (.bad r4269))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r3459))) (.branch 5 1 (.branch 7 1 .skip (.bad r2414)) (.bad r4343))) (.bad r3458))) (.bad r3371))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 2 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 4 3 .skip (.bad r2416))) (.bad r3258))) (.branch 4 2 (.branch 7 1 .skip (.bad r1995)) (.bad r4196))) (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 1 8 (.branch 4 3 .skip (.bad r1777)) (.bad r3372))) (.bad r1997)) (.bad r3257))) (.bad r1578)) (.bad r1996)) (.bad r4195))) (.bad r3256))
theorem valid4840 : node4840.valid ![2,7,4,1,0,0,0,0] ![2,9,4,1,3,3,2,2]=true := by decide +kernel
def node4841 : Tree := .branch 1 7 node4839 node4840
theorem valid4841 : node4841.valid ![2,6,4,1,0,0,0,0] ![2,9,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4839,valid4840⟩
def node4842 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1374)) (.bad r1756)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1577))) (.branch 6 1 (.branch 7 1 .skip (.bad r3129)) (.bad r4121))) (.bad r1757)) (.bad r3128))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1992)) (.bad r1994)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1756)) (.bad r1577))) (.bad r1993))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1993))) (.branch 7 1 (.branch 5 2 .skip (.bad r1994)) (.bad r4269))) (.bad r5088))) (.bad r4997)))
theorem valid4842 : node4842.valid ![3,6,4,1,0,0,0,0] ![3,8,4,1,0,2,2,2]=true := by decide +kernel
def node4843 : Tree := (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r3128)) (.bad r4121)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1756)) (.bad r1577))) (.bad r3129))) (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1992)) (.bad r1994)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1993)) (.bad r6274)))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r3128)) (.bad r4121)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r1756)) (.bad r1577))) (.bad r3129))) .skip)) (.bad r6125)) .skip)
theorem valid4843 : node4843.valid ![4,6,4,1,0,0,0,0] ![5,8,4,1,0,2,2,2]=true := by decide +kernel
def node4844 : Tree := .branch 0 4 node4842 node4843
theorem valid4844 : node4844.valid ![3,6,4,1,0,0,0,0] ![5,8,4,1,0,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4842,valid4843⟩
def node4845 : Tree := (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1775)) (.bad r1777)))) (.branch 5 2 (.branch 4 2 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 3 .skip (.bad r4270))) (.bad r4998))) (.bad r4195))) (.branch 1 8 (.branch 5 2 (.branch 4 2 .skip (.branch 0 5 (.branch 5 1 .skip (.branch 1 7 (.branch 4 3 .skip (.bad r1777)) (.bad r4998))) (.branch 1 7 (.branch 5 1 .skip (.bad r7108)) .skip))) (.bad r6126)) .skip)) (.branch 4 2 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r4123)) (.bad r4899))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r1776)) (.bad r4196)) (.bad r6127))) (.bad r3130)) (.bad r4898))) (.bad r1578)) (.bad r4122))
theorem valid4845 : node4845.valid ![3,6,4,1,1,0,0,0] ![5,8,4,1,3,2,2,2]=true := by decide +kernel
def node4846 : Tree := .branch 4 1 node4844 node4845
theorem valid4846 : node4846.valid ![3,6,4,1,0,0,0,0] ![5,8,4,1,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4844,valid4845⟩
def node4847 : Tree := (.bad r4897)
theorem valid4847 : node4847.valid ![3,6,4,1,0,3,0,0] ![5,8,4,1,3,3,2,2]=true := by decide +kernel
def node4848 : Tree := .branch 5 3 node4846 node4847
theorem valid4848 : node4848.valid ![3,6,4,1,0,0,0,0] ![5,8,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4846,valid4847⟩
def node4849 : Tree := .skip
theorem valid4849 : node4849.valid ![3,9,4,1,0,0,0,0] ![5,9,4,1,3,3,2,2]=true := by decide +kernel
def node4850 : Tree := .branch 1 9 node4848 node4849
theorem valid4850 : node4850.valid ![3,6,4,1,0,0,0,0] ![5,9,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4848,valid4849⟩
def node4851 : Tree := .branch 0 3 node4841 node4850
theorem valid4851 : node4851.valid ![2,6,4,1,0,0,0,0] ![5,9,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4841,valid4850⟩
def node4852 : Tree := .skip
theorem valid4852 : node4852.valid ![2,10,4,1,0,0,0,0] ![5,10,4,1,3,3,2,2]=true := by decide +kernel
def node4853 : Tree := .branch 1 10 node4851 node4852
theorem valid4853 : node4853.valid ![2,6,4,1,0,0,0,0] ![5,10,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4851,valid4852⟩
def node4854 : Tree := .branch 0 2 node4838 node4853
theorem valid4854 : node4854.valid ![1,6,4,1,0,0,0,0] ![5,10,4,1,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4838,valid4853⟩
def node4855 : Tree := (.bad r3131)
theorem valid4855 : node4855.valid ![1,6,4,1,4,0,0,0] ![5,10,4,1,4,3,2,2]=true := by decide +kernel
def node4856 : Tree := .branch 4 4 node4854 node4855
theorem valid4856 : node4856.valid ![1,6,4,1,0,0,0,0] ![5,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4854,valid4855⟩
def node4857 : Tree := .branch 1 6 node4831 node4856
theorem valid4857 : node4857.valid ![1,5,4,1,0,0,0,0] ![5,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4831,valid4856⟩
def node4858 : Tree := .branch 0 1 node4820 node4857
theorem valid4858 : node4858.valid ![0,5,4,1,0,0,0,0] ![5,10,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4820,valid4857⟩
def node4859 : Tree := (.bad r1561)
theorem valid4859 : node4859.valid ![0,5,4,1,0,4,0,0] ![5,10,4,1,4,4,2,2]=true := by decide +kernel

end
end Profile61

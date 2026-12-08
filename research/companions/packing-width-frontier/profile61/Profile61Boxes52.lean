import Profile61Boxes51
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
import Profile61Rows25
import Profile61Rows26
import Profile61Rows27
import Profile61Rows28
import Profile61Rows3
import Profile61Rows30
import Profile61Rows31
import Profile61Rows32
import Profile61Rows33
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
def node4680 : Tree := .branch 4 5 node4678 node4679
theorem valid4680 : node4680.valid ![0,6,4,0,0,0,0,0] ![0,10,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4678,valid4679⟩
def node4681 : Tree := .branch 1 6 node4661 node4680
theorem valid4681 : node4681.valid ![0,5,4,0,0,0,0,0] ![0,10,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4661,valid4680⟩
def node4682 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r356))) (.branch 5 3 (.branch 7 1 .skip (.bad r1369)) (.bad r1572))) (.bad r1155)) (.bad r2878))) (.bad r1368)))
theorem valid4682 : node4682.valid ![1,5,4,0,0,0,0,0] ![1,5,4,0,0,4,3,2]=true := by decide +kernel
def node4683 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 0 4 (.branch 6 2 .skip (.bad r353)) (.bad r5916))) (.bad r416)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r2879))) (.branch 5 3 (.branch 7 1 .skip (.bad r1369)) (.bad r1572))) (.bad r1155)) (.bad r2878))) (.branch 5 4 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1369))) (.branch 6 1 (.branch 7 1 .skip (.bad r2879)) (.bad r1572))) (.bad r1155)) (.bad r2878))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2878)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1154)) (.bad r1369))) (.bad r2879))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r2878)) (.bad r1572)))) (.branch 6 1 (.branch 5 3 .skip (.bad r2879)) (.bad r7031)))) (.bad r5918))) (.bad r4804))) (.bad r1368)))
theorem valid4683 : node4683.valid ![2,5,4,0,0,0,0,0] ![5,5,4,0,0,4,3,2]=true := by decide +kernel
def node4684 : Tree := .branch 0 2 node4682 node4683
theorem valid4684 : node4684.valid ![1,5,4,0,0,0,0,0] ![5,5,4,0,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4682,valid4683⟩
def node4685 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r943))) (.bad r1574))) (.bad r1371)) (.bad r1573))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 6 1 (.branch 5 2 .skip (.bad r945)) (.bad r1575))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r1559))) (.branch 4 4 (.branch 7 1 .skip (.bad r946)) (.bad r1373))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1160)) (.bad r1558)) (.bad r2980))) (.bad r1159)) (.bad r1372))) (.bad r1557)) (.bad r2882)))
theorem valid4685 : node4685.valid ![1,5,4,0,1,0,0,0] ![1,5,4,0,5,3,2,2]=true := by decide +kernel
def node4686 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r421))) (.branch 7 1 (.branch 5 3 .skip (.bad r943)) (.bad r2881))) (.bad r1371)) (.bad r1573))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r944)) (.bad r1158)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1558))) (.branch 5 1 (.branch 6 1 .skip (.bad r1373)) (.bad r2980))) (.bad r1159)) (.bad r1372))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r945)) (.bad r1160))) (.bad r1559)) (.bad r1575))) (.bad r1557)) (.bad r2882)))
theorem valid4686 : node4686.valid ![2,5,4,0,1,0,0,0] ![2,5,4,0,4,3,2,2]=true := by decide +kernel
def node4687 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5919))) (.bad r1574))) (.branch 5 2 (.branch 7 1 .skip (.bad r2881)) (.bad r4805))) (.bad r1371)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r2980)))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r1559)) (.bad r5922))) (.bad r4807))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r1158)) (.bad r1558)) (.bad r5920))) (.bad r1373)) (.bad r1575))) (.bad r1557)) (.bad r2882)) (.bad r4806)))
theorem valid4687 : node4687.valid ![3,5,4,0,1,0,0,0] ![5,5,4,0,4,3,2,2]=true := by decide +kernel
def node4688 : Tree := .branch 0 3 node4686 node4687
theorem valid4688 : node4688.valid ![2,5,4,0,1,0,0,0] ![5,5,4,0,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4686,valid4687⟩
def node4689 : Tree := (.bad r4049)
theorem valid4689 : node4689.valid ![2,5,4,0,5,0,0,0] ![5,5,4,0,5,3,2,2]=true := by decide +kernel
def node4690 : Tree := .branch 4 5 node4688 node4689
theorem valid4690 : node4690.valid ![2,5,4,0,1,0,0,0] ![5,5,4,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4688,valid4689⟩
def node4691 : Tree := .branch 0 2 node4685 node4690
theorem valid4691 : node4691.valid ![1,5,4,0,1,0,0,0] ![5,5,4,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4685,valid4690⟩
def node4692 : Tree := (.bad r1157)
theorem valid4692 : node4692.valid ![1,5,4,0,1,4,0,0] ![5,5,4,0,5,4,2,2]=true := by decide +kernel
def node4693 : Tree := .branch 5 4 node4691 node4692
theorem valid4693 : node4693.valid ![1,5,4,0,1,0,0,0] ![5,5,4,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4691,valid4692⟩
def node4694 : Tree := (.bad r2880)
theorem valid4694 : node4694.valid ![1,5,4,0,1,0,3,0] ![5,5,4,0,5,4,3,2]=true := by decide +kernel
def node4695 : Tree := .branch 6 3 node4693 node4694
theorem valid4695 : node4695.valid ![1,5,4,0,1,0,0,0] ![5,5,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4693,valid4694⟩
def node4696 : Tree := .branch 4 1 node4684 node4695
theorem valid4696 : node4696.valid ![1,5,4,0,0,0,0,0] ![5,5,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4684,valid4695⟩
def node4697 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1369))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r1572))) (.bad r1155)) (.bad r1751))) (.bad r1368))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r1574))) (.branch 5 2 (.branch 7 1 .skip (.bad r1754)) (.bad r3125))) (.bad r1371)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1773)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1559)) (.bad r3127))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1158)) (.bad r1558))) (.bad r1373)) (.bad r1575))) (.bad r1557)) (.bad r1755)) (.bad r3126))) (.bad r1753)))
theorem valid4697 : node4697.valid ![1,6,4,0,0,0,0,0] ![1,6,4,0,4,3,3,2]=true := by decide +kernel
def node4698 : Tree := (.branch 1 8 (.branch 5 1 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1772))) (.bad r3252))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r1572)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1154)) (.bad r1369))) (.bad r1752))) (.bad r1368)) (.bad r3253))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r2191)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2572))) (.bad r3368))) (.branch 7 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1572)) (.bad r2408))) (.bad r2194))) (.bad r2193)) (.bad r3367))) (.bad r2192)))
theorem valid4698 : node4698.valid ![1,7,4,0,0,0,0,0] ![1,10,4,0,0,3,3,2]=true := by decide +kernel
def node4699 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r1986))) (.bad r1371)) (.bad r1573))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r1991))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r3255))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1773)) (.bad r1989)) (.bad r1990))) (.bad r1755)) (.bad r1988)) (.bad r3254)))
theorem valid4699 : node4699.valid ![1,7,4,0,1,0,0,0] ![1,7,4,0,4,2,2,2]=true := by decide +kernel
def node4700 : Tree := (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1986)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1990))) (.branch 5 1 (.branch 6 1 .skip (.bad r2197)) (.bad r2198))) (.bad r1988)) (.bad r2196))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2196)) (.bad r2198)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2197)) (.bad r3456))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2576))) (.branch 4 2 (.branch 6 1 .skip (.bad r2573)) (.bad r3527))) (.bad r2574))) (.bad r2410))) (.branch 6 1 (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r2411))) (.branch 1 9 (.branch 5 1 .skip (.bad r1989)) (.bad r3457))) (.bad r1574)) (.bad r1991)) (.bad r3369))) (.bad r3370)) (.bad r2195))
theorem valid4700 : node4700.valid ![1,8,4,0,1,0,0,0] ![1,10,4,0,4,2,2,2]=true := by decide +kernel
def node4701 : Tree := .branch 1 8 node4699 node4700
theorem valid4701 : node4701.valid ![1,7,4,0,1,0,0,0] ![1,10,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4699,valid4700⟩
def node4702 : Tree := (.bad r1753)
theorem valid4702 : node4702.valid ![1,7,4,0,1,0,3,0] ![1,10,4,0,4,2,3,2]=true := by decide +kernel
def node4703 : Tree := .branch 6 3 node4701 node4702
theorem valid4703 : node4703.valid ![1,7,4,0,1,0,0,0] ![1,10,4,0,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4701,valid4702⟩
def node4704 : Tree := (.bad r1987)
theorem valid4704 : node4704.valid ![1,7,4,0,1,3,0,0] ![1,10,4,0,4,3,3,2]=true := by decide +kernel
def node4705 : Tree := .branch 5 3 node4703 node4704
theorem valid4705 : node4705.valid ![1,7,4,0,1,0,0,0] ![1,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4703,valid4704⟩
def node4706 : Tree := .branch 4 1 node4698 node4705
theorem valid4706 : node4706.valid ![1,7,4,0,0,0,0,0] ![1,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4698,valid4705⟩
def node4707 : Tree := .branch 1 7 node4697 node4706
theorem valid4707 : node4707.valid ![1,6,4,0,0,0,0,0] ![1,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4697,valid4706⟩
def node4708 : Tree := (.branch 1 7 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r353)) (.bad r416)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r1154)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1369))) (.branch 6 1 (.branch 7 1 .skip (.bad r1752)) (.bad r1572))) (.bad r1155)) (.bad r1751))) (.bad r1368))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1772)) (.bad r3252)))) (.branch 7 2 (.branch 7 1 (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1751)) (.bad r1572)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 5 3 .skip (.bad r3455))) (.bad r4266))) (.bad r3367))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 8 (.branch 5 3 .skip (.bad r1752)) (.bad r3368))) (.bad r4192))) (.bad r3253))) (.bad r4191)))
theorem valid4708 : node4708.valid ![2,6,4,0,0,0,0,0] ![2,9,4,0,0,3,3,2]=true := by decide +kernel
def node4709 : Tree := (.branch 1 9 (.branch 5 1 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 6 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4191)) (.bad r6118))) (.bad r4893))) (.bad r1772))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r3367))) (.branch 6 2 (.branch 1 8 .skip (.bad r4266)) (.bad r1751))) (.bad r1572))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 1 7 (.branch 5 3 .skip (.bad r1572)) (.bad r6271))) (.bad r6120))) .skip)) (.branch 5 3 (.branch 6 2 (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r4192)) (.bad r6119))) (.branch 0 4 (.branch 1 7 (.branch 6 1 .skip (.bad r1369)) (.bad r4994)) (.bad r6121))) (.bad r1154)) (.bad r1752))) (.bad r1368)) (.bad r4894))) .skip)
theorem valid4709 : node4709.valid ![3,6,4,0,0,0,0,0] ![5,9,4,0,0,3,3,2]=true := by decide +kernel
def node4710 : Tree := .branch 0 3 node4708 node4709
theorem valid4710 : node4710.valid ![2,6,4,0,0,0,0,0] ![5,9,4,0,0,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4708,valid4709⟩
def node4711 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r3125))) (.bad r1371)) (.bad r1573))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1372)) (.bad r1773)))) (.branch 4 3 (.branch 5 1 .skip (.bad r3127)) (.bad r4120))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r1373)) (.bad r1575)) (.bad r4119))) (.bad r1755)) (.bad r3126)))
theorem valid4711 : node4711.valid ![2,6,4,0,1,0,0,0] ![2,6,4,0,4,2,2,2]=true := by decide +kernel
def node4712 : Tree := (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r2410))) (.branch 6 2 (.branch 1 9 .skip (.bad r3456)) (.bad r1573))) (.bad r1986))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r3369))) (.branch 1 8 (.branch 6 1 .skip (.bad r1754)) (.bad r4268))) (.bad r1370)) (.bad r1574))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 8 .skip (.bad r3370))) (.branch 4 3 (.branch 1 9 .skip (.bad r3457)) (.bad r1991))) (.branch 4 3 (.branch 7 1 .skip (.bad r1575)) (.bad r3255))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r1989)) (.bad r1990)) (.bad r4194))) (.bad r1988)) (.bad r3254))) (.bad r4193))
theorem valid4712 : node4712.valid ![2,7,4,0,1,0,0,0] ![2,9,4,0,4,2,2,2]=true := by decide +kernel
def node4713 : Tree := .branch 1 7 node4711 node4712
theorem valid4713 : node4713.valid ![2,6,4,0,1,0,0,0] ![2,9,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4711,valid4712⟩
def node4714 : Tree := (.branch 0 4 (.branch 1 7 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1156)) (.bad r1370)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1754))) (.branch 6 1 (.branch 7 1 .skip (.bad r1574)) (.bad r3125))) (.bad r1371)) (.bad r1573))) (.branch 7 2 (.branch 1 8 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r1986)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1574)) (.bad r4995))) (.branch 6 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 1 .skip (.bad r4268))) (.branch 5 1 (.branch 7 1 .skip (.bad r3369)) (.bad r5086))) (.bad r4267))) (.bad r4193))) (.branch 1 8 (.branch 7 2 (.branch 0 5 (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r3125)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1574)) (.bad r6123))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 .skip (.bad r1574))) (.branch 7 1 (.branch 5 2 .skip (.bad r1986)) (.bad r4995))) (.bad r6272))) (.branch 1 7 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1573)) (.bad r3125)))) (.branch 6 1 (.branch 5 2 .skip (.bad r1574)) (.bad r6123))) .skip)) (.bad r6122)) .skip))
theorem valid4714 : node4714.valid ![3,6,4,0,1,0,0,0] ![5,8,4,0,1,2,2,2]=true := by decide +kernel
def node4715 : Tree := (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 1 7 .skip (.bad r4996))) (.branch 4 3 (.branch 1 8 .skip (.bad r5087)) (.bad r4120))) (.branch 4 3 (.branch 7 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1575)) (.bad r4896))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 0 4 (.branch 1 7 (.branch 4 4 .skip (.bad r1773)) (.bad r4194)) (.bad r6124))) (.bad r3127)) (.bad r4119))) (.bad r1755)) (.bad r3126)) (.bad r4895))
theorem valid4715 : node4715.valid ![3,6,4,0,2,0,0,0] ![5,8,4,0,4,2,2,2]=true := by decide +kernel
def node4716 : Tree := .branch 4 2 node4714 node4715
theorem valid4716 : node4716.valid ![3,6,4,0,1,0,0,0] ![5,8,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4714,valid4715⟩
def node4717 : Tree := .skip
theorem valid4717 : node4717.valid ![3,9,4,0,1,0,0,0] ![5,9,4,0,4,2,2,2]=true := by decide +kernel
def node4718 : Tree := .branch 1 9 node4716 node4717
theorem valid4718 : node4718.valid ![3,6,4,0,1,0,0,0] ![5,9,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4716,valid4717⟩
def node4719 : Tree := .branch 0 3 node4713 node4718
theorem valid4719 : node4719.valid ![2,6,4,0,1,0,0,0] ![5,9,4,0,4,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4713,valid4718⟩
def node4720 : Tree := (.bad r1753)
theorem valid4720 : node4720.valid ![2,6,4,0,1,0,3,0] ![5,9,4,0,4,2,3,2]=true := by decide +kernel
def node4721 : Tree := .branch 6 3 node4719 node4720
theorem valid4721 : node4721.valid ![2,6,4,0,1,0,0,0] ![5,9,4,0,4,2,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4719,valid4720⟩
def node4722 : Tree := (.bad r4118)
theorem valid4722 : node4722.valid ![2,6,4,0,1,3,0,0] ![5,9,4,0,4,3,3,2]=true := by decide +kernel
def node4723 : Tree := .branch 5 3 node4721 node4722
theorem valid4723 : node4723.valid ![2,6,4,0,1,0,0,0] ![5,9,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4721,valid4722⟩
def node4724 : Tree := .branch 4 1 node4710 node4723
theorem valid4724 : node4724.valid ![2,6,4,0,0,0,0,0] ![5,9,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4710,valid4723⟩
def node4725 : Tree := .skip
theorem valid4725 : node4725.valid ![2,10,4,0,0,0,0,0] ![5,10,4,0,4,3,3,2]=true := by decide +kernel
def node4726 : Tree := .branch 1 10 node4724 node4725
theorem valid4726 : node4726.valid ![2,6,4,0,0,0,0,0] ![5,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4724,valid4725⟩
def node4727 : Tree := .branch 0 2 node4707 node4726
theorem valid4727 : node4727.valid ![1,6,4,0,0,0,0,0] ![5,10,4,0,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4707,valid4726⟩
def node4728 : Tree := (.bad r1774)
theorem valid4728 : node4728.valid ![1,6,4,0,5,0,0,0] ![5,10,4,0,5,3,3,2]=true := by decide +kernel
def node4729 : Tree := .branch 4 5 node4727 node4728
theorem valid4729 : node4729.valid ![1,6,4,0,0,0,0,0] ![5,10,4,0,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4727,valid4728⟩
def node4730 : Tree := (.bad r3124)
theorem valid4730 : node4730.valid ![1,6,4,0,0,4,0,0] ![5,10,4,0,5,4,3,2]=true := by decide +kernel
def node4731 : Tree := .branch 5 4 node4729 node4730
theorem valid4731 : node4731.valid ![1,6,4,0,0,0,0,0] ![5,10,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4729,valid4730⟩
def node4732 : Tree := .branch 1 6 node4696 node4731
theorem valid4732 : node4732.valid ![1,5,4,0,0,0,0,0] ![5,10,4,0,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4696,valid4731⟩
def node4733 : Tree := (.bad r2979)
theorem valid4733 : node4733.valid ![1,5,4,0,0,0,0,3] ![5,10,4,0,5,4,3,3]=true := by decide +kernel
def node4734 : Tree := .branch 7 3 node4732 node4733
theorem valid4734 : node4734.valid ![1,5,4,0,0,0,0,0] ![5,10,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4732,valid4733⟩
def node4735 : Tree := .branch 0 1 node4681 node4734
theorem valid4735 : node4735.valid ![0,5,4,0,0,0,0,0] ![5,10,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4681,valid4734⟩
def node4736 : Tree := .branch 1 5 node4658 node4735
theorem valid4736 : node4736.valid ![0,4,4,0,0,0,0,0] ![5,10,4,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4658,valid4735⟩
def node4737 : Tree := (.bad r1352)
theorem valid4737 : node4737.valid ![0,4,4,0,6,0,0,0] ![5,10,4,0,6,4,3,3]=true := by decide +kernel
def node4738 : Tree := .branch 4 6 node4736 node4737
theorem valid4738 : node4738.valid ![0,4,4,0,0,0,0,0] ![5,10,4,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4736,valid4737⟩
def node4739 : Tree := .branch 1 4 node4641 node4738
theorem valid4739 : node4739.valid ![0,3,4,0,0,0,0,0] ![5,10,4,0,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4641,valid4738⟩
def node4740 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r949)) (.bad r1162))) (.bad r368)) (.bad r948))) (.bad r429))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r370))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r371))) (.bad r1164))) (.bad r432)) (.bad r1163))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r372)) (.bad r434)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.bad r435)) (.bad r742)) (.bad r954))) (.bad r953))) (.branch 6 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r373)) (.bad r436))) (.bad r743)) (.bad r1165))) (.bad r741)) (.bad r952))) (.bad r433)) (.bad r950)))
theorem valid4740 : node4740.valid ![0,3,4,1,0,0,0,0] ![0,3,4,1,4,4,3,2]=true := by decide +kernel
def node4741 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r949))) (.bad r948))) (.bad r429))) (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1164)) (.bad r2797))) (.bad r432)) (.bad r1163))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r953))) (.branch 5 1 (.branch 4 4 .skip (.bad r743)) (.bad r2799))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r742))) (.bad r954)) (.bad r1165))) (.bad r741)) (.bad r952)) (.bad r2798))) (.bad r950)))
theorem valid4741 : node4741.valid ![1,3,4,1,0,0,0,0] ![1,3,4,1,4,3,3,2]=true := by decide +kernel
def node4742 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r224)) (.bad r300)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r368)) (.bad r430)) (.bad r949))) (.bad r948))) (.bad r429))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r300)) (.bad r3834)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r301)) (.bad r367)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r430))) (.branch 6 1 (.branch 7 1 .skip (.bad r949)) (.bad r1162))) (.bad r368)) (.bad r948))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r949))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r948)) (.bad r1162)))) (.branch 6 1 (.branch 5 3 .skip (.bad r949)) (.bad r6783)))) (.bad r5492))) (.bad r429))))
theorem valid4742 : node4742.valid ![2,3,4,1,0,0,0,0] ![5,3,4,1,0,3,3,2]=true := by decide +kernel
def node4743 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r305))) (.branch 5 2 (.branch 7 1 .skip (.bad r951)) (.bad r2797))) (.bad r432)) (.bad r1163))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r953)) (.bad r2719)))) (.branch 5 1 (.branch 4 4 .skip (.bad r743)) (.bad r2799))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r742))) (.bad r954)) (.bad r1165))) (.bad r741)) (.bad r952)) (.bad r2798)))
theorem valid4743 : node4743.valid ![2,3,4,1,1,0,0,0] ![2,3,4,1,4,3,2,2]=true := by decide +kernel
def node4744 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5493))) (.bad r1164))) (.branch 5 2 (.branch 7 1 .skip (.bad r951)) (.bad r2797))) (.bad r432)) (.bad r1163))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r953)) (.bad r2719)))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r743)) (.bad r5496))) (.bad r2799))) (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 0 4 (.branch 4 3 (.branch 5 2 .skip (.bad r434)) (.bad r742)) (.bad r5494))) (.bad r954)) (.bad r1165))) (.bad r741)) (.bad r952)) (.bad r2798)))
theorem valid4744 : node4744.valid ![3,3,4,1,1,0,0,0] ![5,3,4,1,4,3,2,2]=true := by decide +kernel
def node4745 : Tree := .branch 0 3 node4743 node4744
theorem valid4745 : node4745.valid ![2,3,4,1,1,0,0,0] ![5,3,4,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4743,valid4744⟩
def node4746 : Tree := (.bad r950)
theorem valid4746 : node4746.valid ![2,3,4,1,1,0,3,0] ![5,3,4,1,4,3,3,2]=true := by decide +kernel
def node4747 : Tree := .branch 6 3 node4745 node4746
theorem valid4747 : node4747.valid ![2,3,4,1,1,0,0,0] ![5,3,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4745,valid4746⟩
def node4748 : Tree := .branch 4 1 node4742 node4747
theorem valid4748 : node4748.valid ![2,3,4,1,0,0,0,0] ![5,3,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4742,valid4747⟩
def node4749 : Tree := .branch 0 2 node4741 node4748
theorem valid4749 : node4749.valid ![1,3,4,1,0,0,0,0] ![5,3,4,1,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4741,valid4748⟩
def node4750 : Tree := (.bad r2796)
theorem valid4750 : node4750.valid ![1,3,4,1,0,4,0,0] ![5,3,4,1,4,4,3,2]=true := by decide +kernel
def node4751 : Tree := .branch 5 4 node4749 node4750
theorem valid4751 : node4751.valid ![1,3,4,1,0,0,0,0] ![5,3,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4749,valid4750⟩
def node4752 : Tree := .branch 0 1 node4740 node4751
theorem valid4752 : node4752.valid ![0,3,4,1,0,0,0,0] ![5,3,4,1,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4740,valid4751⟩
def node4753 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r955))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r378)) (.bad r440)))) (.branch 6 1 (.branch 5 3 .skip (.bad r379)) (.bad r1168))) (.bad r956))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r315)) (.bad r381))) (.bad r442))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1170))) (.branch 4 3 (.branch 5 1 .skip (.bad r747)) (.bad r959))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r445)) (.bad r443)) (.bad r958))) (.bad r746))) (.bad r957)) (.bad r1169)))
theorem valid4753 : node4753.valid ![0,3,4,2,0,0,0,0] ![0,3,4,2,4,3,2,2]=true := by decide +kernel
def node4754 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r439))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r2801))) (.bad r956)) (.bad r2800))) (.branch 7 2 (.branch 5 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r2802))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r959))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r2721))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r747)) (.bad r958)) (.bad r1170))) (.bad r746)) (.bad r2720))) (.bad r957)) (.bad r1169)))
theorem valid4754 : node4754.valid ![1,3,4,2,0,0,0,0] ![1,3,4,2,4,3,2,2]=true := by decide +kernel
def node4755 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r440))) (.bad r2801))) (.bad r956)) (.bad r2800))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r439)) (.bad r955)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r2801))) (.branch 7 1 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r440)) (.bad r5498))) (.bad r1168))) (.bad r956)) (.bad r2800))))
theorem valid4755 : node4755.valid ![2,3,4,2,0,0,0,0] ![5,3,4,2,0,3,2,2]=true := by decide +kernel
def node4756 : Tree := (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 6 1 (.branch 5 2 .skip (.bad r442)) (.bad r2802))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r959))) (.branch 4 3 (.branch 7 1 .skip (.bad r443)) (.bad r2721))) (.branch 4 3 (.branch 6 1 (.branch 7 1 .skip (.bad r747)) (.bad r958)) (.bad r1170))) (.bad r746)) (.bad r2720)))
theorem valid4756 : node4756.valid ![2,3,4,2,1,0,0,0] ![2,3,4,2,4,2,2,1]=true := by decide +kernel
def node4757 : Tree := (.branch 4 4 (.branch 7 1 (.branch 0 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r441)) (.bad r745)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r958))) (.branch 5 1 (.branch 6 1 .skip (.bad r2721)) (.bad r1170))) (.bad r746)) (.bad r2720))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r2720)) (.bad r1170)))) (.branch 5 1 (.branch 4 3 .skip (.bad r2721)) (.bad r5502))) (.branch 5 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r1170))) (.bad r6787))) (.bad r6786))) (.bad r5500))) (.branch 6 1 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r442)) (.bad r747)) (.bad r5501))) (.bad r959)) (.bad r2802))) (.bad r4648))
theorem valid4757 : node4757.valid ![3,3,4,2,1,0,0,0] ![5,3,4,2,4,2,2,1]=true := by decide +kernel
def node4758 : Tree := .branch 0 3 node4756 node4757
theorem valid4758 : node4758.valid ![2,3,4,2,1,0,0,0] ![5,3,4,2,4,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4756,valid4757⟩
def node4759 : Tree := (.bad r957)
theorem valid4759 : node4759.valid ![2,3,4,2,1,3,0,0] ![5,3,4,2,4,3,2,1]=true := by decide +kernel
def node4760 : Tree := .branch 5 3 node4758 node4759
theorem valid4760 : node4760.valid ![2,3,4,2,1,0,0,0] ![5,3,4,2,4,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid4758,valid4759⟩
def node4761 : Tree := (.bad r1169)
theorem valid4761 : node4761.valid ![2,3,4,2,1,0,0,2] ![5,3,4,2,4,3,2,2]=true := by decide +kernel
def node4762 : Tree := .branch 7 2 node4760 node4761
theorem valid4762 : node4762.valid ![2,3,4,2,1,0,0,0] ![5,3,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4760,valid4761⟩
def node4763 : Tree := .branch 4 1 node4755 node4762
theorem valid4763 : node4763.valid ![2,3,4,2,0,0,0,0] ![5,3,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4755,valid4762⟩
def node4764 : Tree := .branch 0 2 node4754 node4763
theorem valid4764 : node4764.valid ![1,3,4,2,0,0,0,0] ![5,3,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4754,valid4763⟩
def node4765 : Tree := .branch 0 1 node4753 node4764
theorem valid4765 : node4765.valid ![0,3,4,2,0,0,0,0] ![5,3,4,2,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4753,valid4764⟩
def node4766 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r322)) (.bad r387)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r750))) (.branch 5 2 (.branch 7 1 .skip (.bad r448)) (.bad r960))) (.bad r388)) (.bad r749))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 7 1 (.branch 4 2 .skip (.branch 4 3 (.branch 6 1 .skip (.bad r451)) (.bad r752))) (.bad r962))) (.bad r449)) (.bad r961)) (.bad r1171)))
theorem valid4766 : node4766.valid ![0,3,4,3,0,0,0,0] ![0,3,4,3,3,3,2,2]=true := by decide +kernel
def node4767 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 5 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1173))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r459))) (.branch 5 1 (.branch 6 1 .skip (.bad r755)) (.bad r1149))) (.bad r457)) (.bad r754))) (.branch 4 1 (.branch 6 1 (.branch 5 2 .skip (.bad r396)) (.bad r963)) (.bad r1174))) (.branch 5 2 (.branch 6 2 (.branch 3 6 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 1 .skip (.bad r757))) (.branch 4 1 (.branch 7 1 .skip (.bad r462)) (.bad r1151))) (.branch 4 1 (.branch 6 1 (.branch 7 1 .skip (.bad r464)) (.bad r756)) (.bad r965))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 3 7 .skip (.branch 5 1 (.branch 3 8 .skip (.row 6)) (.bad r941))) (.branch 3 7 (.branch 5 1 .skip (.bad r469)) (.bad r758))) (.bad r940)) (.bad r1152)) (.bad r966))) (.bad r463)) (.bad r1150))) (.bad r456)) (.bad r964)) (.bad r753))
theorem valid4767 : node4767.valid ![0,3,4,4,0,0,0,0] ![0,3,4,8,3,3,2,2]=true := by decide +kernel
def node4768 : Tree := .branch 3 4 node4766 node4767
theorem valid4768 : node4768.valid ![0,3,4,3,0,0,0,0] ![0,3,4,8,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid4766,valid4767⟩
def node4769 : Tree := (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r749)) (.bad r960)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r387)) (.bad r448))) (.bad r750))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r453))) (.branch 4 2 (.branch 7 1 .skip (.bad r751)) (.bad r1172))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r752)) (.bad r962)) (.bad r2723))) (.bad r961)) (.bad r1171)))
theorem valid4769 : node4769.valid ![1,3,4,3,0,0,0,0] ![1,3,4,3,3,2,2,1]=true := by decide +kernel

end
end Profile61

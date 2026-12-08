import Profile61Boxes61
import Profile61Boxes62
import Profile61Rows1
import Profile61Rows17
import Profile61Rows2
import Profile61Rows23
import Profile61Rows24
import Profile61Rows28
import Profile61Rows3
import Profile61Rows32
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node5670 : Tree := .branch 5 3 node5668 node5669
theorem valid5670 : node5670.valid ![2,0,10,0,0,0,0,0] ![5,0,10,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5668,valid5669⟩
def node5671 : Tree := .branch 0 2 node5659 node5670
theorem valid5671 : node5671.valid ![1,0,10,0,0,0,0,0] ![5,0,10,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5659,valid5670⟩
def node5672 : Tree := (.bad r2635)
theorem valid5672 : node5672.valid ![1,0,10,0,0,0,0,2] ![5,0,10,4,3,3,2,2]=true := by decide +kernel
def node5673 : Tree := .branch 7 2 node5671 node5672
theorem valid5673 : node5673.valid ![1,0,10,0,0,0,0,0] ![5,0,10,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5671,valid5672⟩
def node5674 : Tree := .branch 0 1 node5656 node5673
theorem valid5674 : node5674.valid ![0,0,10,0,0,0,0,0] ![5,0,10,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5656,valid5673⟩
def node5675 : Tree := (.branch 3 1 (.branch 4 1 (.branch 6 1 (.branch 5 1 .skip (.branch 7 1 .skip (.bad r655))) (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 7 2 .skip (.bad r603)) (.bad r628))) (.bad r656))) (.branch 5 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r612))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.bad r644)) (.bad r655)) (.bad r658))) (.bad r631)) (.bad r642))) (.branch 7 2 (.branch 4 3 (.branch 3 2 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r635)))) (.branch 4 1 (.branch 5 1 .skip (.bad r655)) (.bad r647))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r660)) (.bad r645))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 3 .skip (.bad r638))) (.branch 3 3 (.branch 7 1 .skip (.bad r620)) (.bad r664))) (.branch 3 3 (.branch 6 1 (.branch 7 1 .skip (.bad r649)) (.bad r645)) (.bad r665))) (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r637)) (.bad r662)) (.bad r666))) (.bad r636)) (.bad r663))) (.bad r661)) (.bad r634)))
theorem valid5675 : node5675.valid ![0,0,11,0,0,0,0,0] ![0,0,11,4,3,2,1,2]=true := by decide +kernel
def node5676 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r669)))) (.branch 5 1 (.branch 4 2 .skip (.bad r659)) (.bad r655))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r656)) (.bad r658))) (.bad r643)) (.bad r668))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r675))) (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r676))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r677))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r666)) (.bad r647)) (.bad r672)) (.bad r673))) (.bad r671)) (.bad r674)))
theorem valid5676 : node5676.valid ![0,0,12,0,0,0,0,0] ![0,0,12,3,2,2,1,1]=true := by decide +kernel
def node5677 : Tree := (.branch 5 2 (.branch 3 3 (.branch 2 14 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r674)) (.bad r686)))) (.branch 3 1 (.branch 4 1 .skip (.bad r681)) (.bad r684))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r668)) (.bad r682)) (.bad r685))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r677)) (.bad r655)) (.bad r679)) (.bad r683))) (.branch 7 1 (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 2 15 .skip (.branch 2 16 (.row 1) (.bad r694)))) (.branch 2 15 (.branch 3 1 .skip (.bad r685)) (.bad r692))) (.branch 2 15 (.branch 3 1 (.branch 6 1 .skip (.bad r679)) (.bad r690)) (.bad r693))) (.branch 3 1 (.branch 5 1 (.branch 6 1 .skip (.bad r682)) (.bad r683)) (.bad r691))) (.bad r689)) (.bad r688))) (.bad r687)) (.bad r680))
theorem valid5677 : node5677.valid ![0,0,13,0,0,0,0,0] ![0,0,16,3,2,2,1,1]=true := by decide +kernel
def node5678 : Tree := .branch 2 13 node5676 node5677
theorem valid5678 : node5678.valid ![0,0,12,0,0,0,0,0] ![0,0,16,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5676,valid5677⟩
def node5679 : Tree := (.bad r678)
theorem valid5679 : node5679.valid ![0,0,12,4,0,0,0,0] ![0,0,16,4,2,2,1,1]=true := by decide +kernel
def node5680 : Tree := .branch 3 4 node5678 node5679
theorem valid5680 : node5680.valid ![0,0,12,0,0,0,0,0] ![0,0,16,4,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5678,valid5679⟩
def node5681 : Tree := (.bad r670)
theorem valid5681 : node5681.valid ![0,0,12,0,3,0,0,0] ![0,0,16,4,3,2,1,1]=true := by decide +kernel
def node5682 : Tree := .branch 4 3 node5680 node5681
theorem valid5682 : node5682.valid ![0,0,12,0,0,0,0,0] ![0,0,16,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5680,valid5681⟩
def node5683 : Tree := (.bad r667)
theorem valid5683 : node5683.valid ![0,0,12,0,0,0,0,2] ![0,0,16,4,3,2,1,2]=true := by decide +kernel
def node5684 : Tree := .branch 7 2 node5682 node5683
theorem valid5684 : node5684.valid ![0,0,12,0,0,0,0,0] ![0,0,16,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5682,valid5683⟩
def node5685 : Tree := .branch 2 12 node5675 node5684
theorem valid5685 : node5685.valid ![0,0,11,0,0,0,0,0] ![0,0,16,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5675,valid5684⟩
def node5686 : Tree := (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r656))) (.bad r655))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 2 .skip (.bad r659))) (.branch 4 2 (.branch 7 1 .skip (.bad r632)) (.bad r643))) (.branch 4 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r658)) (.bad r2639))) (.bad r642))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r663)) (.bad r666)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r2642))) (.branch 4 1 (.branch 7 1 (.branch 3 3 .skip (.bad r664)) (.bad r660)) (.bad r2641))) (.branch 6 1 (.branch 7 1 (.branch 3 3 (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r635)) (.bad r662))) (.bad r665)) (.bad r655)) (.bad r645))) (.bad r661)) (.bad r2640)))
theorem valid5686 : node5686.valid ![1,0,11,0,0,0,0,0] ![1,0,11,3,3,2,1,1]=true := by decide +kernel
def node5687 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r642))) (.branch 5 1 (.branch 4 2 .skip (.bad r659)) (.bad r655))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r656)) (.bad r658))) (.bad r643)) (.bad r3610))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.branch 4 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad r663)) (.bad r666)))) (.branch 3 2 (.branch 4 1 .skip (.bad r647)) (.bad r2642))) (.branch 3 2 (.branch 4 1 (.branch 7 1 .skip (.bad r660)) (.bad r2641)) (.bad r3613))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r665)) (.bad r655)) (.bad r645)) (.bad r3612))) (.bad r2640)))
theorem valid5687 : node5687.valid ![2,0,11,0,0,0,0,0] ![2,0,11,3,2,2,1,1]=true := by decide +kernel
def node5688 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r2639)) (.bad r5173)))) (.branch 5 1 (.branch 4 2 .skip (.bad r659)) (.bad r655))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r656)) (.bad r658)) (.bad r5171))) (.bad r643)) (.bad r3610))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r2642))) (.branch 0 4 (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r3613)) (.bad r5174))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r4422))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.bad r666)) (.bad r647)) (.bad r2641)) (.bad r3612))) (.bad r2640)) (.bad r4421)))
theorem valid5688 : node5688.valid ![3,0,11,0,0,0,0,0] ![5,0,11,3,2,2,1,1]=true := by decide +kernel
def node5689 : Tree := .branch 0 3 node5687 node5688
theorem valid5689 : node5689.valid ![2,0,11,0,0,0,0,0] ![5,0,11,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5687,valid5688⟩
def node5690 : Tree := (.bad r3611)
theorem valid5690 : node5690.valid ![2,0,11,0,3,0,0,0] ![5,0,11,3,3,2,1,1]=true := by decide +kernel
def node5691 : Tree := .branch 4 3 node5689 node5690
theorem valid5691 : node5691.valid ![2,0,11,0,0,0,0,0] ![5,0,11,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5689,valid5690⟩
def node5692 : Tree := .branch 0 2 node5686 node5691
theorem valid5692 : node5692.valid ![1,0,11,0,0,0,0,0] ![5,0,11,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5686,valid5691⟩
def node5693 : Tree := (.branch 3 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r642)) (.bad r669)))) (.branch 4 1 (.branch 5 1 .skip (.bad r655)) (.bad r2645))) (.branch 5 1 (.branch 7 1 (.branch 4 2 .skip (.bad r643)) (.bad r668)) (.bad r2644))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 3 2 .skip (.bad r675))) (.branch 3 2 (.branch 7 1 .skip (.bad r660)) (.bad r676))) (.branch 3 2 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r645)) (.bad r677))) (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r647)) (.bad r672)) (.bad r673)) (.bad r2646))) (.bad r671)) (.bad r674)))
theorem valid5693 : node5693.valid ![1,0,12,0,0,0,0,0] ![1,0,12,3,2,2,1,1]=true := by decide +kernel
def node5694 : Tree := (.branch 4 2 (.branch 5 2 (.branch 3 3 (.branch 2 14 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 2 .skip (.branch 7 1 .skip (.bad r675))) (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r685))) (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r679)) (.bad r2648))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r686)) (.bad r681)) (.bad r682)) (.bad r683))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 3 1 (.branch 4 1 (.branch 2 16 .skip (.branch 5 1 .skip (.bad r693))) (.branch 2 15 (.branch 5 1 .skip (.bad r683)) (.bad r2651))) (.branch 2 15 (.branch 5 1 .skip (.bad r690)) (.bad r2652))) (.bad r2650)) (.bad r688)) (.bad r2649))) (.bad r687)) (.bad r680)) (.bad r2647))
theorem valid5694 : node5694.valid ![1,0,13,0,0,0,0,0] ![1,0,16,3,2,2,1,1]=true := by decide +kernel
def node5695 : Tree := .branch 2 13 node5693 node5694
theorem valid5695 : node5695.valid ![1,0,12,0,0,0,0,0] ![1,0,16,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5693,valid5694⟩
def node5696 : Tree := (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 1 .skip (.bad r674))) (.branch 3 1 (.branch 4 1 .skip (.bad r2645)) (.bad r3616))) (.branch 4 1 (.branch 7 1 (.branch 3 2 .skip (.bad r676)) (.bad r668)) (.bad r3615))) (.branch 6 1 (.branch 7 1 (.branch 3 2 (.branch 4 1 .skip (.branch 3 1 (.branch 4 2 .skip (.bad r669)) (.bad r673))) (.bad r677)) (.bad r655)) (.bad r2644))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 2 15 .skip (.branch 3 1 .skip (.bad r2652))) (.branch 2 14 (.branch 3 1 .skip (.bad r684)) (.bad r688))) (.branch 2 14 (.branch 3 1 (.branch 7 1 .skip (.bad r668)) (.bad r685)) (.bad r2649))) (.branch 2 14 (.branch 3 1 (.branch 6 1 (.branch 7 1 .skip (.bad r655)) (.bad r679)) (.bad r2648)) (.bad r3619))) (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad r681)) (.bad r682)) (.bad r683)) (.bad r3618))) (.bad r2647)))
theorem valid5696 : node5696.valid ![2,0,12,0,0,0,0,0] ![2,0,15,2,2,1,1,1]=true := by decide +kernel
def node5697 : Tree := (.branch 2 13 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 1 .skip (.branch 4 1 .skip (.branch 3 2 (.branch 4 2 .skip (.bad r674)) (.bad r2646)))) (.branch 0 4 (.branch 3 1 (.branch 4 1 .skip (.bad r2645)) (.bad r3616)) (.bad r5176))) (.branch 3 1 (.branch 4 1 (.branch 7 1 .skip (.bad r668)) (.bad r3615)) (.bad r4424))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 2 .skip (.bad r677)) (.bad r655)) (.bad r2644)) (.bad r4423))) (.branch 7 1 (.branch 3 2 (.branch 4 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 2 14 .skip (.bad r2649))) (.branch 2 14 (.branch 6 1 .skip (.bad r679)) (.bad r3619))) (.branch 2 14 (.branch 5 1 (.branch 6 1 .skip (.bad r682)) (.bad r683)) (.bad r4427))) (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 2 15 .skip (.bad r2652)) (.bad r685)) (.bad r2648)) (.bad r3618))) (.bad r2647)) (.bad r4426)) (.bad r4425)))
theorem valid5697 : node5697.valid ![3,0,12,0,0,0,0,0] ![5,0,15,2,2,1,1,1]=true := by decide +kernel
def node5698 : Tree := .branch 0 3 node5696 node5697
theorem valid5698 : node5698.valid ![2,0,12,0,0,0,0,0] ![5,0,15,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5696,valid5697⟩
def node5699 : Tree := (.bad r3620)
theorem valid5699 : node5699.valid ![2,0,16,0,0,0,0,0] ![5,0,16,2,2,1,1,1]=true := by decide +kernel
def node5700 : Tree := .branch 2 16 node5698 node5699
theorem valid5700 : node5700.valid ![2,0,12,0,0,0,0,0] ![5,0,16,2,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5698,valid5699⟩
def node5701 : Tree := (.bad r3617)
theorem valid5701 : node5701.valid ![2,0,12,3,0,0,0,0] ![5,0,16,3,2,1,1,1]=true := by decide +kernel
def node5702 : Tree := .branch 3 3 node5700 node5701
theorem valid5702 : node5702.valid ![2,0,12,0,0,0,0,0] ![5,0,16,3,2,1,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5700,valid5701⟩
def node5703 : Tree := (.bad r3614)
theorem valid5703 : node5703.valid ![2,0,12,0,0,2,0,0] ![5,0,16,3,2,2,1,1]=true := by decide +kernel
def node5704 : Tree := .branch 5 2 node5702 node5703
theorem valid5704 : node5704.valid ![2,0,12,0,0,0,0,0] ![5,0,16,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5702,valid5703⟩
def node5705 : Tree := .branch 0 2 node5695 node5704
theorem valid5705 : node5705.valid ![1,0,12,0,0,0,0,0] ![5,0,16,3,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5695,valid5704⟩
def node5706 : Tree := (.bad r670)
theorem valid5706 : node5706.valid ![1,0,12,0,3,0,0,0] ![5,0,16,3,3,2,1,1]=true := by decide +kernel
def node5707 : Tree := .branch 4 3 node5705 node5706
theorem valid5707 : node5707.valid ![1,0,12,0,0,0,0,0] ![5,0,16,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5705,valid5706⟩
def node5708 : Tree := .branch 2 12 node5692 node5707
theorem valid5708 : node5708.valid ![1,0,11,0,0,0,0,0] ![5,0,16,3,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5692,valid5707⟩
def node5709 : Tree := (.bad r2643)
theorem valid5709 : node5709.valid ![1,0,11,4,0,0,0,0] ![5,0,16,4,3,2,1,1]=true := by decide +kernel
def node5710 : Tree := .branch 3 4 node5708 node5709
theorem valid5710 : node5710.valid ![1,0,11,0,0,0,0,0] ![5,0,16,4,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid5708,valid5709⟩
def node5711 : Tree := (.bad r2635)
theorem valid5711 : node5711.valid ![1,0,11,0,0,0,0,2] ![5,0,16,4,3,2,1,2]=true := by decide +kernel
def node5712 : Tree := .branch 7 2 node5710 node5711
theorem valid5712 : node5712.valid ![1,0,11,0,0,0,0,0] ![5,0,16,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5710,valid5711⟩
def node5713 : Tree := .branch 0 1 node5685 node5712
theorem valid5713 : node5713.valid ![0,0,11,0,0,0,0,0] ![5,0,16,4,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5685,valid5712⟩
def node5714 : Tree := (.bad r657)
theorem valid5714 : node5714.valid ![0,0,11,0,0,3,0,0] ![5,0,16,4,3,3,1,2]=true := by decide +kernel
def node5715 : Tree := .branch 5 3 node5713 node5714
theorem valid5715 : node5715.valid ![0,0,11,0,0,0,0,0] ![5,0,16,4,3,3,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5713,valid5714⟩
def node5716 : Tree := (.bad r654)
theorem valid5716 : node5716.valid ![0,0,11,0,0,0,2,0] ![5,0,16,4,3,3,2,2]=true := by decide +kernel
def node5717 : Tree := .branch 6 2 node5715 node5716
theorem valid5717 : node5717.valid ![0,0,11,0,0,0,0,0] ![5,0,16,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5715,valid5716⟩
def node5718 : Tree := .branch 2 11 node5674 node5717
theorem valid5718 : node5718.valid ![0,0,10,0,0,0,0,0] ![5,0,16,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5674,valid5717⟩
def node5719 : Tree := (.bad r653)
theorem valid5719 : node5719.valid ![0,0,10,5,0,0,0,0] ![5,0,16,5,3,3,2,2]=true := by decide +kernel
def node5720 : Tree := .branch 3 5 node5718 node5719
theorem valid5720 : node5720.valid ![0,0,10,0,0,0,0,0] ![5,0,16,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5718,valid5719⟩
def node5721 : Tree := .branch 2 10 node5653 node5720
theorem valid5721 : node5721.valid ![0,0,9,0,0,0,0,0] ![5,0,16,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5653,valid5720⟩
def node5722 : Tree := (.bad r641)
theorem valid5722 : node5722.valid ![0,0,9,6,0,0,0,0] ![5,0,16,6,3,3,2,2]=true := by decide +kernel
def node5723 : Tree := .branch 3 6 node5721 node5722
theorem valid5723 : node5723.valid ![0,0,9,0,0,0,0,0] ![5,0,16,6,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5721,valid5722⟩
def node5724 : Tree := (.bad r633)
theorem valid5724 : node5724.valid ![0,0,9,0,4,0,0,0] ![5,0,16,6,4,3,2,2]=true := by decide +kernel
def node5725 : Tree := .branch 4 4 node5723 node5724
theorem valid5725 : node5725.valid ![0,0,9,0,0,0,0,0] ![5,0,16,6,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5723,valid5724⟩
def node5726 : Tree := (.bad r633)
theorem valid5726 : node5726.valid ![0,0,9,0,5,0,0,0] ![5,0,16,6,5,3,2,2]=true := by decide +kernel
def node5727 : Tree := .branch 4 5 node5725 node5726
theorem valid5727 : node5727.valid ![0,0,9,0,0,0,0,0] ![5,0,16,6,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5725,valid5726⟩
def node5728 : Tree := (.bad r627)
theorem valid5728 : node5728.valid ![0,0,9,0,0,0,3,0] ![5,0,16,6,5,3,3,2]=true := by decide +kernel
def node5729 : Tree := .branch 6 3 node5727 node5728
theorem valid5729 : node5729.valid ![0,0,9,0,0,0,0,0] ![5,0,16,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5727,valid5728⟩
def node5730 : Tree := .branch 2 9 node5636 node5729
theorem valid5730 : node5730.valid ![0,0,8,0,0,0,0,0] ![5,0,16,6,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5636,valid5729⟩
def node5731 : Tree := (.bad r626)
theorem valid5731 : node5731.valid ![0,0,8,7,0,0,0,0] ![5,0,16,7,5,3,3,2]=true := by decide +kernel
def node5732 : Tree := .branch 3 7 node5730 node5731
theorem valid5732 : node5732.valid ![0,0,8,0,0,0,0,0] ![5,0,16,7,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5730,valid5731⟩
def node5733 : Tree := (.bad r606)
theorem valid5733 : node5733.valid ![0,0,8,0,0,4,0,0] ![5,0,16,7,5,4,3,2]=true := by decide +kernel
def node5734 : Tree := .branch 5 4 node5732 node5733
theorem valid5734 : node5734.valid ![0,0,8,0,0,0,0,0] ![5,0,16,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5732,valid5733⟩
def node5735 : Tree := .branch 2 8 node5593 node5734
theorem valid5735 : node5735.valid ![0,0,7,0,0,0,0,0] ![5,0,16,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5593,valid5734⟩
def node5736 : Tree := (.bad r568)
theorem valid5736 : node5736.valid ![0,0,7,0,0,0,0,3] ![5,0,16,7,5,4,3,3]=true := by decide +kernel
def node5737 : Tree := .branch 7 3 node5735 node5736
theorem valid5737 : node5737.valid ![0,0,7,0,0,0,0,0] ![5,0,16,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5735,valid5736⟩
def node5738 : Tree := .branch 2 7 node5540 node5737
theorem valid5738 : node5738.valid ![0,0,6,0,0,0,0,0] ![5,0,16,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5540,valid5737⟩
def node5739 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r286))) (.bad r353))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r474))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r782))) (.bad r475)) (.bad r781))) (.bad r354)) (.bad r525))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r784))) (.bad r528))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r479))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r787))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r484)) (.bad r533)) (.bad r534))) (.bad r532)) (.bad r786))) (.bad r531)) (.bad r785))) (.bad r529)) (.bad r419)) (.bad r783)))
theorem valid5739 : node5739.valid ![0,1,6,0,0,0,0,0] ![0,1,6,0,5,4,3,3]=true := by decide +kernel
def node5740 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r417))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r418))) (.bad r782))) (.bad r475)) (.bad r781))) (.bad r354)) (.bad r525))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r286)) (.bad r353))) (.bad r416)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r782)) (.bad r3665))) (.bad r475)) (.bad r781))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r417)) (.bad r474)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r782))) (.branch 5 3 (.branch 7 1 .skip (.bad r526)) (.bad r3665))) (.bad r475)) (.bad r781)))) (.bad r354)) (.bad r525))))
theorem valid5740 : node5740.valid ![1,1,6,0,0,0,0,0] ![5,1,6,0,0,4,3,3]=true := by decide +kernel
def node5741 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r527))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r420)) (.bad r478)))) (.branch 6 1 (.branch 5 3 .skip (.bad r421)) (.bad r784))) (.bad r528))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r359)) (.bad r423))) (.bad r480))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r427))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r787))) (.branch 4 4 (.branch 7 1 .skip (.bad r533)) (.bad r2671))) (.bad r532)) (.bad r786))) (.bad r531)) (.bad r785)))
theorem valid5741 : node5741.valid ![1,1,6,0,1,0,0,0] ![1,1,6,0,5,3,2,2]=true := by decide +kernel
def node5742 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r477))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r478))) (.bad r3667))) (.bad r528)) (.bad r3666))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r477)) (.bad r527)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3667))) (.branch 7 1 (.branch 5 3 .skip (.bad r478)) (.bad r784))) (.bad r528)) (.bad r3666))))
theorem valid5742 : node5742.valid ![2,1,6,0,1,0,0,0] ![5,1,6,0,1,3,2,2]=true := by decide +kernel
def node5743 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r3668))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r535))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r787))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r533)) (.bad r534)) (.bad r2671))) (.bad r532)) (.bad r786))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r479)) (.bad r530)))) (.branch 6 1 (.branch 5 2 .skip (.bad r480)) (.bad r3668))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r6364))) (.bad r535))) (.branch 4 4 (.branch 7 1 .skip (.bad r481)) (.bad r787))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r533)) (.bad r534)) (.bad r2671))) (.bad r532)) (.bad r786)))) (.bad r531)) (.bad r785))
theorem valid5743 : node5743.valid ![2,1,6,0,2,0,0,0] ![5,1,6,0,5,3,2,2]=true := by decide +kernel
def node5744 : Tree := .branch 4 2 node5742 node5743
theorem valid5744 : node5744.valid ![2,1,6,0,1,0,0,0] ![5,1,6,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5742,valid5743⟩
def node5745 : Tree := .branch 0 2 node5741 node5744
theorem valid5745 : node5745.valid ![1,1,6,0,1,0,0,0] ![5,1,6,0,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5741,valid5744⟩
def node5746 : Tree := (.bad r529)
theorem valid5746 : node5746.valid ![1,1,6,0,1,4,0,0] ![5,1,6,0,5,4,2,2]=true := by decide +kernel
def node5747 : Tree := .branch 5 4 node5745 node5746
theorem valid5747 : node5747.valid ![1,1,6,0,1,0,0,0] ![5,1,6,0,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5745,valid5746⟩
def node5748 : Tree := (.bad r419)
theorem valid5748 : node5748.valid ![1,1,6,0,1,0,0,3] ![5,1,6,0,5,4,2,3]=true := by decide +kernel
def node5749 : Tree := .branch 7 3 node5747 node5748
theorem valid5749 : node5749.valid ![1,1,6,0,1,0,0,0] ![5,1,6,0,5,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5747,valid5748⟩
def node5750 : Tree := (.bad r783)
theorem valid5750 : node5750.valid ![1,1,6,0,1,0,3,0] ![5,1,6,0,5,4,3,3]=true := by decide +kernel
def node5751 : Tree := .branch 6 3 node5749 node5750
theorem valid5751 : node5751.valid ![1,1,6,0,1,0,0,0] ![5,1,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5749,valid5750⟩
def node5752 : Tree := .branch 4 1 node5740 node5751
theorem valid5752 : node5752.valid ![1,1,6,0,0,0,0,0] ![5,1,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5740,valid5751⟩
def node5753 : Tree := .branch 0 1 node5739 node5752
theorem valid5753 : node5753.valid ![0,1,6,0,0,0,0,0] ![5,1,6,0,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5739,valid5752⟩
def node5754 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r788))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r486))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r429)) (.bad r789))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r541))) (.bad r540))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r493)) (.bad r546)))) (.branch 4 3 (.branch 5 1 .skip (.bad r545)) (.bad r792))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r495)) (.bad r543)) (.bad r791))) (.bad r490)) (.bad r544))) (.bad r488)) (.bad r790)))
theorem valid5754 : node5754.valid ![0,1,6,1,0,0,0,0] ![0,1,6,1,4,3,3,2]=true := by decide +kernel
def node5755 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r788))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r367)) (.bad r430))) (.bad r487))) (.bad r429)) (.bad r789))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r370)) (.bad r431)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r432)) (.bad r489)) (.bad r541))) (.bad r540))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r546)) (.bad r545)) (.bad r791))) (.bad r490)) (.bad r544)) (.bad r2672))) (.bad r488)) (.bad r790)))
theorem valid5755 : node5755.valid ![1,1,6,1,0,0,0,0] ![1,1,6,1,4,3,3,2]=true := by decide +kernel
def node5756 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r788))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r3670))) (.bad r789))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r537)) (.bad r788)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r486)) (.bad r538)))) (.branch 6 1 (.branch 5 3 .skip (.bad r487)) (.bad r3670))) (.bad r789))))
theorem valid5756 : node5756.valid ![2,1,6,1,0,0,0,0] ![5,1,6,1,0,3,2,2]=true := by decide +kernel
def node5757 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489))) (.bad r541))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r494))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r546)) (.bad r545)) (.bad r791))) (.bad r544)) (.bad r2672))) (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r540)) (.bad r542)))) (.branch 5 2 (.branch 6 1 .skip (.branch 0 4 (.branch 5 1 (.branch 6 2 .skip (.bad r431)) (.bad r489)) (.bad r5228))) (.bad r541))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r792))) (.branch 4 3 (.branch 7 1 .skip (.bad r543)) (.bad r2673))) (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 4 4 (.branch 0 5 .skip (.bad r6368)) (.bad r546))) (.bad r545)) (.bad r791))) (.bad r544)) (.bad r2672)))) (.bad r790)) (.bad r3671))
theorem valid5757 : node5757.valid ![2,1,6,1,1,0,0,0] ![5,1,6,1,4,3,2,2]=true := by decide +kernel
def node5758 : Tree := .branch 4 1 node5756 node5757
theorem valid5758 : node5758.valid ![2,1,6,1,0,0,0,0] ![5,1,6,1,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid5756,valid5757⟩
def node5759 : Tree := (.bad r3669)
theorem valid5759 : node5759.valid ![2,1,6,1,0,0,3,0] ![5,1,6,1,4,3,3,2]=true := by decide +kernel

end
end Profile61

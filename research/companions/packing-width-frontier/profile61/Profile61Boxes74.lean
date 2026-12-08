import Profile61Boxes15
import Profile61Boxes27
import Profile61Boxes38
import Profile61Boxes48
import Profile61Boxes55
import Profile61Boxes60
import Profile61Boxes63
import Profile61Boxes66
import Profile61Boxes68
import Profile61Boxes70
import Profile61Boxes71
import Profile61Boxes72
import Profile61Boxes73
import Profile61Rows1
import Profile61Rows10
import Profile61Rows2
import Profile61Rows3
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
def node6660 : Tree := (.bad r1632)
theorem valid6660 : node6660.valid ![0,5,8,4,0,0,0,0] ![5,10,13,4,3,2,2,1]=true := by decide +kernel
def node6661 : Tree := .branch 3 4 node6659 node6660
theorem valid6661 : node6661.valid ![0,5,8,0,0,0,0,0] ![5,10,13,4,3,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6659,valid6660⟩
def node6662 : Tree := (.bad r1415)
theorem valid6662 : node6662.valid ![0,5,8,0,0,3,0,0] ![5,10,13,4,3,3,2,1]=true := by decide +kernel
def node6663 : Tree := .branch 5 3 node6661 node6662
theorem valid6663 : node6663.valid ![0,5,8,0,0,0,0,0] ![5,10,13,4,3,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid6661,valid6662⟩
def node6664 : Tree := (.bad r1622)
theorem valid6664 : node6664.valid ![0,5,8,0,0,0,0,2] ![5,10,13,4,3,3,2,2]=true := by decide +kernel
def node6665 : Tree := .branch 7 2 node6663 node6664
theorem valid6665 : node6665.valid ![0,5,8,0,0,0,0,0] ![5,10,13,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6663,valid6664⟩
def node6666 : Tree := .branch 2 8 node6580 node6665
theorem valid6666 : node6666.valid ![0,5,7,0,0,0,0,0] ![5,10,13,4,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6580,valid6665⟩
def node6667 : Tree := (.bad r1621)
theorem valid6667 : node6667.valid ![0,5,7,5,0,0,0,0] ![5,10,13,5,3,3,2,2]=true := by decide +kernel
def node6668 : Tree := .branch 3 5 node6666 node6667
theorem valid6668 : node6668.valid ![0,5,7,0,0,0,0,0] ![5,10,13,5,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6666,valid6667⟩
def node6669 : Tree := (.bad r1612)
theorem valid6669 : node6669.valid ![0,5,7,0,4,0,0,0] ![5,10,13,5,4,3,2,2]=true := by decide +kernel
def node6670 : Tree := .branch 4 4 node6668 node6669
theorem valid6670 : node6670.valid ![0,5,7,0,0,0,0,0] ![5,10,13,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6668,valid6669⟩
def node6671 : Tree := .branch 1 5 node6523 node6670
theorem valid6671 : node6671.valid ![0,4,7,0,0,0,0,0] ![5,10,13,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6523,valid6670⟩
def node6672 : Tree := (.bad r1447)
theorem valid6672 : node6672.valid ![0,4,14,0,0,0,0,0] ![5,10,14,5,4,3,2,2]=true := by decide +kernel
def node6673 : Tree := .branch 2 14 node6671 node6672
theorem valid6673 : node6673.valid ![0,4,7,0,0,0,0,0] ![5,10,14,5,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6671,valid6672⟩
def node6674 : Tree := (.bad r1397)
theorem valid6674 : node6674.valid ![0,4,7,0,0,0,3,0] ![5,10,14,5,4,3,3,2]=true := by decide +kernel
def node6675 : Tree := .branch 6 3 node6673 node6674
theorem valid6675 : node6675.valid ![0,4,7,0,0,0,0,0] ![5,10,14,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6673,valid6674⟩
def node6676 : Tree := .branch 1 4 node6432 node6675
theorem valid6676 : node6676.valid ![0,3,7,0,0,0,0,0] ![5,10,14,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6432,valid6675⟩
def node6677 : Tree := (.bad r1242)
theorem valid6677 : node6677.valid ![0,3,15,0,0,0,0,0] ![5,10,15,5,4,3,3,2]=true := by decide +kernel
def node6678 : Tree := .branch 2 15 node6676 node6677
theorem valid6678 : node6678.valid ![0,3,7,0,0,0,0,0] ![5,10,15,5,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6676,valid6677⟩
def node6679 : Tree := (.bad r1209)
theorem valid6679 : node6679.valid ![0,3,7,6,0,0,0,0] ![5,10,15,6,4,3,3,2]=true := by decide +kernel
def node6680 : Tree := .branch 3 6 node6678 node6679
theorem valid6680 : node6680.valid ![0,3,7,0,0,0,0,0] ![5,10,15,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6678,valid6679⟩
def node6681 : Tree := .branch 1 3 node6321 node6680
theorem valid6681 : node6681.valid ![0,2,7,0,0,0,0,0] ![5,10,15,6,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6321,valid6680⟩
def node6682 : Tree := (.bad r814)
theorem valid6682 : node6682.valid ![0,2,7,7,0,0,0,0] ![5,10,15,7,4,3,3,2]=true := by decide +kernel
def node6683 : Tree := .branch 3 7 node6681 node6682
theorem valid6683 : node6683.valid ![0,2,7,0,0,0,0,0] ![5,10,15,7,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6681,valid6682⟩
def node6684 : Tree := (.bad r801)
theorem valid6684 : node6684.valid ![0,2,7,0,0,4,0,0] ![5,10,15,7,4,4,3,2]=true := by decide +kernel
def node6685 : Tree := .branch 5 4 node6683 node6684
theorem valid6685 : node6685.valid ![0,2,7,0,0,0,0,0] ![5,10,15,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6683,valid6684⟩
def node6686 : Tree := .branch 2 7 node6186 node6685
theorem valid6686 : node6686.valid ![0,2,6,0,0,0,0,0] ![5,10,15,7,4,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6186,valid6685⟩
def node6687 : Tree := (.bad r993)
theorem valid6687 : node6687.valid ![0,2,6,0,5,0,0,0] ![5,10,15,7,5,4,3,2]=true := by decide +kernel
def node6688 : Tree := .branch 4 5 node6686 node6687
theorem valid6688 : node6688.valid ![0,2,6,0,0,0,0,0] ![5,10,15,7,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid6686,valid6687⟩
def node6689 : Tree := (.bad r988)
theorem valid6689 : node6689.valid ![0,2,6,0,0,0,0,3] ![5,10,15,7,5,4,3,3]=true := by decide +kernel
def node6690 : Tree := .branch 7 3 node6688 node6689
theorem valid6690 : node6690.valid ![0,2,6,0,0,0,0,0] ![5,10,15,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6688,valid6689⟩
def node6691 : Tree := .branch 1 2 node5955 node6690
theorem valid6691 : node6691.valid ![0,1,6,0,0,0,0,0] ![5,10,15,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5955,valid6690⟩
def node6692 : Tree := (.bad r866)
theorem valid6692 : node6692.valid ![0,1,16,0,0,0,0,0] ![5,10,16,7,5,4,3,3]=true := by decide +kernel
def node6693 : Tree := .branch 2 16 node6691 node6692
theorem valid6693 : node6693.valid ![0,1,6,0,0,0,0,0] ![5,10,16,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6691,valid6692⟩
def node6694 : Tree := .branch 1 1 node5738 node6693
theorem valid6694 : node6694.valid ![0,0,6,0,0,0,0,0] ![5,10,16,7,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5738,valid6693⟩
def node6695 : Tree := (.bad r536)
theorem valid6695 : node6695.valid ![0,0,6,0,6,0,0,0] ![5,10,16,7,6,4,3,3]=true := by decide +kernel
def node6696 : Tree := .branch 4 6 node6694 node6695
theorem valid6696 : node6696.valid ![0,0,6,0,0,0,0,0] ![5,10,16,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6694,valid6695⟩
def node6697 : Tree := .branch 2 6 node5483 node6696
theorem valid6697 : node6697.valid ![0,0,5,0,0,0,0,0] ![5,10,16,7,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid5483,valid6696⟩
def node6698 : Tree := (.bad r524)
theorem valid6698 : node6698.valid ![0,0,5,8,0,0,0,0] ![5,10,16,8,6,4,3,3]=true := by decide +kernel
def node6699 : Tree := .branch 3 8 node6697 node6698
theorem valid6699 : node6699.valid ![0,0,5,0,0,0,0,0] ![5,10,16,8,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6697,valid6698⟩
def node6700 : Tree := (.bad r524)
theorem valid6700 : node6700.valid ![0,0,5,9,0,0,0,0] ![5,10,16,9,6,4,3,3]=true := by decide +kernel
def node6701 : Tree := .branch 3 9 node6699 node6700
theorem valid6701 : node6701.valid ![0,0,5,0,0,0,0,0] ![5,10,16,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6699,valid6700⟩
def node6702 : Tree := (.bad r476)
theorem valid6702 : node6702.valid ![0,0,5,0,0,5,0,0] ![5,10,16,9,6,5,3,3]=true := by decide +kernel
def node6703 : Tree := .branch 5 5 node6701 node6702
theorem valid6703 : node6703.valid ![0,0,5,0,0,0,0,0] ![5,10,16,9,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6701,valid6702⟩
def node6704 : Tree := (.bad r473)
theorem valid6704 : node6704.valid ![0,0,5,0,0,0,4,0] ![5,10,16,9,6,5,4,3]=true := by decide +kernel
def node6705 : Tree := .branch 6 4 node6703 node6704
theorem valid6705 : node6705.valid ![0,0,5,0,0,0,0,0] ![5,10,16,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6703,valid6704⟩
def node6706 : Tree := .branch 2 5 node4988 node6705
theorem valid6706 : node6706.valid ![0,0,4,0,0,0,0,0] ![5,10,16,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4988,valid6705⟩
def node6707 : Tree := (.bad r472)
theorem valid6707 : node6707.valid ![0,0,4,10,0,0,0,0] ![5,10,16,10,6,5,4,3]=true := by decide +kernel
def node6708 : Tree := .branch 3 10 node6706 node6707
theorem valid6708 : node6708.valid ![0,0,4,0,0,0,0,0] ![5,10,16,10,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6706,valid6707⟩
def node6709 : Tree := (.bad r428)
theorem valid6709 : node6709.valid ![0,0,4,0,7,0,0,0] ![5,10,16,10,7,5,4,3]=true := by decide +kernel
def node6710 : Tree := .branch 4 7 node6708 node6709
theorem valid6710 : node6710.valid ![0,0,4,0,0,0,0,0] ![5,10,16,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6708,valid6709⟩
def node6711 : Tree := .branch 2 4 node4323 node6710
theorem valid6711 : node6711.valid ![0,0,3,0,0,0,0,0] ![5,10,16,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid4323,valid6710⟩
def node6712 : Tree := .branch 2 3 node3500 node6711
theorem valid6712 : node6712.valid ![0,0,2,0,0,0,0,0] ![5,10,16,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid3500,valid6711⟩
def node6713 : Tree := .branch 2 2 node2497 node6712
theorem valid6713 : node6713.valid ![0,0,1,0,0,0,0,0] ![5,10,16,10,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2497,valid6712⟩
def node6714 : Tree := (.bad r285)
theorem valid6714 : node6714.valid ![0,0,1,11,0,0,0,0] ![5,10,16,11,7,5,4,3]=true := by decide +kernel
def node6715 : Tree := .branch 3 11 node6713 node6714
theorem valid6715 : node6715.valid ![0,0,1,0,0,0,0,0] ![5,10,16,11,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6713,valid6714⟩
def node6716 : Tree := (.bad r223)
theorem valid6716 : node6716.valid ![0,0,1,0,8,0,0,0] ![5,10,16,11,8,5,4,3]=true := by decide +kernel
def node6717 : Tree := .branch 4 8 node6715 node6716
theorem valid6717 : node6717.valid ![0,0,1,0,0,0,0,0] ![5,10,16,11,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6715,valid6716⟩
def node6718 : Tree := (.bad r210)
theorem valid6718 : node6718.valid ![0,0,1,0,0,6,0,0] ![5,10,16,11,8,6,4,3]=true := by decide +kernel
def node6719 : Tree := .branch 5 6 node6717 node6718
theorem valid6719 : node6719.valid ![0,0,1,0,0,0,0,0] ![5,10,16,11,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid6717,valid6718⟩
def node6720 : Tree := (.bad r206)
theorem valid6720 : node6720.valid ![0,0,1,0,0,0,0,4] ![5,10,16,11,8,6,4,4]=true := by decide +kernel
def node6721 : Tree := .branch 7 4 node6719 node6720
theorem valid6721 : node6721.valid ![0,0,1,0,0,0,0,0] ![5,10,16,11,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid6719,valid6720⟩
def node6722 : Tree := .branch 2 1 node1368 node6721
theorem valid6722 : node6722.valid ![0,0,0,0,0,0,0,0] ![5,10,16,11,8,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1368,valid6721⟩

end
end Profile61

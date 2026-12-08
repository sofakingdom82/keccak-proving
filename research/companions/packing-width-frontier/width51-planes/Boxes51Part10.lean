import Bounds51
import Boxes51Part9
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node434 : Tree 2893 209 := (.branch 10 1 (.branch 4 1 (.branch 5 1 (.branch 2 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 153))) (.branch 6 1 (.branch 7 1 .skip (.bad 627)) (.bad 696))) (.branch 6 1 (.branch 7 1 (.branch 2 2 .skip (.branch 0 3 (.branch 2 3 .skip (.bad 604)) (.bad 713))) (.bad 681)) (.bad 679))) (.branch 6 1 (.branch 2 3 (.branch 7 1 (.branch 2 1 .skip (.branch 5 1 .skip (.bad 628))) (.bad 685)) (.bad 705)) (.bad 703))) (.bad 707))
theorem node434_ok : node434.valid bad endpoint (put (put (put (put lower 1 8) 0 1) 0 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0) 4 1) 2 3)=true := by decide +kernel

def node432 : Tree 2893 209 := .branch 8 1 node433 node434
theorem node432_ok : node432.valid bad endpoint (put (put (put lower 1 8) 0 1) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0) 4 1) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node433_ok,node434_ok⟩

def node428 : Tree 2893 209 := .branch 0 2 node429 node432
theorem node428_ok : node428.valid bad endpoint (put (put lower 1 8) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0) 4 1) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node429_ok,node432_ok⟩

def node435 : Tree 2893 209 := (.branch 10 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 8 1 .skip (.branch 0 3 (.branch 7 1 .skip (.bad 478)) (.bad 714))) (.branch 7 1 (.branch 8 1 .skip (.bad 456)) (.bad 605))) (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.bad 604)) (.bad 297)) (.bad 693))) (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.bad 444)) (.bad 697)) (.bad 692)) (.bad 715))) (.bad 699))
theorem node435_ok : node435.valid bad endpoint (put (put (put lower 1 8) 0 1) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0) 4 1)=true := by decide +kernel

def node427 : Tree 2893 209 := .branch 2 4 node428 node435
theorem node427_ok : node427.valid bad endpoint (put (put lower 1 8) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node428_ok,node435_ok⟩

def node436 : Tree 2893 209 := (.branch 8 1 (.branch 2 4 (.branch 10 1 (.branch 5 1 (.branch 2 2 (.branch 7 1 .skip (.branch 6 1 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 718))) (.bad 594))) (.branch 6 1 (.branch 7 1 .skip (.bad 607)) (.bad 717))) (.branch 6 1 (.branch 7 1 (.branch 2 2 .skip (.branch 0 2 (.branch 2 3 .skip (.bad 694)) (.bad 719))) (.bad 593)) (.bad 618))) (.bad 700)) (.branch 0 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 .skip (.bad 207)) (.bad 292)) (.bad 290)) (.bad 291)) (.bad 716))) (.branch 2 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 .skip (.bad 164)) (.bad 173)) (.bad 170)) (.bad 592)) (.bad 687)))
theorem node436_ok : node436.valid bad endpoint (put (put (put lower 1 8) 0 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0)=true := by decide +kernel

def node426 : Tree 2893 209 := .branch 4 2 node427 node436
theorem node426_ok : node426.valid bad endpoint (put (put lower 1 8) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node427_ok,node436_ok⟩

def node437 : Tree 2893 209 := (.branch 7 1 (.branch 8 1 (.branch 4 2 (.branch 2 4 (.branch 10 1 (.branch 4 1 (.branch 2 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 680))) (.branch 5 1 (.branch 6 1 .skip (.bad 626)) (.bad 695))) (.branch 5 1 (.branch 6 1 (.branch 0 3 (.branch 2 3 .skip (.bad 610)) (.branch 2 2 .skip (.bad 723))) (.bad 683)) (.bad 722))) (.bad 701)) (.branch 0 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 10 1 .skip (.bad 201)) (.bad 553)) (.bad 566)) (.bad 610)) (.bad 720))) (.branch 2 1 (.branch 5 1 (.branch 6 1 (.branch 10 1 .skip (.bad 165)) (.bad 168)) (.bad 167)) (.bad 619))) (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 10 1 .skip (.bad 181)) (.bad 156)) (.bad 146)) (.bad 163)) (.bad 689))) (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 8 1 (.branch 10 1 .skip (.bad 180)) (.bad 178)) (.bad 154)) (.bad 144)) (.bad 686)) (.bad 721)))
theorem node437_ok : node437.valid bad endpoint (put (put (put lower 1 8) 0 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4)=true := by decide +kernel

def node425 : Tree 2893 209 := .branch 9 1 node426 node437
theorem node425_ok : node425.valid bad endpoint (put (put lower 1 8) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node426_ok,node437_ok⟩

def node415 : Tree 2893 209 := .branch 0 1 node416 node425
theorem node415_ok : node415.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node416_ok,node425_ok⟩

def node438 : Tree 2893 209 := (.branch 8 1 (.branch 9 1 (.branch 4 2 (.branch 7 1 (.branch 10 1 (.branch 5 1 (.branch 6 1 .skip (.branch 0 2 (.branch 4 1 .skip (.bad 663)) (.bad 725))) (.branch 0 3 (.branch 6 1 (.branch 4 1 .skip (.branch 0 1 (.row 45) (.bad 664))) (.bad 288)) (.bad 726))) (.bad 284)) (.branch 0 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 10 1 .skip (.bad 208)) (.bad 293)) (.bad 297)) (.bad 295)) (.bad 724))) (.bad 675)) (.bad 678)) (.bad 677))
theorem node438_ok : node438.valid bad endpoint (put (put lower 1 8) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5)=true := by decide +kernel

def node414 : Tree 2893 209 := .branch 2 5 node415 node438
theorem node414_ok : node414.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node415_ok,node438_ok⟩

def node439 : Tree 2893 209 := (.branch 5 1 (.branch 6 1 (.branch 8 1 (.branch 9 1 (.branch 4 2 (.branch 4 1 (.branch 7 1 (.branch 10 1 .skip (.bad 284)) (.branch 0 1 (.branch 10 1 (.row 46) (.bad 208)) (.bad 666))) (.branch 0 1 (.branch 7 1 (.branch 10 1 .skip (.bad 212)) (.bad 295)) (.bad 727))) (.bad 675)) (.bad 542)) (.bad 588)) (.bad 674)) (.bad 676))
theorem node439_ok : node439.valid bad endpoint (put (put lower 1 8) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6)=true := by decide +kernel

def node413 : Tree 2893 209 := .branch 2 6 node414 node439
theorem node413_ok : node413.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node414_ok,node439_ok⟩

def node440 : Tree 2893 209 := (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 4 2 (.branch 0 3 (.branch 10 1 (.branch 4 1 .skip (.branch 0 1 (.row 47) (.bad 668))) (.bad 272)) (.bad 673)) (.bad 299)) (.bad 542)) (.bad 433)) (.bad 300)) (.bad 674)) (.bad 587))
theorem node440_ok : node440.valid bad endpoint (put (put lower 1 8) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7)=true := by decide +kernel

def node412 : Tree 2893 209 := .branch 2 7 node413 node440
theorem node412_ok : node412.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node413_ok,node440_ok⟩

def node441 : Tree 2893 209 := (.bad 143)
theorem node441_ok : node441.valid bad endpoint (put (put lower 1 8) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1)=true := by decide +kernel

def node411 : Tree 2893 209 := .branch 2 8 node412 node441
theorem node411_ok : node411.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node412_ok,node441_ok⟩

def node442 : Tree 2893 209 := (.branch 2 4 (.branch 9 1 (.branch 4 2 (.branch 6 1 (.branch 8 1 (.branch 10 1 (.branch 2 2 (.branch 7 1 .skip (.branch 2 1 (.branch 4 1 .skip (.bad 591)) (.branch 0 1 (.branch 4 1 .skip (.bad 488)) (.bad 656)))) (.branch 4 1 (.branch 7 1 (.branch 0 3 .skip (.branch 2 3 .skip (.bad 730))) (.bad 528)) (.branch 0 1 (.branch 2 3 (.branch 7 1 .skip (.bad 488)) (.bad 500)) (.bad 731)))) (.bad 672)) (.branch 0 1 (.branch 2 1 (.branch 4 1 (.branch 7 1 (.branch 10 1 .skip (.bad 147)) (.bad 177)) (.bad 159)) (.bad 596)) (.bad 728))) (.branch 2 1 (.branch 4 1 (.branch 7 1 (.branch 8 1 (.branch 10 1 .skip (.bad 149)) (.bad 151)) (.bad 150)) (.bad 590)) (.bad 729))) (.bad 670)) (.bad 671)) (.bad 669))
theorem node442_ok : node442.valid bad endpoint (put (put lower 1 8) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3)=true := by decide +kernel

def node410 : Tree 2893 209 := .branch 5 2 node411 node442
theorem node410_ok : node410.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4) 0 3)=true := Bool.and_eq_true_iff.mpr ⟨node411_ok,node442_ok⟩

def node443 : Tree 2893 209 := .skip
theorem node443_ok : node443.valid bad endpoint (put (put lower 1 8) 0 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4)=true := by decide +kernel

def node409 : Tree 2893 209 := .branch 0 4 node410 node443
theorem node409_ok : node409.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 0 4)=true := Bool.and_eq_true_iff.mpr ⟨node410_ok,node443_ok⟩

def node444 : Tree 2893 209 := .skip
theorem node444_ok : node444.valid bad endpoint (put (put lower 1 8) 0 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8)=true := by decide +kernel

def node408 : Tree 2893 209 := .branch 0 5 node409 node444
theorem node408_ok : node408.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node409_ok,node444_ok⟩

def node20 : Tree 2893 209 := .branch 1 8 node21 node408
theorem node20_ok : node20.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node21_ok,node408_ok⟩

def node454 : Tree 2893 209 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 1 .skip (.branch 1 1 (.branch 0 5 .skip (.branch 7 1 .skip (.bad 736))) (.branch 7 1 .skip (.bad 745)))) (.branch 1 2 (.branch 7 1 (.branch 0 5 (.branch 0 4 .skip (.branch 1 1 .skip (.row 48))) (.bad 735)) (.bad 217)) (.bad 740))) (.branch 6 1 (.branch 7 1 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 0 4 (.branch 1 2 .skip (.row 49)) (.bad 746)))) (.bad 216)) (.branch 0 1 (.branch 1 1 (.branch 7 1 (.row 50) (.bad 220)) (.bad 264)) (.bad 223)))) (.branch 5 1 (.branch 7 1 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 2 .skip (.branch 0 5 (.row 51) (.bad 747))))) (.bad 743)) (.branch 0 1 (.branch 1 1 (.branch 6 1 (.row 52) (.bad 222)) (.bad 265)) (.bad 230))) (.bad 742)))
theorem node454_ok : node454.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1) 1 5) 10 0) 1 2)=true := by decide +kernel

def node455 : Tree 2893 209 := (.branch 6 1 (.branch 5 1 (.branch 7 1 (.branch 0 3 (.branch 4 1 .skip (.branch 1 4 (.branch 0 2 .skip (.row 53)) (.branch 0 1 (.branch 1 5 (.row 54) (.bad 741)) (.bad 750)))) (.branch 4 1 (.branch 0 5 (.branch 1 5 .skip (.branch 0 4 (.row 55) (.row 57))) (.branch 1 4 .skip (.branch 1 5 (.row 58) (.row 56)))) (.bad 748))) (.bad 302)) (.branch 0 3 (.branch 1 4 (.branch 4 1 (.branch 0 2 (.branch 7 1 (.branch 0 1 .skip (.row 59)) (.bad 216)) (.bad 749)) (.bad 742)) (.bad 739)) (.bad 749))) (.bad 740))
theorem node455_ok : node455.valid bad endpoint (put (put lower 2 9) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1) 1 5) 10 0)=true := by decide +kernel

def node453 : Tree 2893 209 := .branch 1 3 node454 node455
theorem node453_ok : node453.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1) 1 5) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node454_ok,node455_ok⟩

def node456 : Tree 2893 209 := (.bad 26)
theorem node456_ok : node456.valid bad endpoint (put (put lower 2 9) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1) 1 5)=true := by decide +kernel

def node452 : Tree 2893 209 := .branch 10 1 node453 node456
theorem node452_ok : node452.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1) 1 5)=true := Bool.and_eq_true_iff.mpr ⟨node453_ok,node456_ok⟩

def node457 : Tree 2893 209 := (.branch 0 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 .skip (.bad 26)) (.bad 302)) (.bad 740)) (.bad 739)) (.bad 741)) (.bad 744))
theorem node457_ok : node457.valid bad endpoint (put (put lower 2 9) 1 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1)=true := by decide +kernel

def node451 : Tree 2893 209 := .branch 1 6 node452 node457
theorem node451_ok : node451.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node452_ok,node457_ok⟩

def node458 : Tree 2893 209 := (.branch 0 1 (.branch 1 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 2 (.branch 10 1 .skip (.bad 207)) (.bad 266)) (.bad 215)) (.bad 209)) (.bad 742)) (.bad 266)) (.bad 732))
theorem node458_ok : node458.valid bad endpoint (put (put lower 2 9) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6)=true := by decide +kernel

def node450 : Tree 2893 209 := .branch 4 2 node451 node458
theorem node450_ok : node450.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node451_ok,node458_ok⟩

def node459 : Tree 2893 209 := (.bad 142)
theorem node459_ok : node459.valid bad endpoint (put (put lower 2 9) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7)=true := by decide +kernel

def node449 : Tree 2893 209 := .branch 1 7 node450 node459
theorem node449_ok : node449.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node450_ok,node459_ok⟩

def node460 : Tree 2893 209 := (.bad 142)
theorem node460_ok : node460.valid bad endpoint (put (put lower 2 9) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0)=true := by decide +kernel

def node448 : Tree 2893 209 := .branch 1 8 node449 node460
theorem node448_ok : node448.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node449_ok,node460_ok⟩

def node461 : Tree 2893 209 := (.branch 0 1 (.branch 1 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 10 1 .skip (.bad 201)) (.bad 538)) (.bad 537)) (.bad 535)) (.bad 533)) (.bad 738)) (.bad 733))
theorem node461_ok : node461.valid bad endpoint (put (put lower 2 9) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0)=true := by decide +kernel

def node447 : Tree 2893 209 := .branch 9 1 node448 node461
theorem node447_ok : node447.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node448_ok,node461_ok⟩
end Exhaustive51

import Bounds51
import Boxes51Part10
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node462 : Tree 2893 209 := (.branch 1 1 (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 10 1 .skip (.bad 205)) (.bad 539)) (.bad 236)) (.bad 235)) (.bad 234)) (.bad 232)) (.bad 734)) (.bad 737))
theorem node462_ok : node462.valid bad endpoint (put (put lower 2 9) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1)=true := by decide +kernel

def node446 : Tree 2893 209 := .branch 8 1 node447 node462
theorem node446_ok : node446.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node447_ok,node462_ok⟩

def node463 : Tree 2893 209 := (.bad 15)
theorem node463_ok : node463.valid bad endpoint (put (put lower 2 9) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9)=true := by decide +kernel

def node445 : Tree 2893 209 := .branch 5 2 node446 node463
theorem node445_ok : node445.valid bad endpoint (put lower 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node446_ok,node463_ok⟩

def node19 : Tree 2893 209 := .branch 2 9 node20 node445
theorem node19_ok : node19.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node20_ok,node445_ok⟩

def node467 : Tree 2893 209 := (.branch 9 1 (.branch 6 1 (.branch 4 2 (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 1 5 (.branch 10 1 (.branch 0 5 (.branch 1 4 (.branch 4 1 (.branch 0 4 .skip (.branch 1 3 .skip (.row 60))) (.branch 1 1 .skip (.branch 0 4 (.branch 1 3 (.branch 1 2 (.branch 0 3 .skip (.row 61)) (.branch 0 1 .skip (.branch 0 2 (.row 62) (.bad 759)))) (.bad 756)) (.bad 752)))) (.branch 4 1 (.branch 0 2 .skip (.branch 0 3 (.row 64) (.branch 0 4 (.row 65) (.row 63)))) (.bad 756))) (.branch 4 1 (.branch 1 4 (.branch 1 3 .skip (.row 67)) (.row 66)) (.bad 752))) (.bad 26)) (.branch 0 1 (.branch 4 1 (.branch 10 1 (.row 68) (.bad 26)) (.bad 756)) (.bad 758))) (.bad 141)) (.bad 141)) (.bad 141)) (.branch 0 1 (.branch 1 1 (.branch 10 1 (.row 69) (.bad 207)) (.bad 754)) (.bad 732))) (.branch 0 1 (.branch 1 4 (.branch 1 2 (.branch 4 1 (.branch 10 1 .skip (.bad 214)) (.bad 743)) (.bad 740)) (.bad 740)) (.bad 751))) (.branch 0 1 (.branch 1 1 (.branch 4 1 (.branch 6 1 (.branch 10 1 (.row 70) (.bad 201)) (.bad 537)) (.bad 533)) (.bad 738)) (.bad 733)))
theorem node467_ok : node467.valid bad endpoint (put lower 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 7 0) 8 0) 5 0)=true := by decide +kernel

def node468 : Tree 2893 209 := (.branch 1 1 (.branch 4 1 (.branch 5 2 (.branch 6 1 (.branch 9 1 (.branch 10 1 (.branch 0 5 (.branch 0 4 .skip (.row 71)) (.bad 753)) (.bad 213)) (.bad 535)) (.bad 757)) (.bad 15)) (.bad 742)) (.bad 755))
theorem node468_ok : node468.valid bad endpoint (put (put lower 2 10) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 7 0) 8 0)=true := by decide +kernel

def node466 : Tree 2893 209 := .branch 5 1 node467 node468
theorem node466_ok : node466.valid bad endpoint (put lower 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node467_ok,node468_ok⟩

def node469 : Tree 2893 209 := (.bad 22)
theorem node469_ok : node469.valid bad endpoint (put (put lower 2 10) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 7 0)=true := by decide +kernel

def node465 : Tree 2893 209 := .branch 8 1 node466 node469
theorem node465_ok : node465.valid bad endpoint (put lower 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node466_ok,node469_ok⟩

def node470 : Tree 2893 209 := (.bad 20)
theorem node470_ok : node470.valid bad endpoint (put (put lower 2 10) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8)=true := by decide +kernel

def node464 : Tree 2893 209 := .branch 7 1 node465 node470
theorem node464_ok : node464.valid bad endpoint (put lower 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node465_ok,node470_ok⟩

def node18 : Tree 2893 209 := .branch 2 10 node19 node464
theorem node18_ok : node18.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node19_ok,node464_ok⟩

def node483 : Tree 2893 209 := (.branch 6 1 (.branch 7 1 (.branch 0 2 .skip (.branch 4 1 .skip (.branch 5 1 .skip (.branch 8 1 .skip (.bad 771))))) (.branch 8 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad 681)) (.bad 685)))) (.branch 7 1 (.branch 8 1 .skip (.branch 5 1 (.branch 0 1 .skip (.branch 4 1 .skip (.bad 703))) (.bad 679))) (.branch 4 1 (.branch 8 1 (.branch 0 1 .skip (.branch 5 1 .skip (.bad 702))) (.bad 153)) (.bad 772))))
theorem node483_ok : node483.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5) 2 4) 2 0)=true := by decide +kernel

def node485 : Tree 2893 209 := (.branch 2 2 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 8 1 .skip (.bad 629)))) (.branch 5 1 (.branch 6 1 .skip (.branch 8 1 .skip (.bad 600))) (.branch 8 1 (.branch 0 1 .skip (.branch 6 1 .skip (.bad 774))) (.bad 771)))) (.branch 6 1 (.branch 4 1 (.branch 5 1 (.branch 2 4 .skip (.branch 0 1 .skip (.branch 8 1 .skip (.bad 775)))) (.branch 8 1 .skip (.branch 0 1 (.branch 2 3 .skip (.bad 604)) (.bad 776)))) (.branch 8 1 (.branch 2 3 .skip (.branch 5 1 .skip (.branch 0 2 (.branch 2 4 .skip (.bad 779)) (.bad 780)))) (.branch 2 3 (.branch 0 2 (.branch 5 1 .skip (.bad 464)) (.bad 777)) (.bad 778)))) (.branch 5 1 (.branch 8 1 (.branch 2 3 .skip (.branch 4 1 .skip (.branch 0 1 (.branch 2 4 .skip (.bad 692)) (.bad 782)))) (.bad 696)) (.branch 2 3 (.branch 4 1 (.branch 8 1 .skip (.bad 238)) (.bad 606)) (.bad 781)))))
theorem node485_ok : node485.valid bad endpoint (put (put lower 1 9) 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5) 2 4) 7 0)=true := by decide +kernel

def node486 : Tree 2893 209 := (.branch 8 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 2 .skip (.branch 2 4 .skip (.bad 783))) (.branch 0 1 (.branch 2 3 .skip (.bad 605)) (.branch 2 2 .skip (.bad 786)))) (.branch 2 3 (.branch 6 1 (.branch 0 2 .skip (.branch 2 2 .skip (.bad 787))) (.bad 598)) (.bad 785))) (.branch 2 3 (.branch 5 1 (.branch 6 1 .skip (.bad 772)) (.bad 698)) (.bad 784))) (.bad 773))
theorem node486_ok : node486.valid bad endpoint (put (put (put lower 1 9) 2 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5) 2 4)=true := by decide +kernel

def node484 : Tree 2893 209 := .branch 7 1 node485 node486
theorem node484_ok : node484.valid bad endpoint (put (put lower 1 9) 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node485_ok,node486_ok⟩

def node482 : Tree 2893 209 := .branch 2 1 node483 node484
theorem node482_ok : node482.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node483_ok,node484_ok⟩

def node487 : Tree 2893 209 := (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 5 1 (.branch 0 2 .skip (.branch 4 1 .skip (.bad 789))) (.branch 0 1 (.branch 4 1 .skip (.bad 779)) (.bad 788))) (.bad 677)) (.bad 761)) (.bad 760))
theorem node487_ok : node487.valid bad endpoint (put (put lower 1 9) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5)=true := by decide +kernel

def node481 : Tree 2893 209 := .branch 2 5 node482 node487
theorem node481_ok : node481.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node482_ok,node487_ok⟩

def node488 : Tree 2893 209 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.bad 588)) (.bad 761)) (.bad 674)) (.bad 676)) (.bad 770))
theorem node488_ok : node488.valid bad endpoint (put (put lower 1 9) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6)=true := by decide +kernel

def node480 : Tree 2893 209 := .branch 2 6 node481 node488
theorem node480_ok : node480.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node481_ok,node488_ok⟩

def node489 : Tree 2893 209 := (.branch 0 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.bad 433)) (.bad 300)) (.bad 674)) (.bad 587)) (.bad 770)) (.bad 769))
theorem node489_ok : node489.valid bad endpoint (put (put lower 1 9) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7)=true := by decide +kernel

def node479 : Tree 2893 209 := .branch 2 7 node480 node489
theorem node479_ok : node479.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node480_ok,node489_ok⟩

def node490 : Tree 2893 209 := (.bad 143)
theorem node490_ok : node490.valid bad endpoint (put (put lower 1 9) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1)=true := by decide +kernel

def node478 : Tree 2893 209 := .branch 2 8 node479 node490
theorem node478_ok : node478.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node479_ok,node490_ok⟩

def node491 : Tree 2893 209 := (.branch 2 4 (.branch 6 1 (.branch 8 1 (.branch 7 1 (.branch 4 1 (.branch 0 1 .skip (.branch 2 3 .skip (.bad 790))) (.branch 2 2 (.branch 0 2 .skip (.branch 2 1 .skip (.bad 792))) (.bad 791))) (.bad 763)) (.branch 0 1 (.branch 2 1 (.branch 4 1 (.branch 7 1 .skip (.bad 177)) (.bad 159)) (.bad 596)) (.bad 728))) (.branch 2 1 (.branch 4 1 (.branch 7 1 (.branch 8 1 .skip (.bad 151)) (.bad 150)) (.bad 590)) (.bad 729))) (.bad 669))
theorem node491_ok : node491.valid bad endpoint (put (put lower 1 9) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1)=true := by decide +kernel

def node477 : Tree 2893 209 := .branch 5 2 node478 node491
theorem node477_ok : node477.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node478_ok,node491_ok⟩

def node492 : Tree 2893 209 := (.branch 2 4 (.branch 8 1 (.branch 2 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.bad 670)) (.branch 5 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 796))) (.bad 593))) (.branch 5 1 (.branch 7 1 (.branch 0 2 .skip (.branch 2 1 .skip (.bad 797))) (.bad 594)) (.bad 793))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad 607)) (.bad 795)) (.bad 794))) (.branch 2 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.bad 173)) (.bad 170)) (.bad 592)) (.bad 687))) (.bad 766))
theorem node492_ok : node492.valid bad endpoint (put (put lower 1 9) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0)=true := by decide +kernel

def node476 : Tree 2893 209 := .branch 4 2 node477 node492
theorem node476_ok : node476.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node477_ok,node492_ok⟩

def node493 : Tree 2893 209 := (.branch 2 4 (.branch 5 2 (.branch 5 1 (.branch 7 1 (.branch 4 2 (.branch 8 1 (.branch 2 2 (.branch 6 1 .skip (.branch 4 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 704))) (.bad 684))) (.branch 4 1 (.branch 6 1 (.branch 0 2 .skip (.branch 2 3 .skip (.bad 800))) (.bad 602)) (.bad 691))) (.bad 764)) (.branch 0 1 (.branch 2 1 (.branch 6 1 (.branch 8 1 .skip (.bad 164)) (.bad 183)) (.bad 595)) (.bad 700))) (.branch 0 1 (.branch 2 1 (.branch 4 1 (.branch 6 1 (.branch 8 1 .skip (.bad 179)) (.bad 155)) (.bad 162)) (.bad 688)) (.bad 798))) (.branch 2 1 (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 .skip (.bad 147)) (.bad 145)) (.bad 149)) (.bad 682)) (.bad 799))) (.bad 672)) (.bad 768))
theorem node493_ok : node493.valid bad endpoint (put (put lower 1 9) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0)=true := by decide +kernel

def node475 : Tree 2893 209 := .branch 10 1 node476 node493
theorem node475_ok : node475.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node476_ok,node493_ok⟩

def node494 : Tree 2893 209 := (.branch 2 4 (.branch 4 2 (.branch 5 2 (.branch 6 1 (.branch 8 1 (.branch 10 1 (.branch 4 1 (.branch 2 2 (.branch 7 1 .skip (.branch 5 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 721))) (.bad 144))) (.branch 5 1 (.branch 7 1 .skip (.bad 608)) (.bad 695))) (.branch 2 3 (.branch 5 1 (.branch 7 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 803))) (.bad 686)) (.branch 0 1 (.branch 2 1 (.branch 7 1 .skip (.bad 144)) (.bad 611)) (.bad 722))) (.bad 610))) (.bad 765)) (.branch 0 1 (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 10 1 .skip (.bad 181)) (.bad 178)) (.bad 146)) (.bad 163)) (.bad 689)) (.bad 801))) (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 10 1 .skip (.bad 158)) (.bad 156)) (.bad 154)) (.bad 680)) (.bad 683)) (.bad 802))) (.bad 671)) (.bad 762)) (.bad 767))
theorem node494_ok : node494.valid bad endpoint (put (put lower 1 9) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8)=true := by decide +kernel

def node474 : Tree 2893 209 := .branch 9 1 node475 node494
theorem node474_ok : node474.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node475_ok,node494_ok⟩

def node495 : Tree 2893 209 := (.bad 142)
theorem node495_ok : node495.valid bad endpoint (put (put lower 1 9) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9)=true := by decide +kernel

def node473 : Tree 2893 209 := .branch 2 9 node474 node495
theorem node473_ok : node473.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node474_ok,node495_ok⟩

def node496 : Tree 2893 209 := (.bad 141)
theorem node496_ok : node496.valid bad endpoint (put (put lower 1 9) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2)=true := by decide +kernel

def node472 : Tree 2893 209 := .branch 2 10 node473 node496
theorem node472_ok : node472.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node473_ok,node496_ok⟩

def node497 : Tree 2893 209 := .skip
theorem node497_ok : node497.valid bad endpoint (put (put lower 1 9) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9)=true := by decide +kernel

def node471 : Tree 2893 209 := .branch 0 3 node472 node497
theorem node471_ok : node471.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node472_ok,node497_ok⟩
end Exhaustive51

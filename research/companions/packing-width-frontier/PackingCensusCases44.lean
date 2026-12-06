/-
The complete kernel-checked five-profile census for 44 channels at width 74.
sofakingdom82 with Codex, December 2026.
-/
import PackingProfileChecks44

namespace Exhaustive44
open CertifyProfiles44
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def lower : Row := ![0,0,0,0,0,0,0,0,0]
def upper : Row := ![5,10,11,5,3,2,2,1,1]
private def node7 : Tree 318 5 := (.branch 1 5 .skip (.branch 1 8 (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 .skip (.bad 28))) (.branch 6 2 (.branch 4 1 .skip (.branch 0 1 .skip (.branch 1 9 (.branch 0 5 .skip .skip) (.branch 6 1 .skip (.bad 41))))) (.branch 0 1 (.branch 1 9 (.branch 4 1 .skip (.bad 28)) (.bad 5)) (.bad 40)))))
private theorem node7_ok : node7.valid bad endpoint lower (put (put (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0) 5 0) 3 0)=true := by decide +kernel

private def node8 : Tree 318 5 := (.branch 1 1 .skip (.branch 6 2 (.branch 1 2 .skip (.branch 1 3 .skip (.branch 1 7 (.branch 4 1 .skip (.branch 3 2 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 6 1 .skip (.bad 44)))) (.branch 6 1 .skip (.bad 43)))) (.branch 1 9 (.branch 0 3 (.branch 4 1 (.branch 0 2 .skip (.branch 3 2 .skip (.branch 6 1 .skip (.bad 45)))) (.branch 6 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 43)) (.bad 47)))) (.branch 1 8 (.branch 6 1 .skip (.branch 3 2 (.branch 4 1 .skip (.bad 47)) (.bad 45))) (.branch 0 4 (.branch 6 1 .skip (.branch 3 2 (.branch 4 1 .skip (.bad 48)) (.bad 46))) .skip))) (.branch 0 3 (.branch 3 2 (.branch 6 1 .skip (.branch 1 10 (.branch 4 1 .skip (.bad 48)) (.bad 42))) (.branch 4 1 (.branch 6 1 .skip (.bad 46)) (.bad 49))) .skip))))) (.bad 19)))
private theorem node8_ok : node8.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0) 5 0)=true := by decide +kernel

private def node6 : Tree 318 5 := .branch 3 1 node7 node8
private theorem node6_ok : node6.valid bad endpoint lower (put (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node7_ok,node8_ok⟩

private def node10 : Tree 318 5 := (.branch 6 2 (.branch 4 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 5 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 6 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.bad 35))) (.branch 0 3 (.branch 6 1 .skip (.bad 52)) .skip))) (.branch 5 2 (.branch 6 1 .skip (.bad 52)) (.branch 0 1 (.branch 6 1 .skip (.bad 35)) (.bad 56)))) (.branch 5 2 (.branch 1 5 .skip (.branch 6 1 (.branch 1 10 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.bad 51)) (.bad 55))) (.bad 27))) (.bad 33))
private theorem node10_ok : node10.valid bad endpoint (put lower 5 1) (put (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0) 3 0)=true := by decide +kernel

private def node11 : Tree 318 5 := (.branch 6 1 (.branch 5 2 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 1 2 .skip (.branch 1 8 (.branch 3 2 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 4 1 .skip (.bad 59)))) (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad 54))) (.branch 3 2 (.branch 4 1 .skip (.bad 57)) (.branch 0 1 (.branch 4 1 .skip (.bad 54)) (.bad 60))))) (.branch 0 3 (.branch 4 1 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 60))) (.bad 57)) .skip))) (.branch 0 3 (.branch 3 2 (.branch 4 1 .skip (.bad 57)) (.bad 50)) .skip)) (.branch 3 2 (.branch 4 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 58)) (.branch 1 6 .skip (.bad 61)))) (.bad 27)) (.bad 21))) (.bad 53))
private theorem node11_ok : node11.valid bad endpoint (put (put lower 5 1) 3 1) (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0)=true := by decide +kernel

private def node9 : Tree 318 5 := .branch 3 1 node10 node11
private theorem node9_ok : node9.valid bad endpoint (put lower 5 1) (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node10_ok,node11_ok⟩

private def node5 : Tree 318 5 := .branch 5 1 node6 node9
private theorem node5_ok : node5.valid bad endpoint lower (put (put (put (put (put upper 2 0) 3 2) 4 1) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node6_ok,node9_ok⟩

private def node12 : Tree 318 5 := (.branch 5 1 (.branch 3 2 (.branch 6 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 1 2 .skip (.branch 3 1 (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 4 1 .skip (.bad 65)))) (.branch 0 1 .skip (.branch 4 1 .skip (.bad 66)))) (.branch 4 1 (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 3 .skip (.bad 67))) (.bad 64)))) (.branch 0 3 (.branch 3 1 (.branch 4 1 .skip (.bad 63)) (.bad 62)) .skip))) (.branch 0 3 (.branch 3 1 (.branch 4 1 .skip (.bad 63)) (.bad 62)) .skip)) (.bad 38)) (.bad 24)) (.bad 34))
private theorem node12_ok : node12.valid bad endpoint (put lower 8 1) (put (put (put (put upper 2 0) 3 2) 4 1) 7 0)=true := by decide +kernel

private def node4 : Tree 318 5 := .branch 8 1 node5 node12
private theorem node4_ok : node4.valid bad endpoint lower (put (put (put (put upper 2 0) 3 2) 4 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node5_ok,node12_ok⟩

private def node13 : Tree 318 5 := (.branch 6 1 (.branch 5 2 (.branch 4 1 (.branch 8 1 (.branch 5 1 (.branch 1 1 .skip (.branch 3 1 (.branch 0 3 .skip (.branch 1 10 .skip .skip)) (.branch 1 2 .skip (.branch 1 10 (.branch 1 3 .skip (.branch 1 9 (.branch 3 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 6 .skip (.branch 1 7 (.branch 0 3 .skip (.bad 75)) (.branch 0 1 (.branch 1 8 .skip (.bad 68)) (.bad 76))))) (.branch 0 1 (.branch 3 2 .skip (.bad 68)) (.bad 74)))) (.branch 0 1 (.branch 3 2 (.row 0) (.bad 68)) (.bad 74)))))) (.branch 3 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.branch 0 1 (.branch 1 9 .skip (.bad 70)) (.bad 77))) (.branch 1 7 .skip (.bad 78))))) (.bad 72))) (.bad 39)) (.branch 3 1 (.branch 5 1 (.branch 8 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 9 .skip (.bad 69)) (.bad 79))))) (.bad 39)) (.bad 73)) (.bad 71))) (.bad 36)) (.bad 37))
private theorem node13_ok : node13.valid bad endpoint (put lower 7 1) (put (put (put upper 2 0) 3 2) 4 1)=true := by decide +kernel

private def node3 : Tree 318 5 := .branch 7 1 node4 node13
private theorem node3_ok : node3.valid bad endpoint lower (put (put (put upper 2 0) 3 2) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node4_ok,node13_ok⟩

private def node14 : Tree 318 5 := (.branch 6 1 (.branch 7 1 (.branch 5 2 (.branch 1 10 (.branch 4 3 (.branch 8 1 (.branch 5 1 (.branch 3 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 1 .skip (.branch 1 9 (.branch 0 1 (.branch 1 8 .skip (.branch 3 2 .skip (.bad 81))) (.branch 1 5 .skip (.branch 3 2 (.branch 0 5 (.branch 1 8 .skip (.bad 84)) (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 6 .skip (.bad 86)) (.bad 85))))) (.branch 0 1 (.branch 3 2 .skip (.bad 81)) (.bad 84))))) (.branch 3 1 (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 88))) (.branch 0 1 (.branch 1 8 .skip (.bad 82)) (.bad 87)))) (.bad 83))) (.bad 31)) (.branch 3 1 (.branch 5 1 (.branch 8 1 (.branch 1 5 .skip (.branch 1 7 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 4)) (.bad 89)))) (.bad 31)) (.bad 32)) (.bad 18))) (.branch 0 3 (.branch 3 1 (.branch 4 3 (.branch 5 1 (.branch 8 1 .skip (.bad 31)) (.bad 82)) (.bad 4)) (.bad 80)) .skip)) (.bad 27)) (.bad 30)) (.bad 29))
private theorem node14_ok : node14.valid bad endpoint (put lower 4 2) (put (put upper 2 0) 3 2)=true := by decide +kernel

private def node2 : Tree 318 5 := .branch 4 2 node3 node14
private theorem node2_ok : node2.valid bad endpoint lower (put (put upper 2 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node3_ok,node14_ok⟩

private def node15 : Tree 318 5 := (.branch 4 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 (.branch 1 10 (.branch 4 1 (.branch 8 1 (.branch 3 4 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 93)) (.bad 94)))) (.branch 0 3 (.branch 5 1 .skip (.bad 93)) .skip))) (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 1 8 (.branch 1 7 (.branch 0 1 .skip (.branch 3 5 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 96))) (.branch 0 3 (.branch 1 6 .skip (.bad 3)) (.branch 1 4 .skip (.bad 97))))) (.branch 0 1 (.branch 3 5 .skip (.bad 3)) (.bad 95))) (.branch 0 1 (.branch 3 5 .skip (.bad 3)) (.bad 95))) (.bad 26)) (.bad 91)))) (.bad 24)) (.branch 3 4 (.branch 5 1 (.branch 1 5 (.branch 8 1 .skip (.bad 64)) (.branch 1 7 (.branch 8 1 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 98))) (.bad 64)) (.bad 92))) (.bad 54)) (.bad 25))) (.branch 0 1 (.branch 3 4 (.branch 4 1 (.branch 5 1 (.branch 8 1 .skip (.bad 24)) (.bad 93)) (.bad 92)) (.bad 91)) (.bad 90))) (.bad 21)) (.bad 23)) (.bad 22)) (.bad 20))
private theorem node15_ok : node15.valid bad endpoint (put lower 3 3) (put upper 2 0)=true := by decide +kernel

private def node1 : Tree 318 5 := .branch 3 3 node2 node15
private theorem node1_ok : node1.valid bad endpoint lower (put upper 2 0)=true := Bool.and_eq_true_iff.mpr ⟨node2_ok,node15_ok⟩

private def node31 : Tree 318 5 := (.branch 2 3 (.branch 4 1 .skip (.branch 3 1 .skip (.branch 6 1 .skip (.bad 115)))) (.branch 5 1 (.branch 6 1 (.branch 0 5 .skip (.branch 2 5 .skip (.branch 3 2 .skip (.branch 4 1 .skip (.bad 121))))) (.branch 3 2 (.branch 4 1 .skip (.bad 119)) (.bad 118))) (.branch 3 2 (.branch 6 1 (.branch 2 4 .skip (.branch 4 1 .skip (.bad 123))) (.bad 120)) (.bad 117))))
private theorem node31_ok : node31.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 1 0)=true := by decide +kernel

private def node34 : Tree 318 5 := (.branch 3 1 (.branch 2 5 .skip (.branch 4 1 .skip (.branch 5 1 .skip (.bad 123)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 115)) (.branch 2 2 .skip (.bad 116)))))
private theorem node34_ok : node34.valid bad endpoint (put (put lower 2 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0) 1 1)=true := by decide +kernel

private def node36 : Tree 318 5 := (.branch 3 2 (.branch 5 1 (.branch 2 5 .skip (.branch 3 1 .skip (.branch 6 1 .skip (.bad 122)))) (.branch 6 1 (.branch 2 5 .skip (.branch 3 1 .skip (.bad 124))) (.branch 2 2 .skip (.bad 120)))) (.branch 6 1 (.branch 2 3 .skip (.branch 5 1 .skip (.bad 117))) (.branch 2 2 (.branch 4 1 .skip (.bad 43)) (.bad 118))))
private theorem node36_ok : node36.valid bad endpoint (put (put (put lower 2 1) 1 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0) 1 2)=true := by decide +kernel

private def node38 : Tree 318 5 := (.branch 1 6 (.branch 3 1 .skip (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 6 1 .skip (.bad 115)))) (.branch 3 2 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad 55)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54)))))
private theorem node38_ok : node38.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0) 2 1)=true := by decide +kernel

private def node39 : Tree 318 5 := (.branch 5 1 (.branch 6 1 (.branch 2 3 .skip (.branch 2 4 (.branch 1 6 .skip (.branch 3 2 .skip (.branch 4 1 .skip (.bad 125)))) (.branch 1 5 (.branch 3 2 .skip (.branch 4 1 .skip (.bad 121))) (.branch 4 1 (.branch 2 5 .skip (.branch 3 2 .skip (.bad 126))) (.branch 3 1 .skip (.bad 127)))))) (.branch 4 1 (.branch 2 4 (.branch 3 2 .skip (.bad 118)) (.branch 1 6 (.branch 3 1 .skip (.bad 122)) (.bad 130))) (.branch 2 3 (.branch 3 1 .skip (.bad 115)) (.bad 119)))) (.branch 3 2 (.branch 6 1 (.branch 2 4 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 116))) (.branch 4 1 (.branch 2 5 (.branch 1 5 .skip (.branch 3 1 .skip (.bad 133))) (.branch 1 5 (.branch 3 1 .skip (.bad 124)) (.bad 131))) (.bad 123))) (.bad 120)) (.branch 2 3 (.branch 4 1 (.branch 6 1 .skip (.bad 53)) (.bad 54)) (.bad 117))))
private theorem node39_ok : node39.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 1 2) 1 3) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0)=true := by decide +kernel

private def node37 : Tree 318 5 := .branch 2 2 node38 node39
private theorem node37_ok : node37.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node38_ok,node39_ok⟩

private def node35 : Tree 318 5 := .branch 1 3 node36 node37
private theorem node35_ok : node35.valid bad endpoint (put (put (put lower 2 1) 1 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node36_ok,node37_ok⟩

private def node33 : Tree 318 5 := .branch 1 2 node34 node35
private theorem node33_ok : node33.valid bad endpoint (put (put lower 2 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node34_ok,node35_ok⟩

private def node42 : Tree 318 5 := (.branch 4 1 (.branch 2 3 .skip (.branch 5 1 (.branch 3 2 .skip (.branch 6 1 .skip (.bad 118))) (.branch 6 1 .skip (.bad 120)))) (.branch 6 1 (.branch 3 2 (.branch 2 5 .skip (.branch 5 1 .skip (.bad 123))) (.branch 5 1 .skip (.bad 54))) (.branch 2 3 (.branch 3 1 .skip (.bad 115)) (.bad 119))))
private theorem node42_ok : node42.valid bad endpoint (put (put (put lower 2 1) 1 1) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1) 1 1)=true := by decide +kernel

private def node44 : Tree 318 5 := (.branch 4 1 (.branch 5 1 (.branch 2 5 .skip (.branch 3 1 .skip (.branch 6 1 .skip (.bad 122)))) (.branch 6 1 (.branch 2 3 .skip (.branch 3 2 .skip (.bad 117))) (.branch 2 2 .skip (.bad 120)))) (.branch 6 1 (.branch 2 3 .skip (.branch 5 1 (.branch 2 4 .skip (.branch 3 2 .skip (.bad 121))) (.branch 3 1 .skip (.bad 116)))) (.branch 2 3 (.branch 3 1 .skip (.bad 115)) (.bad 119))))
private theorem node44_ok : node44.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 0 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1) 1 2)=true := by decide +kernel

private def node46 : Tree 318 5 := (.branch 3 2 (.branch 5 1 .skip (.branch 3 1 (.branch 4 1 .skip (.branch 6 1 .skip (.bad 55))) (.branch 6 1 .skip (.bad 53)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54))))
private theorem node46_ok : node46.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 0 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1) 2 1)=true := by decide +kernel

private def node47 : Tree 318 5 := (.branch 5 1 (.branch 6 1 (.branch 4 1 (.branch 1 5 .skip (.branch 2 4 .skip (.branch 3 2 .skip (.bad 135)))) (.branch 2 4 (.branch 1 5 .skip (.branch 2 3 .skip (.branch 3 2 .skip (.bad 125)))) (.branch 3 2 (.branch 2 5 (.branch 1 5 .skip (.branch 3 1 .skip (.bad 127))) (.branch 1 5 (.branch 3 1 .skip (.bad 138)) (.bad 136))) (.bad 121)))) (.branch 4 1 (.branch 3 2 (.branch 2 4 (.branch 1 6 .skip (.branch 2 3 .skip (.branch 3 1 .skip (.bad 142)))) (.branch 2 5 (.branch 3 1 .skip (.bad 122)) (.branch 1 4 (.branch 3 1 .skip (.bad 122)) (.bad 140)))) (.bad 118)) (.branch 2 3 (.branch 3 1 .skip (.bad 115)) (.bad 119)))) (.branch 3 2 (.branch 6 1 (.branch 2 4 (.branch 3 1 (.branch 1 6 .skip (.branch 2 3 .skip (.branch 4 1 .skip (.bad 145)))) (.branch 4 1 .skip (.bad 116))) (.branch 1 6 (.branch 4 1 (.branch 1 4 .skip (.branch 3 1 .skip (.bad 146))) (.bad 123)) (.bad 144))) (.bad 120)) (.branch 1 5 (.branch 2 3 (.branch 4 1 (.branch 6 1 .skip (.bad 53)) (.bad 54)) (.bad 117)) (.bad 143))))
private theorem node47_ok : node47.valid bad endpoint (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 1 2) 1 3) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1)=true := by decide +kernel

private def node45 : Tree 318 5 := .branch 2 2 node46 node47
private theorem node45_ok : node45.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 0 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node46_ok,node47_ok⟩

private def node43 : Tree 318 5 := .branch 1 3 node44 node45
private theorem node43_ok : node43.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 0 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node44_ok,node45_ok⟩

private def node41 : Tree 318 5 := .branch 1 2 node42 node43
private theorem node41_ok : node41.valid bad endpoint (put (put (put lower 2 1) 1 1) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 0 1)=true := Bool.and_eq_true_iff.mpr ⟨node42_ok,node43_ok⟩

private def node49 : Tree 318 5 := (.branch 6 1 (.branch 5 1 (.branch 2 5 .skip (.branch 3 2 .skip (.branch 4 1 .skip (.bad 121)))) (.branch 3 2 (.branch 2 5 (.branch 2 4 .skip (.branch 4 1 .skip (.bad 123))) (.branch 4 1 .skip (.bad 123))) (.branch 2 3 .skip (.bad 117)))) (.branch 2 2 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 115))) (.branch 3 2 (.branch 5 1 (.branch 3 1 (.branch 2 3 .skip (.branch 4 1 .skip (.bad 119))) (.branch 2 4 .skip (.bad 122))) (.bad 120)) (.bad 118))))
private theorem node49_ok : node49.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 1 1)=true := by decide +kernel

private def node51 : Tree 318 5 := (.branch 2 2 (.branch 5 1 .skip (.branch 3 1 .skip (.branch 6 1 .skip (.bad 53)))) (.branch 5 1 (.branch 6 1 (.branch 2 4 .skip (.branch 3 2 (.branch 0 5 .skip (.branch 2 5 .skip (.branch 3 1 .skip (.branch 4 1 .skip (.bad 147))))) (.branch 4 1 .skip (.bad 121)))) (.branch 2 3 (.branch 3 2 .skip (.bad 118)) (.branch 3 1 (.branch 4 1 .skip (.bad 119)) (.branch 2 4 (.branch 3 2 (.branch 4 1 .skip (.bad 115)) (.bad 118)) (.bad 122))))) (.branch 3 2 (.branch 6 1 (.branch 2 4 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 116))) (.branch 4 1 (.branch 2 5 .skip (.branch 3 1 .skip (.bad 124))) (.bad 123))) (.bad 120)) (.branch 2 3 (.branch 4 1 (.branch 6 1 .skip (.bad 53)) (.bad 54)) (.bad 117)))))
private theorem node51_ok : node51.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 1 2)=true := by decide +kernel

private def node55 : Tree 318 5 := (.branch 3 1 (.branch 2 3 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad 120)))) (.branch 4 1 (.branch 5 1 (.branch 2 4 .skip (.branch 6 1 .skip (.bad 122))) (.branch 6 1 (.branch 2 3 .skip (.branch 3 2 .skip (.bad 117))) (.bad 53))) (.branch 6 1 (.branch 5 1 (.branch 2 4 .skip (.branch 3 2 .skip (.bad 121))) (.branch 2 2 .skip (.bad 116))) (.bad 115))))
private theorem node55_ok : node55.valid bad endpoint (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 2) 1 3)=true := by decide +kernel

private def node57 : Tree 318 5 := (.branch 2 2 (.branch 3 1 .skip (.branch 6 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad 53)) (.bad 115)))) (.branch 5 1 (.branch 3 2 (.branch 2 3 .skip (.branch 6 1 .skip (.branch 4 1 (.branch 2 4 .skip (.branch 3 1 .skip (.bad 122))) (.bad 119)))) (.branch 6 1 (.branch 2 3 .skip (.branch 4 1 .skip (.bad 149))) (.bad 118))) (.branch 4 1 (.branch 6 1 (.branch 2 3 .skip (.branch 3 2 .skip (.bad 117))) (.bad 120)) (.branch 3 1 (.branch 2 4 (.branch 6 1 .skip (.bad 55)) (.bad 123)) (.bad 116)))))
private theorem node57_ok : node57.valid bad endpoint (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 2) 1 4)=true := by decide +kernel

private def node58 : Tree 318 5 := (.branch 2 4 (.branch 2 2 (.branch 3 2 (.branch 6 1 .skip (.branch 3 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 55))) (.branch 4 1 (.branch 5 1 .skip (.bad 53)) (.bad 115)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54)))) (.branch 5 1 (.branch 3 2 (.branch 6 1 .skip (.branch 1 6 (.branch 4 1 .skip (.branch 2 3 (.branch 3 1 .skip (.bad 115)) (.bad 119))) (.branch 3 1 (.branch 4 1 .skip (.bad 141)) (.bad 153)))) (.branch 4 1 (.branch 6 1 .skip (.bad 118)) (.bad 152))) (.branch 3 2 (.branch 6 1 (.branch 1 6 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 116))) (.branch 4 1 (.branch 2 3 .skip (.branch 3 1 .skip (.bad 132))) (.bad 155))) (.bad 120)) (.bad 143)))) (.branch 3 2 (.branch 6 1 (.branch 3 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 123))) (.branch 4 1 (.branch 5 1 .skip (.bad 133)) (.bad 127))) (.bad 150)) (.bad 135)))
private theorem node58_ok : node58.valid bad endpoint (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 1 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 2)=true := by decide +kernel

private def node56 : Tree 318 5 := .branch 1 5 node57 node58
private theorem node56_ok : node56.valid bad endpoint (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node57_ok,node58_ok⟩

private def node54 : Tree 318 5 := .branch 1 4 node55 node56
private theorem node54_ok : node54.valid bad endpoint (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node55_ok,node56_ok⟩

private def node60 : Tree 318 5 := (.branch 2 2 (.branch 4 1 (.branch 3 2 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53)))) (.branch 6 1 (.branch 3 2 .skip (.branch 5 1 .skip (.bad 54))) (.branch 3 1 .skip (.bad 115)))) (.branch 5 1 (.branch 3 2 (.branch 3 1 (.branch 2 4 .skip (.branch 4 1 .skip (.branch 6 1 .skip (.bad 119)))) (.branch 4 1 (.branch 2 4 .skip (.branch 6 1 .skip (.bad 122))) (.branch 6 1 .skip (.bad 115)))) (.branch 4 1 (.branch 6 1 .skip (.bad 118)) (.branch 2 3 (.branch 6 1 .skip (.bad 43)) (.bad 158)))) (.branch 4 1 (.branch 6 1 (.branch 2 4 (.branch 2 3 .skip (.branch 3 2 .skip (.bad 117))) (.branch 3 1 .skip (.bad 159))) (.bad 120)) (.branch 3 1 (.branch 2 4 (.branch 6 1 .skip (.bad 55)) (.bad 123)) (.bad 116)))))
private theorem node60_ok : node60.valid bad endpoint (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 1 3)=true := by decide +kernel

private def node63 : Tree 318 5 := (.branch 2 2 (.branch 4 1 (.branch 3 2 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53)))) (.branch 6 1 (.branch 3 2 .skip (.branch 5 1 .skip (.bad 54))) (.branch 3 1 .skip (.bad 115)))) (.branch 5 1 (.branch 3 2 (.branch 6 1 .skip (.branch 3 1 (.branch 2 3 .skip (.branch 4 1 .skip (.bad 119))) (.branch 2 3 (.branch 4 1 .skip (.bad 115)) (.bad 161)))) (.branch 6 1 (.branch 2 3 .skip (.branch 4 1 .skip (.bad 149))) (.bad 118))) (.branch 3 2 (.branch 6 1 (.branch 4 1 (.branch 2 4 .skip (.branch 3 1 .skip (.bad 146))) (.branch 2 3 .skip (.bad 162))) (.bad 120)) (.bad 160))))
private theorem node63_ok : node63.valid bad endpoint (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 3) 1 4)=true := by decide +kernel

private def node65 : Tree 318 5 := (.branch 2 4 (.branch 1 6 (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 (.branch 2 3 .skip (.branch 3 1 .skip (.bad 154))) (.branch 2 2 (.branch 3 1 .skip (.bad 53)) (.bad 120)))) (.branch 6 1 (.branch 5 1 .skip (.branch 2 3 (.branch 3 1 .skip (.bad 165)) (.bad 157))) (.branch 2 2 (.branch 5 1 .skip (.bad 55)) (.bad 164)))) (.branch 5 1 (.branch 2 3 (.branch 4 1 .skip (.branch 6 1 .skip (.branch 2 2 (.branch 3 1 .skip (.bad 115)) (.bad 141)))) (.branch 3 1 (.branch 4 1 .skip (.branch 6 1 .skip (.bad 119))) (.branch 4 1 (.branch 6 1 .skip (.bad 142)) (.bad 139)))) (.branch 6 1 (.branch 4 1 (.branch 2 3 .skip (.branch 3 1 .skip (.bad 132))) (.branch 2 2 (.branch 3 1 .skip (.bad 134)) (.bad 155))) (.bad 166)))) (.branch 6 1 (.branch 3 1 (.branch 5 1 .skip (.branch 1 6 (.branch 4 1 .skip (.bad 123)) (.bad 144))) (.branch 4 1 (.branch 5 1 .skip (.bad 133)) (.bad 127))) (.bad 150)))
private theorem node65_ok : node65.valid bad endpoint (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 3) 3 1)=true := by decide +kernel

private def node66 : Tree 318 5 := (.branch 2 4 (.branch 4 1 (.branch 6 1 (.branch 2 2 .skip (.branch 5 1 .skip (.bad 143))) (.bad 163)) (.branch 2 2 (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54)) (.bad 152))) (.bad 135))
private theorem node66_ok : node66.valid bad endpoint (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 1 5) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 3)=true := by decide +kernel

private def node64 : Tree 318 5 := .branch 3 2 node65 node66
private theorem node64_ok : node64.valid bad endpoint (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 3)=true := Bool.and_eq_true_iff.mpr ⟨node65_ok,node66_ok⟩

private def node62 : Tree 318 5 := .branch 1 5 node63 node64
private theorem node62_ok : node62.valid bad endpoint (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 0 3)=true := Bool.and_eq_true_iff.mpr ⟨node63_ok,node64_ok⟩

private def node69 : Tree 318 5 := (.branch 2 2 (.branch 3 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 3 1 (.branch 4 1 .skip (.bad 55)) (.bad 53)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54)))) (.branch 5 1 (.branch 3 2 (.branch 6 1 .skip (.branch 2 3 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 115))) (.branch 3 1 (.branch 4 1 .skip (.bad 119)) (.bad 161)))) (.branch 6 1 (.branch 2 3 .skip (.branch 4 1 .skip (.bad 149))) (.bad 118))) (.branch 3 2 (.branch 6 1 (.branch 4 1 .skip (.branch 2 3 (.branch 3 1 .skip (.bad 116)) (.bad 162))) (.bad 120)) (.bad 160))))
private theorem node69_ok : node69.valid bad endpoint (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3) 1 4)=true := by decide +kernel

private def node72 : Tree 318 5 := (.branch 1 6 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 (.branch 2 3 .skip (.branch 3 1 .skip (.bad 154))) (.branch 2 2 (.branch 3 1 .skip (.bad 115)) (.bad 164)))) (.branch 2 2 (.branch 6 1 .skip (.branch 3 1 (.branch 4 1 .skip (.bad 55)) (.bad 53))) (.branch 6 1 (.branch 2 3 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 116))) (.branch 3 1 (.branch 4 1 .skip (.bad 157)) (.bad 156))) (.bad 120)))) (.branch 5 1 (.branch 2 3 (.branch 6 1 .skip (.branch 2 2 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 115))) (.branch 3 1 (.branch 4 1 .skip (.bad 141)) (.bad 153)))) (.branch 6 1 (.branch 3 1 .skip (.branch 4 1 .skip (.bad 139))) (.bad 168))) (.branch 6 1 (.branch 4 1 (.branch 2 2 .skip (.branch 3 1 .skip (.bad 169))) (.branch 2 2 (.branch 3 1 .skip (.bad 134)) (.bad 155))) (.bad 166))))
private theorem node72_ok : node72.valid bad endpoint (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3) 3 1) 0 4)=true := by decide +kernel

private def node73 : Tree 318 5 := (.branch 1 6 (.branch 2 2 (.branch 3 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 6 1 .skip (.bad 55)))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 53))) (.branch 5 1 (.branch 6 1 .skip (.bad 115)) (.bad 165)))) (.branch 3 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 120))) (.branch 5 1 (.branch 6 1 .skip (.bad 164)) (.bad 171))) (.branch 6 1 (.branch 2 3 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 116))) (.branch 4 1 (.branch 5 1 .skip (.bad 156)) (.bad 172))) (.bad 170)))) (.branch 4 1 (.branch 5 1 (.branch 2 2 .skip (.branch 6 1 .skip (.branch 2 3 (.branch 3 1 .skip (.bad 153)) (.bad 168)))) (.branch 6 1 (.branch 2 2 .skip (.branch 3 1 .skip (.bad 169))) (.bad 166))) (.branch 6 1 (.branch 5 1 (.branch 2 2 .skip (.branch 3 1 .skip (.bad 174))) (.branch 2 2 (.branch 3 1 .skip (.bad 134)) (.bad 155))) (.bad 173))))
private theorem node73_ok : node73.valid bad endpoint (put (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 1 5) 0 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3) 3 1)=true := by decide +kernel

private def node71 : Tree 318 5 := .branch 0 5 node72 node73
private theorem node71_ok : node71.valid bad endpoint (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node72_ok,node73_ok⟩

private def node74 : Tree 318 5 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 6 .skip (.branch 2 3 .skip (.bad 176))) (.bad 163)) (.branch 0 5 (.branch 1 6 (.branch 2 2 (.branch 6 1 .skip (.bad 53)) (.bad 143)) (.bad 151)) (.bad 175))) (.branch 1 6 (.branch 2 2 (.branch 5 1 (.branch 6 1 .skip (.bad 43)) (.bad 54)) (.bad 152)) (.bad 177)))
private theorem node74_ok : node74.valid bad endpoint (put (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 1 5) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3)=true := by decide +kernel

private def node70 : Tree 318 5 := .branch 3 2 node71 node74
private theorem node70_ok : node70.valid bad endpoint (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node71_ok,node74_ok⟩

private def node68 : Tree 318 5 := .branch 1 5 node69 node70
private theorem node68_ok : node68.valid bad endpoint (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node69_ok,node70_ok⟩

private def node75 : Tree 318 5 := (.branch 4 1 (.branch 5 1 (.branch 3 1 (.branch 1 5 .skip (.branch 6 1 .skip (.bad 150))) (.branch 3 2 (.branch 1 6 (.branch 6 1 .skip (.bad 122)) (.bad 179)) (.bad 167))) (.branch 1 5 (.branch 3 1 (.branch 6 1 .skip (.bad 120)) (.bad 146)) (.bad 178))) (.branch 3 1 (.branch 5 1 (.branch 1 6 (.branch 6 1 .skip (.bad 119)) (.bad 180)) (.bad 123)) (.bad 181)))
private theorem node75_ok : node75.valid bad endpoint (put (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4)=true := by decide +kernel

private def node67 : Tree 318 5 := .branch 2 4 node68 node75
private theorem node67_ok : node67.valid bad endpoint (put (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) 0 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node68_ok,node75_ok⟩

private def node61 : Tree 318 5 := .branch 0 4 node62 node67
private theorem node61_ok : node61.valid bad endpoint (put (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node62_ok,node67_ok⟩

private def node59 : Tree 318 5 := .branch 1 4 node60 node61
private theorem node59_ok : node59.valid bad endpoint (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node60_ok,node61_ok⟩

private def node53 : Tree 318 5 := .branch 0 3 node54 node59
private theorem node53_ok : node53.valid bad endpoint (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node54_ok,node59_ok⟩

private def node76 : Tree 318 5 := (.branch 5 1 (.branch 6 1 (.branch 3 1 (.branch 1 5 (.branch 0 5 .skip (.branch 1 4 .skip (.branch 4 1 .skip (.bad 184)))) (.branch 4 1 .skip (.bad 136))) (.branch 3 2 (.branch 4 1 (.branch 0 4 (.branch 1 6 .skip (.bad 128)) (.branch 1 5 .skip (.bad 185))) (.bad 138)) (.bad 148))) (.branch 0 3 (.branch 1 4 (.branch 3 1 (.branch 4 1 .skip (.bad 119)) (.bad 122)) (.bad 140)) (.bad 182))) (.branch 1 4 (.branch 3 1 (.branch 4 1 (.branch 6 1 .skip (.bad 120)) (.bad 123)) (.bad 124)) (.bad 183)))
private theorem node76_ok : node76.valid bad endpoint (put (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := by decide +kernel

private def node52 : Tree 318 5 := .branch 2 5 node53 node76
private theorem node52_ok : node52.valid bad endpoint (put (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node53_ok,node76_ok⟩

private def node50 : Tree 318 5 := .branch 1 3 node51 node52
private theorem node50_ok : node50.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node51_ok,node52_ok⟩

private def node48 : Tree 318 5 := .branch 1 2 node49 node50
private theorem node48_ok : node48.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 0 1) 0 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node49_ok,node50_ok⟩

private def node40 : Tree 318 5 := .branch 0 2 node41 node48
private theorem node40_ok : node40.valid bad endpoint (put (put (put lower 2 1) 1 1) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node41_ok,node48_ok⟩

private def node32 : Tree 318 5 := .branch 0 1 node33 node40
private theorem node32_ok : node32.valid bad endpoint (put (put lower 2 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node33_ok,node40_ok⟩

private def node30 : Tree 318 5 := .branch 1 1 node31 node32
private theorem node30_ok : node30.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 1 6)=true := Bool.and_eq_true_iff.mpr ⟨node31_ok,node32_ok⟩

private def node80 : Tree 318 5 := (.branch 0 5 (.branch 0 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 1 (.branch 2 2 .skip (.branch 4 1 .skip (.bad 191))) (.branch 2 2 (.branch 4 1 .skip (.bad 115)) (.bad 190)))) (.branch 2 2 (.branch 6 1 .skip (.branch 3 1 (.branch 4 1 .skip (.bad 55)) (.bad 53))) (.branch 4 1 (.branch 6 1 (.branch 2 3 .skip (.branch 3 1 .skip (.bad 132))) (.bad 120)) (.bad 192)))) (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 2 2 .skip (.branch 4 1 .skip (.bad 196)))) (.branch 4 1 .skip (.bad 139)))) (.branch 4 1 (.branch 3 1 (.branch 2 3 .skip (.bad 194)) (.branch 2 2 .skip (.bad 190))) (.branch 0 2 (.branch 2 2 (.branch 3 1 .skip (.bad 115)) (.bad 191)) (.bad 197)))) (.branch 3 1 (.branch 6 1 (.branch 4 1 (.branch 0 4 .skip (.branch 2 3 .skip (.bad 198))) (.branch 2 2 .skip (.bad 192))) (.bad 195)) (.branch 2 2 (.branch 4 1 (.branch 6 1 .skip (.bad 53)) (.bad 193)) (.bad 199))))) .skip)
private theorem node80_ok : node80.valid bad endpoint (put (put lower 2 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 2 4) 3 1) 2 3)=true := by decide +kernel

private def node81 : Tree 318 5 := (.branch 4 1 (.branch 0 5 (.branch 5 1 (.branch 6 1 (.branch 0 2 .skip (.branch 0 3 .skip (.branch 3 1 .skip (.bad 200)))) (.bad 130)) (.branch 0 1 (.branch 3 1 (.branch 6 1 .skip (.bad 120)) (.bad 133)) (.bad 144))) .skip) (.bad 187))
private theorem node81_ok : node81.valid bad endpoint (put (put (put lower 2 1) 1 7) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 2 4) 3 1)=true := by decide +kernel

private def node79 : Tree 318 5 := .branch 2 4 node80 node81
private theorem node79_ok : node79.valid bad endpoint (put (put lower 2 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 2 4) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node80_ok,node81_ok⟩

private def node82 : Tree 318 5 := (.branch 2 3 (.branch 5 1 (.branch 0 5 (.branch 4 1 (.branch 6 1 .skip (.bad 189)) (.branch 0 1 (.branch 2 2 (.branch 6 1 .skip (.bad 43)) (.bad 137)) (.bad 201))) .skip) (.bad 188)) (.bad 186))
private theorem node82_ok : node82.valid bad endpoint (put (put (put lower 2 1) 1 7) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 2 4)=true := by decide +kernel

private def node78 : Tree 318 5 := .branch 3 2 node79 node82
private theorem node78_ok : node78.valid bad endpoint (put (put lower 2 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node79_ok,node82_ok⟩

private def node83 : Tree 318 5 := (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 3 .skip (.branch 0 4 .skip (.bad 202))) (.bad 129)) (.bad 131)) (.bad 187)) (.bad 128))
private theorem node83_ok : node83.valid bad endpoint (put (put (put lower 2 1) 1 7) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7)=true := by decide +kernel

private def node77 : Tree 318 5 := .branch 2 5 node78 node83
private theorem node77_ok : node77.valid bad endpoint (put (put lower 2 1) 1 7) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node78_ok,node83_ok⟩

private def node29 : Tree 318 5 := .branch 1 7 node30 node77
private theorem node29_ok : node29.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node30_ok,node77_ok⟩

private def node85 : Tree 318 5 := (.branch 5 1 (.branch 2 5 (.branch 4 1 (.branch 6 1 (.branch 2 2 .skip (.branch 0 4 (.branch 3 2 (.branch 2 4 .skip (.branch 0 1 .skip (.branch 3 1 .skip (.bad 208)))) (.branch 0 3 (.branch 2 3 .skip (.bad 186)) (.bad 207))) .skip)) (.branch 2 4 (.branch 3 1 (.branch 2 3 (.branch 0 4 .skip .skip) (.branch 0 1 .skip (.bad 194))) (.branch 0 1 (.branch 2 2 (.branch 3 2 .skip (.bad 189)) (.bad 190)) (.bad 209))) (.bad 130))) (.branch 2 4 (.branch 0 4 (.branch 2 2 (.branch 3 2 (.branch 6 1 .skip (.bad 205)) (.branch 0 1 (.branch 6 1 .skip (.bad 43)) (.bad 201))) (.branch 3 1 (.branch 6 1 (.branch 0 3 .skip (.branch 2 3 .skip (.bad 211))) (.bad 191)) (.bad 210))) .skip) (.bad 187))) (.branch 0 2 (.branch 3 1 (.branch 4 1 (.branch 6 1 .skip (.bad 129)) (.bad 187)) (.bad 128)) (.bad 203))) (.branch 2 3 (.branch 3 2 (.branch 0 4 (.branch 4 1 (.branch 6 1 (.branch 2 2 .skip (.branch 0 1 .skip (.branch 3 1 .skip (.bad 199)))) (.bad 206)) (.branch 0 1 (.branch 2 2 (.branch 3 1 (.branch 6 1 .skip (.bad 55)) (.bad 193)) (.bad 192)) (.bad 212))) .skip) (.bad 188)) (.bad 204)))
private theorem node85_ok : node85.valid bad endpoint (put (put lower 2 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1) 0 4)=true := by decide +kernel

private def node86 : Tree 318 5 := .skip
private theorem node86_ok : node86.valid bad endpoint (put (put (put lower 2 1) 1 8) 0 5) (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1)=true := by decide +kernel

private def node84 : Tree 318 5 := .branch 0 5 node85 node86
private theorem node84_ok : node84.valid bad endpoint (put (put lower 2 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node85_ok,node86_ok⟩

private def node28 : Tree 318 5 := .branch 1 8 node29 node84
private theorem node28_ok : node28.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node29_ok,node84_ok⟩

private def node87 : Tree 318 5 := (.bad 7)
private theorem node87_ok : node87.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8)=true := by decide +kernel

private def node27 : Tree 318 5 := .branch 6 2 node28 node87
private theorem node27_ok : node27.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node28_ok,node87_ok⟩

private def node88 : Tree 318 5 := (.branch 0 3 (.branch 2 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 2 (.branch 6 2 (.branch 0 1 .skip (.branch 3 1 .skip (.bad 209))) (.bad 7)) (.bad 189))) (.branch 3 1 (.branch 6 1 .skip (.bad 206)) (.bad 214))) (.branch 3 2 (.branch 6 1 (.branch 5 1 .skip (.branch 0 1 (.branch 3 1 .skip (.bad 193)) (.bad 212))) (.bad 205)) (.bad 49))) (.branch 2 5 (.branch 6 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 1 .skip (.branch 2 3 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 215))) (.branch 2 4 (.branch 0 2 (.branch 3 2 .skip (.bad 186)) (.bad 217)) (.bad 216)))) (.bad 213)) (.branch 2 3 (.branch 3 1 (.branch 6 1 .skip (.bad 120)) (.bad 214)) (.bad 204))) (.branch 3 1 (.branch 5 1 (.branch 2 4 (.branch 6 1 (.branch 0 1 .skip (.branch 2 3 .skip (.bad 218))) (.bad 191)) (.bad 187)) (.bad 192)) (.bad 210))) (.bad 7)) (.bad 114))) .skip)
private theorem node88_ok : node88.valid bad endpoint (put (put lower 2 1) 1 9) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9)=true := by decide +kernel

private def node26 : Tree 318 5 := .branch 1 9 node27 node88
private theorem node26_ok : node26.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node27_ok,node88_ok⟩

private def node89 : Tree 318 5 := (.branch 0 3 (.branch 0 2 (.branch 2 2 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.bad 7)) (.branch 6 1 .skip (.bad 206))) (.branch 5 1 (.branch 6 1 .skip (.bad 205)) (.bad 51))) (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 49)) (.bad 222))) (.bad 42)) (.bad 214))) (.branch 3 2 (.branch 2 5 (.branch 6 2 (.branch 3 1 (.branch 4 1 (.branch 6 1 (.branch 5 1 (.branch 0 1 .skip (.branch 2 4 .skip (.bad 223))) (.branch 0 1 (.branch 2 3 .skip (.bad 204)) (.bad 224))) (.bad 213)) (.branch 2 3 (.branch 5 1 (.branch 6 1 .skip (.bad 191)) (.bad 192)) (.bad 221))) (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.bad 190)) (.bad 214)) (.bad 210)) (.bad 220))) (.bad 7)) (.bad 114)) (.bad 219))) .skip) .skip)
private theorem node89_ok : node89.valid bad endpoint (put (put lower 2 1) 1 10) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2)=true := by decide +kernel

private def node25 : Tree 318 5 := .branch 1 10 node26 node89
private theorem node25_ok : node25.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node26_ok,node89_ok⟩

private def node90 : Tree 318 5 := (.branch 5 1 (.branch 2 5 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 6 2 (.branch 4 1 (.branch 6 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 4 .skip (.bad 229)))) (.branch 1 5 (.branch 0 3 (.branch 2 4 .skip (.bad 228)) (.branch 2 3 .skip (.bad 230))) (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 7 .skip (.bad 233))) (.branch 1 6 .skip (.bad 234)))) (.branch 1 6 (.branch 2 2 .skip (.bad 232)) (.bad 231))) (.bad 225)))) (.bad 22)) (.branch 2 2 (.branch 6 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 227)) (.bad 235))) (.bad 43)) (.bad 226))) (.bad 19)) (.bad 99)) (.bad 99)) (.bad 99)) (.bad 9)) (.bad 105))
private theorem node90_ok : node90.valid bad endpoint (put (put lower 2 1) 3 3) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3)=true := by decide +kernel

private def node24 : Tree 318 5 := .branch 3 3 node25 node90
private theorem node24_ok : node24.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node25_ok,node90_ok⟩

private def node91 : Tree 318 5 := (.branch 2 3 (.branch 4 1 (.branch 5 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 6 1 (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 2 .skip (.bad 237))) (.branch 1 5 (.branch 2 2 .skip (.bad 238)) (.bad 236))) (.bad 109))) (.bad 22)) (.bad 109)) (.bad 109)) (.bad 109)) (.bad 109)) (.bad 26)) (.bad 25)) (.bad 111))
private theorem node91_ok : node91.valid bad endpoint (put (put lower 2 1) 3 4) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1)=true := by decide +kernel

private def node23 : Tree 318 5 := .branch 3 4 node24 node91
private theorem node23_ok : node23.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node24_ok,node91_ok⟩

private def node92 : Tree 318 5 := (.branch 3 2 (.branch 5 1 (.branch 2 5 (.branch 1 10 (.branch 1 9 (.branch 6 1 (.branch 2 3 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 1 .skip (.bad 241))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 2 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 1 .skip (.bad 245)))) (.branch 3 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 246))) (.branch 0 3 (.branch 1 6 .skip (.bad 243)) (.branch 1 4 .skip (.bad 247))))) (.branch 2 2 (.branch 3 1 .skip (.bad 241)) (.bad 244))))) (.branch 0 5 (.branch 0 4 (.branch 2 2 (.branch 3 1 .skip (.bad 241)) (.branch 0 1 (.branch 3 1 .skip (.bad 243)) (.bad 244))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 1 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 248))) (.branch 0 3 (.branch 1 5 .skip (.bad 242)) (.branch 1 3 .skip (.bad 249))))) (.bad 240)) (.bad 239)) (.bad 239)) (.bad 239)))) (.bad 29)) (.bad 100)) (.bad 100)) (.bad 11)) (.bad 107)) (.bad 112))
private theorem node92_ok : node92.valid bad endpoint (put (put lower 2 1) 4 2) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0)=true := by decide +kernel

private def node22 : Tree 318 5 := .branch 4 2 node23 node92
private theorem node22_ok : node22.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node23_ok,node92_ok⟩

private def node93 : Tree 318 5 := (.branch 4 1 (.branch 3 2 (.branch 5 1 (.branch 2 5 (.branch 2 4 (.branch 6 1 (.branch 3 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 2 2 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 5 .skip (.branch 0 5 (.branch 1 7 (.branch 0 2 .skip (.branch 2 3 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 258)) (.bad 256)))) (.branch 0 2 (.branch 1 8 (.branch 2 3 .skip (.bad 252)) (.bad 251)) (.bad 255))) (.branch 1 6 (.branch 2 3 .skip (.bad 256)) (.bad 257))))) (.branch 0 1 (.branch 2 2 .skip (.bad 251)) (.bad 250)))) (.branch 0 1 (.branch 2 2 (.row 1) (.bad 251)) (.bad 250))) (.branch 2 2 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 (.branch 0 1 .skip (.branch 1 7 .skip (.bad 260))) (.bad 253)) (.branch 1 6 .skip (.bad 259)))) (.bad 254))) (.bad 38)) (.bad 17)) (.bad 17)) (.bad 34)) (.bad 24)) (.bad 106))
private theorem node93_ok : node93.valid bad endpoint (put (put lower 2 1) 8 1) (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0)=true := by decide +kernel

private def node21 : Tree 318 5 := .branch 8 1 node22 node93
private theorem node21_ok : node21.valid bad endpoint (put lower 2 1) (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node22_ok,node93_ok⟩

private def node103 : Tree 318 5 := (.branch 1 1 .skip (.branch 1 9 (.branch 1 2 .skip (.branch 1 8 (.branch 3 1 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 2 2 .skip (.bad 267))))) (.branch 1 3 .skip (.branch 1 4 .skip (.branch 0 1 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 269))) (.branch 1 7 (.branch 0 2 .skip (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 270))) (.branch 1 5 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 271)) (.bad 272))))) (.branch 0 2 (.branch 2 2 .skip (.bad 269)) (.bad 268))))))) (.branch 0 5 (.branch 2 2 (.branch 3 1 .skip (.bad 264)) (.branch 0 1 (.branch 3 1 .skip (.bad 269)) (.bad 273))) .skip))) (.branch 0 3 (.branch 3 1 (.branch 2 2 .skip (.branch 0 1 (.row 2) (.bad 273))) (.bad 264)) .skip)))
private theorem node103_ok : node103.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9) 4 0) 8 0) 2 2)=true := by decide +kernel

private def node104 : Tree 318 5 := (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 9 (.branch 1 8 (.branch 1 7 (.branch 3 1 (.branch 1 3 .skip (.branch 0 1 (.branch 1 6 .skip (.branch 2 4 .skip (.bad 266))) (.branch 1 6 (.branch 0 2 .skip (.branch 2 4 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 274))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 5 .skip (.bad 276)) (.bad 277))))) (.branch 0 2 (.branch 2 4 .skip (.bad 266)) (.bad 275))))) (.bad 263)) (.bad 262)) (.bad 262)) (.bad 262))))
private theorem node104_ok : node104.valid bad endpoint (put (put (put lower 2 1) 7 1) 2 3) (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9) 4 0) 8 0)=true := by decide +kernel

private def node102 : Tree 318 5 := .branch 2 3 node103 node104
private theorem node102_ok : node102.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9) 4 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node103_ok,node104_ok⟩

private def node105 : Tree 318 5 := (.bad 39)
private theorem node105_ok : node105.valid bad endpoint (put (put (put lower 2 1) 7 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9) 4 0)=true := by decide +kernel

private def node101 : Tree 318 5 := .branch 8 1 node102 node105
private theorem node101_ok : node101.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node102_ok,node105_ok⟩

private def node106 : Tree 318 5 := (.branch 2 2 (.branch 3 1 (.branch 8 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 265)) (.bad 278))) (.branch 1 6 .skip (.bad 279)))) (.bad 39)) (.bad 71)) (.bad 261))
private theorem node106_ok : node106.valid bad endpoint (put (put (put lower 2 1) 7 1) 4 1) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9)=true := by decide +kernel

private def node100 : Tree 318 5 := .branch 4 1 node101 node106
private theorem node100_ok : node100.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node101_ok,node106_ok⟩

private def node107 : Tree 318 5 := (.bad 103)
private theorem node107_ok : node107.valid bad endpoint (put (put (put lower 2 1) 7 1) 1 10) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4)=true := by decide +kernel

private def node99 : Tree 318 5 := .branch 1 10 node100 node107
private theorem node99_ok : node99.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node100_ok,node107_ok⟩

private def node108 : Tree 318 5 := (.bad 16)
private theorem node108_ok : node108.valid bad endpoint (put (put (put lower 2 1) 7 1) 2 5) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1)=true := by decide +kernel

private def node98 : Tree 318 5 := .branch 2 5 node99 node108
private theorem node98_ok : node98.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node99_ok,node108_ok⟩

private def node109 : Tree 318 5 := (.bad 30)
private theorem node109_ok : node109.valid bad endpoint (put (put (put lower 2 1) 7 1) 4 2) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0)=true := by decide +kernel

private def node97 : Tree 318 5 := .branch 4 2 node98 node109
private theorem node97_ok : node97.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node98_ok,node109_ok⟩

private def node110 : Tree 318 5 := (.bad 37)
private theorem node110_ok : node110.valid bad endpoint (put (put (put lower 2 1) 7 1) 6 1) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0)=true := by decide +kernel

private def node96 : Tree 318 5 := .branch 6 1 node97 node110
private theorem node96_ok : node96.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node97_ok,node110_ok⟩

private def node111 : Tree 318 5 := (.bad 108)
private theorem node111_ok : node111.valid bad endpoint (put (put (put lower 2 1) 7 1) 5 1) (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1)=true := by decide +kernel

private def node95 : Tree 318 5 := .branch 5 1 node96 node111
private theorem node95_ok : node95.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put (put upper 3 4) 4 2) 5 1) 2 5) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node96_ok,node111_ok⟩

private def node112 : Tree 318 5 := (.bad 113)
private theorem node112_ok : node112.valid bad endpoint (put (put (put lower 2 1) 7 1) 3 2) (put (put (put (put upper 3 4) 4 2) 5 1) 2 5)=true := by decide +kernel

private def node94 : Tree 318 5 := .branch 3 2 node95 node112
private theorem node94_ok : node94.valid bad endpoint (put (put lower 2 1) 7 1) (put (put (put (put upper 3 4) 4 2) 5 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node95_ok,node112_ok⟩

private def node20 : Tree 318 5 := .branch 7 1 node21 node94
private theorem node20_ok : node20.valid bad endpoint (put lower 2 1) (put (put (put (put upper 3 4) 4 2) 5 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node21_ok,node94_ok⟩

private def node121 : Tree 318 5 := (.branch 2 9 (.branch 8 1 (.branch 3 1 (.branch 4 1 (.branch 1 2 .skip (.branch 0 1 .skip (.branch 2 8 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 7 .skip (.branch 0 5 (.row 3) (.bad 289)))))) (.branch 0 5 (.branch 1 3 .skip (.bad 288)) (.bad 287))))) (.branch 1 4 (.branch 2 8 (.branch 0 5 (.branch 0 1 .skip (.branch 2 7 (.branch 0 2 .skip (.branch 1 3 .skip (.bad 291))) (.branch 1 2 .skip (.bad 292)))) (.branch 1 1 .skip (.branch 1 2 (.branch 2 7 .skip (.bad 293)) (.bad 290)))) (.bad 10)) (.bad 284))) (.branch 1 4 (.branch 1 3 (.branch 4 1 (.branch 2 8 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 7 .skip (.bad 299)))) (.branch 0 3 (.branch 1 2 .skip (.bad 296)) (.bad 295))) (.bad 286)) (.branch 2 7 (.branch 0 5 (.branch 4 1 .skip (.bad 286)) (.bad 298)) (.bad 297))) (.branch 0 1 (.branch 2 7 (.branch 4 1 .skip (.bad 286)) (.bad 297)) (.bad 294)))) (.bad 17)) (.branch 1 2 (.branch 3 1 (.branch 4 1 (.branch 8 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 300))) (.bad 17)) (.bad 10)) (.bad 8)) (.bad 281)))
private theorem node121_ok : node121.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4) 5 0) 2 10) 2 9)=true := by decide +kernel

private def node122 : Tree 318 5 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 8 1 .skip (.bad 17)) (.bad 10)) (.bad 8)) (.bad 1)) (.bad 0))
private theorem node122_ok : node122.valid bad endpoint (put (put (put lower 2 1) 2 6) 2 10) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4) 5 0) 2 10)=true := by decide +kernel

private def node120 : Tree 318 5 := .branch 2 10 node121 node122
private theorem node120_ok : node120.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4) 5 0) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node121_ok,node122_ok⟩

private def node123 : Tree 318 5 := (.branch 0 1 (.branch 1 1 (.branch 3 1 (.branch 4 1 (.branch 8 1 (.row 4) (.bad 17)) (.bad 10)) (.bad 8)) (.bad 1)) (.bad 0))
private theorem node123_ok : node123.valid bad endpoint (put (put (put lower 2 1) 2 6) 2 11) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4) 5 0)=true := by decide +kernel

private def node119 : Tree 318 5 := .branch 2 11 node120 node123
private theorem node119_ok : node119.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node120_ok,node123_ok⟩

private def node124 : Tree 318 5 := (.branch 2 7 (.branch 3 1 (.branch 4 1 (.branch 8 1 (.branch 0 3 (.branch 1 4 .skip (.bad 285)) (.branch 1 2 .skip (.bad 301))) (.bad 34)) (.bad 123)) (.bad 124)) (.bad 13))
private theorem node124_ok : node124.valid bad endpoint (put (put (put lower 2 1) 2 6) 5 1) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4)=true := by decide +kernel

private def node118 : Tree 318 5 := .branch 5 1 node119 node124
private theorem node118_ok : node118.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1) 1 4)=true := Bool.and_eq_true_iff.mpr ⟨node119_ok,node124_ok⟩

private def node125 : Tree 318 5 := (.branch 1 8 (.branch 2 7 (.branch 4 1 (.branch 5 1 (.branch 0 5 (.branch 0 4 (.branch 3 1 (.branch 8 1 (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 302))) (.branch 0 1 .skip (.bad 303))) (.bad 17)) (.branch 0 1 (.branch 1 6 (.branch 8 1 .skip (.bad 254)) (.bad 128)) (.bad 294))) (.bad 280)) (.bad 280)) (.bad 285)) (.bad 284)) (.bad 282)) (.bad 2))
private theorem node125_ok : node125.valid bad endpoint (put (put (put lower 2 1) 2 6) 1 5) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1)=true := by decide +kernel

private def node117 : Tree 318 5 := .branch 1 5 node118 node125
private theorem node117_ok : node117.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1) 3 1)=true := Bool.and_eq_true_iff.mpr ⟨node118_ok,node125_ok⟩

private def node126 : Tree 318 5 := (.branch 2 7 (.branch 1 5 (.branch 3 3 (.branch 4 1 (.branch 5 1 (.branch 1 2 (.branch 8 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 304))) (.bad 24)) (.branch 0 1 (.branch 1 3 (.branch 8 1 .skip (.bad 24)) (.bad 283)) (.bad 305))) (.bad 117)) (.bad 121)) (.bad 9)) (.bad 283)) (.bad 110))
private theorem node126_ok : node126.valid bad endpoint (put (put (put lower 2 1) 2 6) 3 2) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1)=true := by decide +kernel

private def node116 : Tree 318 5 := .branch 3 2 node117 node126
private theorem node116_ok : node116.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node117_ok,node126_ok⟩

private def node127 : Tree 318 5 := (.bad 11)
private theorem node127_ok : node127.valid bad endpoint (put (put (put lower 2 1) 2 6) 4 2) (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0)=true := by decide +kernel

private def node115 : Tree 318 5 := .branch 4 2 node116 node127
private theorem node115_ok : node115.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put (put upper 3 4) 4 2) 5 1) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node116_ok,node127_ok⟩

private def node128 : Tree 318 5 := (.bad 16)
private theorem node128_ok : node128.valid bad endpoint (put (put (put lower 2 1) 2 6) 7 1) (put (put (put (put upper 3 4) 4 2) 5 1) 6 0)=true := by decide +kernel

private def node114 : Tree 318 5 := .branch 7 1 node115 node128
private theorem node114_ok : node114.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put (put upper 3 4) 4 2) 5 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node115_ok,node128_ok⟩

private def node129 : Tree 318 5 := (.bad 15)
private theorem node129_ok : node129.valid bad endpoint (put (put (put lower 2 1) 2 6) 6 1) (put (put (put upper 3 4) 4 2) 5 1)=true := by decide +kernel

private def node113 : Tree 318 5 := .branch 6 1 node114 node129
private theorem node113_ok : node113.valid bad endpoint (put (put lower 2 1) 2 6) (put (put (put upper 3 4) 4 2) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node114_ok,node129_ok⟩

private def node19 : Tree 318 5 := .branch 2 6 node20 node113
private theorem node19_ok : node19.valid bad endpoint (put lower 2 1) (put (put (put upper 3 4) 4 2) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node20_ok,node113_ok⟩

private def node130 : Tree 318 5 := (.branch 3 1 (.branch 4 1 (.branch 2 6 (.branch 2 3 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 306))) (.branch 1 7 (.branch 2 2 .skip (.bad 307)) (.bad 308))) (.bad 102))) (.bad 34)) (.bad 36)) (.bad 35)) (.bad 14)) (.bad 14)) (.bad 27)) (.bad 104))
private theorem node130_ok : node130.valid bad endpoint (put (put lower 2 1) 5 2) (put (put upper 3 4) 4 2)=true := by decide +kernel

private def node18 : Tree 318 5 := .branch 5 2 node19 node130
private theorem node18_ok : node18.valid bad endpoint (put lower 2 1) (put (put upper 3 4) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node19_ok,node130_ok⟩

private def node131 : Tree 318 5 := (.branch 2 2 (.branch 3 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 101)) (.branch 0 3 (.branch 1 6 .skip (.bad 310)) (.bad 309)))) (.bad 31)) (.bad 30)) (.bad 29)) (.bad 32)) (.bad 18)) (.bad 12))
private theorem node131_ok : node131.valid bad endpoint (put (put lower 2 1) 4 3) (put upper 3 4)=true := by decide +kernel

private def node17 : Tree 318 5 := .branch 4 3 node18 node131
private theorem node17_ok : node17.valid bad endpoint (put lower 2 1) (put upper 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node18_ok,node131_ok⟩

private def node132 : Tree 318 5 := (.bad 6)
private theorem node132_ok : node132.valid bad endpoint (put (put lower 2 1) 3 5) upper=true := by decide +kernel

private def node16 : Tree 318 5 := .branch 3 5 node17 node132
private theorem node16_ok : node16.valid bad endpoint (put lower 2 1) upper=true := Bool.and_eq_true_iff.mpr ⟨node17_ok,node132_ok⟩

private def node0 : Tree 318 5 := .branch 2 1 node1 node16
private theorem node0_ok : node0.valid bad endpoint lower upper=true := Bool.and_eq_true_iff.mpr ⟨node1_ok,node16_ok⟩
theorem integer_census (x : Row) (high : Fits x upper) (slots : x 0+x 1≤11) (many : 33≤loads x) (safe : ∀ i,¬Fits (bad i).p x) :
    ∃ i,x=endpoint i := by
  have low : Fits lower x := by intro j; fin_cases j <;> exact Nat.zero_le _
  exact node0.sound bad endpoint x slots many safe lower upper node0_ok low high

end Exhaustive44

namespace Exhaustive44
open CertifyProfiles44
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem good0 : ∀ j : Fin 8,Valid (catalogue[0+j.val]!) := by decide +kernel
private theorem good8 : ∀ j : Fin 8,Valid (catalogue[8+j.val]!) := by decide +kernel
private theorem good16 : ∀ j : Fin 8,Valid (catalogue[16+j.val]!) := by decide +kernel
private theorem good24 : ∀ j : Fin 8,Valid (catalogue[24+j.val]!) := by decide +kernel
private theorem good32 : ∀ j : Fin 8,Valid (catalogue[32+j.val]!) := by decide +kernel
private theorem good40 : ∀ j : Fin 8,Valid (catalogue[40+j.val]!) := by decide +kernel
private theorem good48 : ∀ j : Fin 8,Valid (catalogue[48+j.val]!) := by decide +kernel
private theorem good56 : ∀ j : Fin 8,Valid (catalogue[56+j.val]!) := by decide +kernel
private theorem good64 : ∀ j : Fin 8,Valid (catalogue[64+j.val]!) := by decide +kernel
private theorem good72 : ∀ j : Fin 8,Valid (catalogue[72+j.val]!) := by decide +kernel
private theorem good80 : ∀ j : Fin 8,Valid (catalogue[80+j.val]!) := by decide +kernel
private theorem good88 : ∀ j : Fin 8,Valid (catalogue[88+j.val]!) := by decide +kernel
private theorem good96 : ∀ j : Fin 8,Valid (catalogue[96+j.val]!) := by decide +kernel
private theorem good104 : ∀ j : Fin 8,Valid (catalogue[104+j.val]!) := by decide +kernel
private theorem good112 : ∀ j : Fin 8,Valid (catalogue[112+j.val]!) := by decide +kernel
private theorem good120 : ∀ j : Fin 8,Valid (catalogue[120+j.val]!) := by decide +kernel
private theorem good128 : ∀ j : Fin 8,Valid (catalogue[128+j.val]!) := by decide +kernel
private theorem good136 : ∀ j : Fin 8,Valid (catalogue[136+j.val]!) := by decide +kernel
private theorem good144 : ∀ j : Fin 8,Valid (catalogue[144+j.val]!) := by decide +kernel
private theorem good152 : ∀ j : Fin 8,Valid (catalogue[152+j.val]!) := by decide +kernel
private theorem good160 : ∀ j : Fin 8,Valid (catalogue[160+j.val]!) := by decide +kernel
private theorem good168 : ∀ j : Fin 8,Valid (catalogue[168+j.val]!) := by decide +kernel
private theorem good176 : ∀ j : Fin 8,Valid (catalogue[176+j.val]!) := by decide +kernel
private theorem good184 : ∀ j : Fin 8,Valid (catalogue[184+j.val]!) := by decide +kernel
private theorem good192 : ∀ j : Fin 8,Valid (catalogue[192+j.val]!) := by decide +kernel
private theorem good200 : ∀ j : Fin 8,Valid (catalogue[200+j.val]!) := by decide +kernel
private theorem good208 : ∀ j : Fin 8,Valid (catalogue[208+j.val]!) := by decide +kernel
private theorem good216 : ∀ j : Fin 8,Valid (catalogue[216+j.val]!) := by decide +kernel
private theorem good224 : ∀ j : Fin 8,Valid (catalogue[224+j.val]!) := by decide +kernel
private theorem good232 : ∀ j : Fin 8,Valid (catalogue[232+j.val]!) := by decide +kernel
private theorem good240 : ∀ j : Fin 8,Valid (catalogue[240+j.val]!) := by decide +kernel
private theorem good248 : ∀ j : Fin 8,Valid (catalogue[248+j.val]!) := by decide +kernel
private theorem good256 : ∀ j : Fin 8,Valid (catalogue[256+j.val]!) := by decide +kernel
private theorem good264 : ∀ j : Fin 8,Valid (catalogue[264+j.val]!) := by decide +kernel
private theorem good272 : ∀ j : Fin 8,Valid (catalogue[272+j.val]!) := by decide +kernel
private theorem good280 : ∀ j : Fin 8,Valid (catalogue[280+j.val]!) := by decide +kernel
private theorem good288 : ∀ j : Fin 8,Valid (catalogue[288+j.val]!) := by decide +kernel
private theorem good296 : ∀ j : Fin 8,Valid (catalogue[296+j.val]!) := by decide +kernel
private theorem good304 : ∀ j : Fin 8,Valid (catalogue[304+j.val]!) := by decide +kernel
private theorem good312 : ∀ j : Fin 6,Valid (catalogue[312+j.val]!) := by decide +kernel
theorem all_valid (i : Fin 318) : Valid (bad i) := by
  have hi := i.isLt
  by_cases h0 : i.val<8
  · let j : Fin 8 := ⟨i.val-0,by omega⟩
    have eq : 0+j.val=i.val := by dsimp [j]; omega
    have g := good0 j
    simpa only [eq,bad] using g
  by_cases h8 : i.val<16
  · let j : Fin 8 := ⟨i.val-8,by omega⟩
    have eq : 8+j.val=i.val := by dsimp [j]; omega
    have g := good8 j
    simpa only [eq,bad] using g
  by_cases h16 : i.val<24
  · let j : Fin 8 := ⟨i.val-16,by omega⟩
    have eq : 16+j.val=i.val := by dsimp [j]; omega
    have g := good16 j
    simpa only [eq,bad] using g
  by_cases h24 : i.val<32
  · let j : Fin 8 := ⟨i.val-24,by omega⟩
    have eq : 24+j.val=i.val := by dsimp [j]; omega
    have g := good24 j
    simpa only [eq,bad] using g
  by_cases h32 : i.val<40
  · let j : Fin 8 := ⟨i.val-32,by omega⟩
    have eq : 32+j.val=i.val := by dsimp [j]; omega
    have g := good32 j
    simpa only [eq,bad] using g
  by_cases h40 : i.val<48
  · let j : Fin 8 := ⟨i.val-40,by omega⟩
    have eq : 40+j.val=i.val := by dsimp [j]; omega
    have g := good40 j
    simpa only [eq,bad] using g
  by_cases h48 : i.val<56
  · let j : Fin 8 := ⟨i.val-48,by omega⟩
    have eq : 48+j.val=i.val := by dsimp [j]; omega
    have g := good48 j
    simpa only [eq,bad] using g
  by_cases h56 : i.val<64
  · let j : Fin 8 := ⟨i.val-56,by omega⟩
    have eq : 56+j.val=i.val := by dsimp [j]; omega
    have g := good56 j
    simpa only [eq,bad] using g
  by_cases h64 : i.val<72
  · let j : Fin 8 := ⟨i.val-64,by omega⟩
    have eq : 64+j.val=i.val := by dsimp [j]; omega
    have g := good64 j
    simpa only [eq,bad] using g
  by_cases h72 : i.val<80
  · let j : Fin 8 := ⟨i.val-72,by omega⟩
    have eq : 72+j.val=i.val := by dsimp [j]; omega
    have g := good72 j
    simpa only [eq,bad] using g
  by_cases h80 : i.val<88
  · let j : Fin 8 := ⟨i.val-80,by omega⟩
    have eq : 80+j.val=i.val := by dsimp [j]; omega
    have g := good80 j
    simpa only [eq,bad] using g
  by_cases h88 : i.val<96
  · let j : Fin 8 := ⟨i.val-88,by omega⟩
    have eq : 88+j.val=i.val := by dsimp [j]; omega
    have g := good88 j
    simpa only [eq,bad] using g
  by_cases h96 : i.val<104
  · let j : Fin 8 := ⟨i.val-96,by omega⟩
    have eq : 96+j.val=i.val := by dsimp [j]; omega
    have g := good96 j
    simpa only [eq,bad] using g
  by_cases h104 : i.val<112
  · let j : Fin 8 := ⟨i.val-104,by omega⟩
    have eq : 104+j.val=i.val := by dsimp [j]; omega
    have g := good104 j
    simpa only [eq,bad] using g
  by_cases h112 : i.val<120
  · let j : Fin 8 := ⟨i.val-112,by omega⟩
    have eq : 112+j.val=i.val := by dsimp [j]; omega
    have g := good112 j
    simpa only [eq,bad] using g
  by_cases h120 : i.val<128
  · let j : Fin 8 := ⟨i.val-120,by omega⟩
    have eq : 120+j.val=i.val := by dsimp [j]; omega
    have g := good120 j
    simpa only [eq,bad] using g
  by_cases h128 : i.val<136
  · let j : Fin 8 := ⟨i.val-128,by omega⟩
    have eq : 128+j.val=i.val := by dsimp [j]; omega
    have g := good128 j
    simpa only [eq,bad] using g
  by_cases h136 : i.val<144
  · let j : Fin 8 := ⟨i.val-136,by omega⟩
    have eq : 136+j.val=i.val := by dsimp [j]; omega
    have g := good136 j
    simpa only [eq,bad] using g
  by_cases h144 : i.val<152
  · let j : Fin 8 := ⟨i.val-144,by omega⟩
    have eq : 144+j.val=i.val := by dsimp [j]; omega
    have g := good144 j
    simpa only [eq,bad] using g
  by_cases h152 : i.val<160
  · let j : Fin 8 := ⟨i.val-152,by omega⟩
    have eq : 152+j.val=i.val := by dsimp [j]; omega
    have g := good152 j
    simpa only [eq,bad] using g
  by_cases h160 : i.val<168
  · let j : Fin 8 := ⟨i.val-160,by omega⟩
    have eq : 160+j.val=i.val := by dsimp [j]; omega
    have g := good160 j
    simpa only [eq,bad] using g
  by_cases h168 : i.val<176
  · let j : Fin 8 := ⟨i.val-168,by omega⟩
    have eq : 168+j.val=i.val := by dsimp [j]; omega
    have g := good168 j
    simpa only [eq,bad] using g
  by_cases h176 : i.val<184
  · let j : Fin 8 := ⟨i.val-176,by omega⟩
    have eq : 176+j.val=i.val := by dsimp [j]; omega
    have g := good176 j
    simpa only [eq,bad] using g
  by_cases h184 : i.val<192
  · let j : Fin 8 := ⟨i.val-184,by omega⟩
    have eq : 184+j.val=i.val := by dsimp [j]; omega
    have g := good184 j
    simpa only [eq,bad] using g
  by_cases h192 : i.val<200
  · let j : Fin 8 := ⟨i.val-192,by omega⟩
    have eq : 192+j.val=i.val := by dsimp [j]; omega
    have g := good192 j
    simpa only [eq,bad] using g
  by_cases h200 : i.val<208
  · let j : Fin 8 := ⟨i.val-200,by omega⟩
    have eq : 200+j.val=i.val := by dsimp [j]; omega
    have g := good200 j
    simpa only [eq,bad] using g
  by_cases h208 : i.val<216
  · let j : Fin 8 := ⟨i.val-208,by omega⟩
    have eq : 208+j.val=i.val := by dsimp [j]; omega
    have g := good208 j
    simpa only [eq,bad] using g
  by_cases h216 : i.val<224
  · let j : Fin 8 := ⟨i.val-216,by omega⟩
    have eq : 216+j.val=i.val := by dsimp [j]; omega
    have g := good216 j
    simpa only [eq,bad] using g
  by_cases h224 : i.val<232
  · let j : Fin 8 := ⟨i.val-224,by omega⟩
    have eq : 224+j.val=i.val := by dsimp [j]; omega
    have g := good224 j
    simpa only [eq,bad] using g
  by_cases h232 : i.val<240
  · let j : Fin 8 := ⟨i.val-232,by omega⟩
    have eq : 232+j.val=i.val := by dsimp [j]; omega
    have g := good232 j
    simpa only [eq,bad] using g
  by_cases h240 : i.val<248
  · let j : Fin 8 := ⟨i.val-240,by omega⟩
    have eq : 240+j.val=i.val := by dsimp [j]; omega
    have g := good240 j
    simpa only [eq,bad] using g
  by_cases h248 : i.val<256
  · let j : Fin 8 := ⟨i.val-248,by omega⟩
    have eq : 248+j.val=i.val := by dsimp [j]; omega
    have g := good248 j
    simpa only [eq,bad] using g
  by_cases h256 : i.val<264
  · let j : Fin 8 := ⟨i.val-256,by omega⟩
    have eq : 256+j.val=i.val := by dsimp [j]; omega
    have g := good256 j
    simpa only [eq,bad] using g
  by_cases h264 : i.val<272
  · let j : Fin 8 := ⟨i.val-264,by omega⟩
    have eq : 264+j.val=i.val := by dsimp [j]; omega
    have g := good264 j
    simpa only [eq,bad] using g
  by_cases h272 : i.val<280
  · let j : Fin 8 := ⟨i.val-272,by omega⟩
    have eq : 272+j.val=i.val := by dsimp [j]; omega
    have g := good272 j
    simpa only [eq,bad] using g
  by_cases h280 : i.val<288
  · let j : Fin 8 := ⟨i.val-280,by omega⟩
    have eq : 280+j.val=i.val := by dsimp [j]; omega
    have g := good280 j
    simpa only [eq,bad] using g
  by_cases h288 : i.val<296
  · let j : Fin 8 := ⟨i.val-288,by omega⟩
    have eq : 288+j.val=i.val := by dsimp [j]; omega
    have g := good288 j
    simpa only [eq,bad] using g
  by_cases h296 : i.val<304
  · let j : Fin 8 := ⟨i.val-296,by omega⟩
    have eq : 296+j.val=i.val := by dsimp [j]; omega
    have g := good296 j
    simpa only [eq,bad] using g
  by_cases h304 : i.val<312
  · let j : Fin 8 := ⟨i.val-304,by omega⟩
    have eq : 304+j.val=i.val := by dsimp [j]; omega
    have g := good304 j
    simpa only [eq,bad] using g
  by_cases h312 : i.val<318
  · let j : Fin 6 := ⟨i.val-312,by omega⟩
    have eq : 312+j.val=i.val := by dsimp [j]; omega
    have g := good312 j
    simpa only [eq,bad] using g
  omega
end Exhaustive44

namespace Exhaustive44
open CertifyProfiles44
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Packing37 BoundaryBlocks BoundaryCuts
theorem sampled {c : Code (V 44) 44 73} (I : Finset (Block c)) (many : 33≤loads (counts I)) :
    ∃ i,(counts I : Row)=endpoint i := by
  have safe (i) := CertifyProfiles44.excludes I (bad i) (all_valid i)
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits Boundary44.boundary (by decide) I
  let x : Row := counts I
  have bound2 : x 2≤11 := by
    by_contra! high
    apply safe 311
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 12≤x 2 by omega)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have bound3 : x 3≤5 := by
    by_contra! high
    apply safe 312
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 6≤x 3 by omega)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have bound4 : x 4≤3 := by
    by_contra! high
    apply safe 313
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 4≤x 4 by omega)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have bound5 : x 5≤2 := by
    by_contra! high
    apply safe 314
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 3≤x 5 by omega)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have bound6 : x 6≤2 := by
    by_contra! high
    apply safe 315
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 3≤x 6 by omega)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have bound7 : x 7≤1 := by
    by_contra! high
    apply safe 316
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 2≤x 7 by omega)
    · exact Nat.zero_le _
  have bound8 : x 8≤1 := by
    by_contra! high
    apply safe 317
    intro t
    fin_cases t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (show 2≤x 8 by omega)
  have high : Fits x upper := by
    intro t
    fin_cases t
    · exact cubes
    · exact quints
    · exact bound2
    · exact bound3
    · exact bound4
    · exact bound5
    · exact bound6
    · exact bound7
    · exact bound8
  exact integer_census x high slots many safe

#print axioms sampled
end Exhaustive44

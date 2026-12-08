import Bounds50
import Boxes50Part1
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node97 : Tree 2205 125 := .branch 4 2 node98 node101
theorem node97_ok : node97.valid bad endpoint (put (put lower 1 8) 0 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4) 5 1) 0 3)=true := Bool.and_eq_true_iff.mpr ⟨node98_ok,node101_ok⟩

def node95 : Tree 2205 125 := .branch 0 1 node96 node97
theorem node95_ok : node95.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4) 5 1) 0 3)=true := Bool.and_eq_true_iff.mpr ⟨node96_ok,node97_ok⟩

def node102 : Tree 2205 125 := .skip
theorem node102_ok : node102.valid bad endpoint (put (put lower 1 8) 0 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4) 5 1)=true := by decide +kernel

def node94 : Tree 2205 125 := .branch 0 4 node95 node102
theorem node94_ok : node94.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node95_ok,node102_ok⟩

def node103 : Tree 2205 125 := (.branch 8 1 (.branch 0 4 (.branch 7 1 (.branch 9 1 (.branch 6 1 (.branch 0 1 .skip (.branch 4 2 .skip (.bad 161))) (.branch 4 1 .skip (.bad 159))) (.bad 174)) (.branch 0 1 (.branch 4 1 (.branch 6 1 (.branch 9 1 .skip (.bad 141)) (.bad 142)) (.bad 136)) (.bad 185))) .skip) (.bad 173))
theorem node103_ok : node103.valid bad endpoint (put (put lower 1 8) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4)=true := by decide +kernel

def node93 : Tree 2205 125 := .branch 5 2 node94 node103
theorem node93_ok : node93.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8) 0 4)=true := Bool.and_eq_true_iff.mpr ⟨node94_ok,node103_ok⟩

def node104 : Tree 2205 125 := .skip
theorem node104_ok : node104.valid bad endpoint (put (put lower 1 8) 0 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8)=true := by decide +kernel

def node92 : Tree 2205 125 := .branch 0 5 node93 node104
theorem node92_ok : node92.valid bad endpoint (put lower 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node93_ok,node104_ok⟩

def node16 : Tree 2205 125 := .branch 1 8 node17 node92
theorem node16_ok : node16.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node17_ok,node92_ok⟩

def node107 : Tree 2205 125 := (.branch 5 2 (.branch 0 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 9 1 .skip (.bad 144)))) (.branch 6 1 (.branch 7 1 .skip (.branch 9 1 .skip (.bad 141))) (.branch 7 1 (.branch 9 1 .skip (.bad 129)) (.bad 175)))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 9 1 .skip (.bad 137))) (.branch 9 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad 138))) (.bad 178))) (.branch 7 1 (.branch 9 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad 166))) (.bad 176)) (.bad 190)))) (.branch 7 1 (.branch 4 2 (.branch 9 1 .skip (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 129))) (.branch 5 1 (.branch 6 1 .skip (.bad 178)) (.bad 176)))) (.branch 9 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 166))) (.bad 180))) (.branch 5 1 (.branch 9 1 (.branch 4 1 .skip (.branch 6 1 .skip (.bad 183))) (.bad 191)) (.branch 4 1 (.branch 6 1 (.branch 9 1 .skip (.bad 141)) (.bad 175)) (.bad 190))))) (.branch 6 1 (.branch 4 2 (.branch 9 1 (.branch 7 1 .skip (.branch 0 1 (.branch 4 1 .skip (.bad 136)) (.bad 185))) (.bad 174)) (.bad 186)) (.bad 188)))
theorem node107_ok : node107.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 0 2) 8 0)=true := by decide +kernel

def node108 : Tree 2205 125 := (.branch 4 2 (.branch 5 2 (.branch 9 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 143))) (.branch 6 1 (.branch 7 1 .skip (.bad 140)) (.bad 181))) (.branch 6 1 (.branch 7 1 (.branch 0 1 .skip (.branch 5 1 .skip (.bad 182))) (.bad 179)) (.bad 177))) (.bad 189)) (.bad 173)) (.bad 187))
theorem node108_ok : node108.valid bad endpoint (put (put lower 1 9) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 0 2)=true := by decide +kernel

def node106 : Tree 2205 125 := .branch 8 1 node107 node108
theorem node106_ok : node106.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node107_ok,node108_ok⟩

def node109 : Tree 2205 125 := .skip
theorem node109_ok : node109.valid bad endpoint (put (put lower 1 9) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9)=true := by decide +kernel

def node105 : Tree 2205 125 := .branch 0 3 node106 node109
theorem node105_ok : node105.valid bad endpoint (put lower 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node106_ok,node109_ok⟩

def node15 : Tree 2205 125 := .branch 1 9 node16 node105
theorem node15_ok : node15.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node16_ok,node105_ok⟩

def node110 : Tree 2205 125 := (.branch 0 3 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 5 2 (.branch 0 2 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 4 2 (.branch 5 1 .skip (.bad 176)) (.bad 192)))) .skip) (.branch 0 2 (.branch 4 2 (.branch 9 1 .skip (.bad 174)) (.bad 186)) .skip)) (.branch 0 2 (.branch 4 2 (.branch 5 2 (.branch 9 1 (.branch 4 1 .skip (.branch 5 1 .skip (.bad 196))) (.bad 189)) (.bad 173)) (.bad 187)) .skip)) (.branch 0 2 (.branch 5 2 (.branch 5 1 (.branch 8 1 (.branch 9 1 (.branch 0 1 .skip (.branch 4 2 .skip (.bad 197))) (.branch 0 1 (.branch 4 1 .skip (.bad 137)) (.bad 191))) (.bad 195)) (.branch 4 1 (.branch 8 1 (.branch 9 1 .skip (.bad 141)) (.bad 140)) (.bad 190))) (.bad 193)) .skip)) (.branch 0 2 (.branch 5 2 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 0 1 (.branch 4 2 .skip (.bad 166)) (.bad 199)))) (.bad 194)) (.branch 4 1 (.branch 5 1 (.branch 9 1 .skip (.bad 135)) (.bad 181)) (.bad 177))) (.branch 4 1 (.branch 5 1 (.branch 8 1 (.branch 9 1 .skip (.bad 144)) (.bad 143)) (.bad 175)) (.bad 198))) (.bad 188)) .skip)) .skip)
theorem node110_ok : node110.valid bad endpoint (put lower 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2)=true := by decide +kernel

def node14 : Tree 2205 125 := .branch 1 10 node15 node110
theorem node14_ok : node14.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node15_ok,node110_ok⟩

def node111 : Tree 2205 125 := (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 4 2 (.branch 9 1 (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 10 (.branch 1 3 .skip (.branch 1 9 (.branch 4 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 201)) (.bad 202)))) (.branch 0 3 (.branch 4 1 .skip (.bad 201)) .skip))) (.branch 0 1 (.branch 4 1 .skip (.bad 201)) (.bad 200))))) (.bad 81)) (.bad 124)) (.bad 80)) (.bad 79)) (.bad 78))
theorem node111_ok : node111.valid bad endpoint (put lower 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3)=true := by decide +kernel

def node13 : Tree 2205 125 := .branch 5 3 node14 node111
theorem node13_ok : node13.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node14_ok,node111_ok⟩

def node112 : Tree 2205 125 := (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 5)) (.branch 0 3 (.branch 1 6 .skip (.bad 204)) (.bad 203)))) (.bad 81)) (.bad 80)) (.bad 79)) (.bad 78)) (.bad 51))
theorem node112_ok : node112.valid bad endpoint (put lower 5 4) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1)=true := by decide +kernel

def node12 : Tree 2205 125 := .branch 5 4 node13 node112
theorem node12_ok : node12.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node13_ok,node112_ok⟩

def node113 : Tree 2205 125 := (.branch 5 2 (.branch 6 1 (.branch 8 1 (.branch 4 2 (.branch 9 1 (.branch 4 1 (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 10 (.branch 5 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 206)) (.bad 208)))) (.branch 0 3 (.branch 5 1 .skip (.bad 206)) .skip)))) (.branch 5 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 209))) (.bad 205))) (.bad 207))) (.bad 99)) (.bad 57)) (.bad 98)) (.bad 82)) (.bad 73))
theorem node113_ok : node113.valid bad endpoint (put lower 7 2) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1)=true := by decide +kernel

def node11 : Tree 2205 125 := .branch 7 2 node12 node113
theorem node11_ok : node11.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node12_ok,node113_ok⟩

def node114 : Tree 2205 125 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 211))) (.branch 0 1 (.branch 1 9 .skip (.bad 7)) (.bad 210))))) (.bad 102)) (.bad 94)) (.bad 84)) (.bad 70)) (.bad 54))
theorem node114_ok : node114.valid bad endpoint (put lower 9 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1)=true := by decide +kernel

def node10 : Tree 2205 125 := .branch 9 2 node11 node114
theorem node10_ok : node10.valid bad endpoint lower (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node11_ok,node114_ok⟩

def node115 : Tree 2205 125 := (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 6 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 1 .skip (.branch 1 8 .skip (.branch 0 5 (.branch 1 9 .skip (.bad 212)) .skip)))) (.bad 107)) (.bad 83)) (.bad 93)) (.bad 69)) (.bad 53))
theorem node115_ok : node115.valid bad endpoint (put lower 8 2) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0)=true := by decide +kernel

def node9 : Tree 2205 125 := .branch 8 2 node10 node115
theorem node9_ok : node9.valid bad endpoint lower (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node10_ok,node115_ok⟩

def node116 : Tree 2205 125 := (.branch 7 1 (.branch 8 1 (.branch 5 2 (.branch 4 2 (.branch 9 1 (.branch 5 1 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 6 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 4 1 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 218))) (.bad 216)))) (.branch 0 3 (.branch 6 1 .skip (.bad 214)) .skip))) (.branch 4 1 (.branch 6 1 .skip (.bad 214)) (.branch 0 1 (.branch 6 1 .skip (.bad 216)) (.bad 219)))) (.branch 4 1 (.branch 6 1 (.branch 1 5 .skip (.branch 1 8 .skip (.branch 0 3 (.branch 1 9 .skip (.bad 213)) (.bad 220)))) (.bad 217)) (.bad 215))) (.bad 111)) (.bad 61)) (.bad 76)) (.bad 104)) (.bad 95))
theorem node116_ok : node116.valid bad endpoint (put lower 12 1) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0)=true := by decide +kernel

def node8 : Tree 2205 125 := .branch 12 1 node9 node116
theorem node8_ok : node8.valid bad endpoint lower (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node9_ok,node116_ok⟩

def node117 : Tree 2205 125 := (.branch 8 1 (.branch 5 2 (.branch 9 1 (.branch 7 2 (.branch 1 10 (.branch 5 1 (.branch 6 1 (.branch 12 1 (.branch 7 1 (.branch 4 2 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 232))) (.branch 0 1 (.branch 1 8 .skip (.bad 222)) (.bad 231))))) (.branch 4 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 9 .skip (.bad 224)) (.branch 1 7 .skip (.bad 233)))) (.bad 227))) (.bad 118)) (.branch 4 1 (.branch 7 1 (.branch 12 1 (.branch 1 9 (.branch 0 3 .skip (.branch 1 8 .skip (.bad 234))) (.bad 223)) (.bad 118)) (.bad 230)) (.bad 226))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 9 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 0 1 .skip (.bad 235))) (.bad 118)) (.bad 229)) (.bad 228)) (.bad 225))) (.branch 0 3 (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 0 1 .skip (.branch 5 1 .skip (.bad 235))) (.bad 118)) (.bad 224)) (.bad 223)) (.bad 221)) .skip)) (.bad 101)) (.bad 110)) (.bad 75)) (.bad 103))
theorem node117_ok : node117.valid bad endpoint (put lower 11 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0)=true := by decide +kernel

def node7 : Tree 2205 125 := .branch 11 1 node8 node117
theorem node7_ok : node7.valid bad endpoint lower (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node8_ok,node117_ok⟩

def node124 : Tree 2205 125 := (.branch 7 1 (.branch 8 1 (.branch 12 1 (.branch 4 2 (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 10 (.branch 4 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 5 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 6 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 250)) (.bad 251))))) (.branch 0 3 (.branch 5 1 .skip (.bad 237)) .skip)))) (.branch 5 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 252))) (.bad 236))) (.bad 243))) (.bad 115)) (.branch 4 1 (.branch 5 1 (.branch 12 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 254))) (.branch 0 1 (.branch 1 9 .skip (.bad 239)) (.bad 253))))) (.bad 115)) (.bad 246)) (.bad 242))) (.branch 4 1 (.branch 5 1 (.branch 8 1 (.branch 12 1 (.branch 1 5 .skip (.branch 1 8 .skip (.branch 0 3 (.branch 1 9 .skip (.bad 238)) (.bad 255)))) (.bad 115)) (.bad 249)) (.bad 245)) (.bad 241)))
theorem node124_ok : node124.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0) 7 1) 8 1) 6 0)=true := by decide +kernel

def node125 : Tree 2205 125 := (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 .skip (.branch 1 8 .skip (.branch 0 5 (.branch 1 9 .skip (.bad 256)) .skip)))) (.bad 115)) (.bad 248)) (.bad 247)) (.bad 244)) (.bad 240))
theorem node125_ok : node125.valid bad endpoint (put (put lower 10 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0) 7 1) 8 1)=true := by decide +kernel

def node123 : Tree 2205 125 := .branch 6 1 node124 node125
theorem node123_ok : node123.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0) 7 1) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node124_ok,node125_ok⟩

def node126 : Tree 2205 125 := (.bad 108)
theorem node126_ok : node126.valid bad endpoint (put (put lower 10 1) 8 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0) 7 1)=true := by decide +kernel

def node122 : Tree 2205 125 := .branch 8 2 node123 node126
theorem node122_ok : node122.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node123_ok,node126_ok⟩

def node127 : Tree 2205 125 := (.bad 100)
theorem node127_ok : node127.valid bad endpoint (put (put lower 10 1) 7 2) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0)=true := by decide +kernel

def node121 : Tree 2205 125 := .branch 7 2 node122 node127
theorem node121_ok : node121.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node122_ok,node127_ok⟩

def node128 : Tree 2205 125 := (.bad 114)
theorem node128_ok : node128.valid bad endpoint (put (put lower 10 1) 11 1) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0)=true := by decide +kernel

def node120 : Tree 2205 125 := .branch 11 1 node121 node128
theorem node120_ok : node120.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node121_ok,node128_ok⟩
end Exhaustive50

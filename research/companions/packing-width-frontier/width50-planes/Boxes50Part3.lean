import Bounds50
import Boxes50Part2
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node129 : Tree 2205 125 := (.bad 109)
theorem node129_ok : node129.valid bad endpoint (put (put lower 10 1) 9 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1)=true := by decide +kernel

def node119 : Tree 2205 125 := .branch 9 1 node120 node129
theorem node119_ok : node119.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node120_ok,node129_ok⟩

def node130 : Tree 2205 125 := (.bad 74)
theorem node130_ok : node130.valid bad endpoint (put (put lower 10 1) 5 2) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1)=true := by decide +kernel

def node118 : Tree 2205 125 := .branch 5 2 node119 node130
theorem node118_ok : node118.valid bad endpoint (put lower 10 1) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node119_ok,node130_ok⟩

def node6 : Tree 2205 125 := .branch 10 1 node7 node118
theorem node6_ok : node6.valid bad endpoint lower (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node7_ok,node118_ok⟩

def node132 : Tree 2205 125 := (.branch 5 2 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 7 2 (.branch 1 10 (.branch 5 1 (.branch 6 3 (.branch 12 1 (.branch 7 1 (.branch 1 5 .skip (.branch 4 1 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 4 2 .skip (.bad 264))) (.branch 1 9 (.branch 4 2 (.branch 0 5 (.branch 0 4 .skip (.branch 1 8 .skip .skip)) .skip) (.bad 258)) (.bad 257))))) (.branch 4 1 (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 266))) (.branch 0 1 (.branch 1 8 .skip (.bad 260)) (.bad 265)))) (.bad 262))) (.bad 91)) (.branch 4 1 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 1 7 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 6)) (.bad 267)))) (.bad 91)) (.bad 92)) (.bad 52))) (.branch 4 1 (.branch 6 3 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 .skip (.branch 1 7 .skip (.branch 0 5 (.branch 1 8 .skip (.bad 268)) .skip)))) (.bad 91)) (.bad 263)) (.bad 68)) (.bad 261))) (.branch 0 3 (.branch 4 1 (.branch 5 1 (.branch 6 3 (.branch 7 1 (.branch 12 1 .skip (.bad 91)) (.bad 260)) (.bad 6)) (.bad 259)) (.bad 257)) .skip)) (.bad 82)) (.bad 90)) (.bad 89)) (.bad 88)) (.bad 72))
theorem node132_ok : node132.valid bad endpoint (put lower 6 2) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2) 8 0)=true := by decide +kernel

def node133 : Tree 2205 125 := (.bad 87)
theorem node133_ok : node133.valid bad endpoint (put (put lower 6 2) 8 1) (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2)=true := by decide +kernel

def node131 : Tree 2205 125 := .branch 8 1 node132 node133
theorem node131_ok : node131.valid bad endpoint (put lower 6 2) (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node132_ok,node133_ok⟩

def node5 : Tree 2205 125 := .branch 6 2 node6 node131
theorem node5_ok : node5.valid bad endpoint lower (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node6_ok,node131_ok⟩

def node143 : Tree 2205 125 := (.branch 7 1 (.branch 8 1 (.branch 12 1 (.branch 5 1 (.branch 1 5 .skip (.branch 4 5 (.branch 1 7 .skip (.branch 0 1 .skip (.branch 4 4 .skip (.branch 0 3 (.branch 1 9 .skip (.bad 277)) (.branch 0 4 (.branch 1 8 .skip (.bad 279)) (.bad 278)))))) (.branch 0 3 (.branch 1 6 .skip (.bad 4)) (.bad 276)))) (.branch 1 1 .skip (.branch 1 2 .skip (.branch 1 9 (.branch 1 8 (.branch 4 4 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 281)))) (.branch 1 7 (.branch 4 5 (.branch 0 3 (.branch 1 6 .skip (.bad 280)) (.branch 1 4 .skip (.bad 282))) (.bad 64)) (.bad 280))) (.bad 270)) (.bad 270))))) (.bad 61)) (.branch 4 4 (.branch 5 1 (.branch 1 5 (.branch 12 1 .skip (.bad 104)) (.branch 0 3 (.branch 1 7 (.branch 12 1 .skip (.bad 104)) (.bad 273)) (.bad 283))) (.bad 130)) (.bad 67))) (.branch 4 4 (.branch 5 1 (.branch 8 1 (.branch 1 5 (.branch 12 1 .skip (.bad 95)) (.branch 1 7 (.branch 12 1 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 284))) (.bad 95)) (.bad 272))) (.bad 139)) (.bad 275)) (.bad 66)))
theorem node143_ok : node143.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1) 8 1) 1 9) 6 0)=true := by decide +kernel

def node144 : Tree 2205 125 := (.branch 4 4 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 12 1 (.branch 1 5 .skip (.branch 1 7 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 286))) (.branch 0 1 (.branch 1 9 .skip (.bad 271)) (.bad 285)))) (.bad 216)) (.bad 131)) (.bad 138)) (.bad 274)) (.bad 65))
theorem node144_ok : node144.valid bad endpoint (put (put lower 4 3) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1) 8 1) 1 9)=true := by decide +kernel

def node142 : Tree 2205 125 := .branch 6 1 node143 node144
theorem node142_ok : node142.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1) 8 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node143_ok,node144_ok⟩

def node145 : Tree 2205 125 := (.branch 0 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 12 1 .skip (.bad 61)) (.bad 273)) (.bad 272)) (.bad 271)) (.bad 270)) (.bad 269)) .skip)
theorem node145_ok : node145.valid bad endpoint (put (put lower 4 3) 1 10) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1) 8 1)=true := by decide +kernel

def node141 : Tree 2205 125 := .branch 1 10 node142 node145
theorem node141_ok : node141.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node142_ok,node145_ok⟩

def node146 : Tree 2205 125 := (.bad 53)
theorem node146_ok : node146.valid bad endpoint (put (put lower 4 3) 8 2) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1)=true := by decide +kernel

def node140 : Tree 2205 125 := .branch 8 2 node141 node146
theorem node140_ok : node140.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node141_ok,node146_ok⟩

def node147 : Tree 2205 125 := (.bad 57)
theorem node147_ok : node147.valid bad endpoint (put (put lower 4 3) 7 2) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0)=true := by decide +kernel

def node139 : Tree 2205 125 := .branch 7 2 node140 node147
theorem node139_ok : node139.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node140_ok,node147_ok⟩

def node148 : Tree 2205 125 := (.bad 60)
theorem node148_ok : node148.valid bad endpoint (put (put lower 4 3) 11 1) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0)=true := by decide +kernel

def node138 : Tree 2205 125 := .branch 11 1 node139 node148
theorem node138_ok : node138.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node139_ok,node148_ok⟩

def node149 : Tree 2205 125 := (.bad 59)
theorem node149_ok : node149.valid bad endpoint (put (put lower 4 3) 10 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0)=true := by decide +kernel

def node137 : Tree 2205 125 := .branch 10 1 node138 node149
theorem node137_ok : node137.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node138_ok,node149_ok⟩

def node150 : Tree 2205 125 := (.bad 58)
theorem node150_ok : node150.valid bad endpoint (put (put lower 4 3) 9 1) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1)=true := by decide +kernel

def node136 : Tree 2205 125 := .branch 9 1 node137 node150
theorem node136_ok : node136.valid bad endpoint (put lower 4 3) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node137_ok,node150_ok⟩

def node151 : Tree 2205 125 := (.bad 56)
theorem node151_ok : node151.valid bad endpoint (put (put lower 4 3) 6 2) (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1)=true := by decide +kernel

def node135 : Tree 2205 125 := .branch 6 2 node136 node151
theorem node135_ok : node135.valid bad endpoint (put lower 4 3) (put (put (put (put (put upper 14 0) 2 0) 13 0) 3 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node136_ok,node151_ok⟩

def node152 : Tree 2205 125 := (.bad 55)
theorem node152_ok : node152.valid bad endpoint (put (put lower 4 3) 5 2) (put (put (put (put upper 14 0) 2 0) 13 0) 3 0)=true := by decide +kernel

def node134 : Tree 2205 125 := .branch 5 2 node135 node152
theorem node134_ok : node134.valid bad endpoint (put lower 4 3) (put (put (put (put upper 14 0) 2 0) 13 0) 3 0)=true := Bool.and_eq_true_iff.mpr ⟨node135_ok,node152_ok⟩

def node4 : Tree 2205 125 := .branch 4 3 node5 node134
theorem node4_ok : node4.valid bad endpoint lower (put (put (put (put upper 14 0) 2 0) 13 0) 3 0)=true := Bool.and_eq_true_iff.mpr ⟨node5_ok,node134_ok⟩

def node175 : Tree 2205 125 := (.branch 4 1 (.branch 3 2 .skip (.branch 6 1 (.branch 7 1 .skip (.branch 9 1 .skip (.bad 317))) (.branch 9 1 .skip (.bad 316)))) (.branch 6 1 (.branch 7 1 (.branch 3 3 .skip (.branch 9 1 .skip (.bad 322))) (.branch 3 4 (.branch 9 1 .skip (.bad 137)) (.bad 323))) (.branch 9 1 (.branch 7 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 331))) (.branch 3 2 .skip (.bad 330))) (.bad 325))))
theorem node175_ok : node175.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 1 0)=true := by decide +kernel

def node177 : Tree 2205 125 := (.branch 3 2 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 5 1 (.branch 6 1 .skip (.bad 325)) (.bad 324)))) (.branch 6 1 (.branch 9 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 7 1 .skip (.bad 323)))) (.branch 5 1 (.branch 7 1 .skip (.bad 317)) (.branch 3 3 (.branch 4 1 .skip (.bad 324)) (.bad 335)))) (.branch 7 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 331))) (.bad 316)) (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.bad 321)) (.bad 330)) (.bad 319)))))
theorem node177_ok : node177.valid bad endpoint (put (put lower 3 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 1 1)=true := by decide +kernel

def node179 : Tree 2205 125 := (.branch 3 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 7 1 .skip (.bad 321)))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 138))) (.branch 6 1 (.branch 7 1 .skip (.bad 329)) (.bad 333)))) (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 9 1 .skip (.bad 322)))) (.branch 9 1 .skip (.bad 326))) (.branch 5 1 (.branch 9 1 .skip (.bad 317)) (.branch 4 1 (.branch 9 1 .skip (.bad 141)) (.bad 327)))) (.branch 7 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 331))) (.bad 316)) (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.bad 321)) (.bad 330)) (.bad 319)))))
theorem node179_ok : node179.valid bad endpoint (put (put (put lower 3 1) 1 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 1 2)=true := by decide +kernel

def node181 : Tree 2205 125 := (.branch 3 2 (.branch 4 2 (.branch 7 1 .skip (.branch 9 1 .skip (.branch 4 1 (.branch 5 1 .skip (.bad 141)) (.bad 137)))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 138))) (.branch 6 1 (.branch 7 1 .skip (.bad 329)) (.bad 333)))) (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 9 1 .skip (.branch 3 3 (.branch 4 2 .skip (.bad 326)) (.bad 322)))) (.branch 9 1 (.branch 5 1 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 328))) (.branch 4 1 .skip (.bad 327))) (.bad 317))) (.branch 7 1 (.branch 9 1 (.branch 4 2 (.branch 3 4 .skip (.branch 5 1 .skip (.bad 320))) (.branch 3 3 .skip (.bad 331))) (.bad 316)) (.branch 3 3 (.branch 4 1 (.branch 9 1 .skip (.bad 144)) (.bad 330)) (.bad 319)))))
theorem node181_ok : node181.valid bad endpoint (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 1 3)=true := by decide +kernel

def node183 : Tree 2205 125 := (.branch 3 2 (.branch 4 2 (.branch 9 1 .skip (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.bad 129))) (.branch 5 1 (.branch 6 1 .skip (.bad 325)) (.bad 324)))) (.branch 5 1 (.branch 9 1 .skip (.branch 6 1 (.branch 7 1 .skip (.bad 137)) (.bad 147))) (.branch 6 1 (.branch 7 1 .skip (.bad 329)) (.bad 333)))) (.branch 6 1 (.branch 9 1 (.branch 5 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 7 1 .skip (.bad 323)))) (.branch 7 1 (.branch 3 4 .skip (.branch 4 2 .skip (.bad 334))) (.branch 4 1 .skip (.bad 327)))) (.branch 4 2 (.branch 7 1 (.branch 4 1 (.branch 3 3 .skip (.branch 5 1 .skip (.bad 335))) (.branch 3 3 .skip (.bad 322))) (.bad 317)) (.bad 326))) (.branch 7 1 (.branch 9 1 (.branch 4 2 (.branch 3 4 .skip (.branch 5 1 .skip (.bad 320))) (.branch 3 3 (.branch 5 1 .skip (.bad 333)) (.bad 331))) (.bad 316)) (.branch 3 3 (.branch 4 1 (.branch 9 1 .skip (.bad 144)) (.bad 330)) (.bad 319)))))
theorem node183_ok : node183.valid bad endpoint (put (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 1 4)=true := by decide +kernel

def node185 : Tree 2205 125 := (.branch 4 1 (.branch 9 1 .skip (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 144))) (.branch 6 1 (.branch 7 1 .skip (.bad 141)) (.bad 129)))) (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 9 1 .skip (.bad 137))) (.branch 9 1 (.branch 4 2 .skip (.branch 7 1 .skip (.bad 138))) (.bad 325))) (.branch 9 1 (.branch 4 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad 146))) (.branch 6 1 (.branch 7 1 .skip (.bad 329)) (.bad 333))) (.bad 324))))
theorem node185_ok : node185.valid bad endpoint (put (put (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) 1 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0) 3 1)=true := by decide +kernel

def node186 : Tree 2205 125 := (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 5 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad 336)) (.bad 337))))) (.branch 4 1 (.branch 3 3 .skip (.branch 5 1 .skip (.bad 335))) (.branch 3 3 (.branch 4 2 (.branch 5 1 .skip (.bad 324)) (.bad 326)) (.bad 322)))) (.branch 5 1 (.branch 9 1 (.branch 3 4 (.branch 3 3 .skip (.branch 4 2 .skip (.bad 328))) (.branch 4 1 .skip (.bad 323))) (.bad 317)) (.branch 4 1 (.branch 3 4 (.branch 9 1 .skip (.bad 141)) (.bad 318)) (.bad 327)))) (.branch 7 1 (.branch 3 4 (.branch 9 1 (.branch 3 3 (.branch 4 2 .skip (.branch 5 1 .skip (.bad 333))) (.branch 5 1 (.branch 4 2 .skip (.bad 331)) (.branch 4 1 .skip (.bad 332)))) (.bad 316)) (.branch 4 1 (.branch 5 1 (.branch 9 1 .skip (.bad 316)) (.bad 320)) (.bad 343))) (.branch 3 3 (.branch 4 1 (.branch 5 1 (.branch 9 1 .skip (.bad 144)) (.bad 321)) (.bad 330)) (.bad 319))))
theorem node186_ok : node186.valid bad endpoint (put (put (put (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) 1 4) 1 5) 3 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0)=true := by decide +kernel

def node184 : Tree 2205 125 := .branch 3 2 node185 node186
theorem node184_ok : node184.valid bad endpoint (put (put (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) 1 4) 1 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node185_ok,node186_ok⟩

def node182 : Tree 2205 125 := .branch 1 5 node183 node184
theorem node182_ok : node182.valid bad endpoint (put (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) 1 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node183_ok,node184_ok⟩

def node180 : Tree 2205 125 := .branch 1 4 node181 node182
theorem node180_ok : node180.valid bad endpoint (put (put (put (put lower 3 1) 1 1) 1 2) 1 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node181_ok,node182_ok⟩

def node178 : Tree 2205 125 := .branch 1 3 node179 node180
theorem node178_ok : node178.valid bad endpoint (put (put (put lower 3 1) 1 1) 1 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1) 1 7) 1 6) 0 0)=true := Bool.and_eq_true_iff.mpr ⟨node179_ok,node180_ok⟩
end Exhaustive50

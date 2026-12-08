import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(1152+j.val<2893 → Valid (entry (1152+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(1160+j.val<2893 → Valid (entry (1160+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(1168+j.val<2893 → Valid (entry (1168+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(1176+j.val<2893 → Valid (entry (1176+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(1184+j.val<2893 → Valid (entry (1184+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(1192+j.val<2893 → Valid (entry (1192+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(1200+j.val<2893 → Valid (entry (1200+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(1208+j.val<2893 → Valid (entry (1208+j.val))) := by decide +kernel

theorem valid_part18 (j : Fin 64) : (1152+j.val<2893 → Valid (entry (1152+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 1152+j.val=1152+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (1152+8*a.val+b.val<2893 → Valid (entry (1152+8*a.val+b.val))) := by
    fin_cases a
    · exact section0_valid b
    · exact section1_valid b
    · exact section2_valid b
    · exact section3_valid b
    · exact section4_valid b
    · exact section5_valid b
    · exact section6_valid b
    · exact section7_valid b
  exact valid q r
end Exhaustive51

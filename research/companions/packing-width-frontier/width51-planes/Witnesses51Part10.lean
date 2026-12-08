import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(640+j.val<2893 → Valid (entry (640+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(648+j.val<2893 → Valid (entry (648+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(656+j.val<2893 → Valid (entry (656+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(664+j.val<2893 → Valid (entry (664+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(672+j.val<2893 → Valid (entry (672+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(680+j.val<2893 → Valid (entry (680+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(688+j.val<2893 → Valid (entry (688+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(696+j.val<2893 → Valid (entry (696+j.val))) := by decide +kernel

theorem valid_part10 (j : Fin 64) : (640+j.val<2893 → Valid (entry (640+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 640+j.val=640+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (640+8*a.val+b.val<2893 → Valid (entry (640+8*a.val+b.val))) := by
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

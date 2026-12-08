import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(320+j.val<2893 → Valid (entry (320+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(328+j.val<2893 → Valid (entry (328+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(336+j.val<2893 → Valid (entry (336+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(344+j.val<2893 → Valid (entry (344+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(352+j.val<2893 → Valid (entry (352+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(360+j.val<2893 → Valid (entry (360+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(368+j.val<2893 → Valid (entry (368+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(376+j.val<2893 → Valid (entry (376+j.val))) := by decide +kernel

theorem valid_part5 (j : Fin 64) : (320+j.val<2893 → Valid (entry (320+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 320+j.val=320+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (320+8*a.val+b.val<2893 → Valid (entry (320+8*a.val+b.val))) := by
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

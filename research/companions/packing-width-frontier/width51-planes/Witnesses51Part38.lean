import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(2432+j.val<2893 → Valid (entry (2432+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(2440+j.val<2893 → Valid (entry (2440+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(2448+j.val<2893 → Valid (entry (2448+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(2456+j.val<2893 → Valid (entry (2456+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(2464+j.val<2893 → Valid (entry (2464+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(2472+j.val<2893 → Valid (entry (2472+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(2480+j.val<2893 → Valid (entry (2480+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(2488+j.val<2893 → Valid (entry (2488+j.val))) := by decide +kernel

theorem valid_part38 (j : Fin 64) : (2432+j.val<2893 → Valid (entry (2432+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 2432+j.val=2432+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (2432+8*a.val+b.val<2893 → Valid (entry (2432+8*a.val+b.val))) := by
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

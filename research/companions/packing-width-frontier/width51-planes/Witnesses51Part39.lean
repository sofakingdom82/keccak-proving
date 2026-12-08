import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(2496+j.val<2893 → Valid (entry (2496+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(2504+j.val<2893 → Valid (entry (2504+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(2512+j.val<2893 → Valid (entry (2512+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(2520+j.val<2893 → Valid (entry (2520+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(2528+j.val<2893 → Valid (entry (2528+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(2536+j.val<2893 → Valid (entry (2536+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(2544+j.val<2893 → Valid (entry (2544+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(2552+j.val<2893 → Valid (entry (2552+j.val))) := by decide +kernel

theorem valid_part39 (j : Fin 64) : (2496+j.val<2893 → Valid (entry (2496+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 2496+j.val=2496+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (2496+8*a.val+b.val<2893 → Valid (entry (2496+8*a.val+b.val))) := by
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

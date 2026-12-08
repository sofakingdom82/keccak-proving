import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(1472+j.val<2205 → Valid (entry (1472+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(1480+j.val<2205 → Valid (entry (1480+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(1488+j.val<2205 → Valid (entry (1488+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(1496+j.val<2205 → Valid (entry (1496+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(1504+j.val<2205 → Valid (entry (1504+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(1512+j.val<2205 → Valid (entry (1512+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(1520+j.val<2205 → Valid (entry (1520+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(1528+j.val<2205 → Valid (entry (1528+j.val))) := by decide +kernel

theorem valid_part23 (j : Fin 64) : (1472+j.val<2205 → Valid (entry (1472+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 1472+j.val=1472+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (1472+8*a.val+b.val<2205 → Valid (entry (1472+8*a.val+b.val))) := by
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
end Exhaustive50

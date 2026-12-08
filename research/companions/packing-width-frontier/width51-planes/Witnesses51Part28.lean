import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(1792+j.val<2893 → Valid (entry (1792+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(1800+j.val<2893 → Valid (entry (1800+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(1808+j.val<2893 → Valid (entry (1808+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(1816+j.val<2893 → Valid (entry (1816+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(1824+j.val<2893 → Valid (entry (1824+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(1832+j.val<2893 → Valid (entry (1832+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(1840+j.val<2893 → Valid (entry (1840+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(1848+j.val<2893 → Valid (entry (1848+j.val))) := by decide +kernel

theorem valid_part28 (j : Fin 64) : (1792+j.val<2893 → Valid (entry (1792+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 1792+j.val=1792+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (1792+8*a.val+b.val<2893 → Valid (entry (1792+8*a.val+b.val))) := by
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

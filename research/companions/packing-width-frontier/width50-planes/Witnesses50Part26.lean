import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(1664+j.val<2205 → Valid (entry (1664+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(1672+j.val<2205 → Valid (entry (1672+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(1680+j.val<2205 → Valid (entry (1680+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(1688+j.val<2205 → Valid (entry (1688+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(1696+j.val<2205 → Valid (entry (1696+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(1704+j.val<2205 → Valid (entry (1704+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(1712+j.val<2205 → Valid (entry (1712+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(1720+j.val<2205 → Valid (entry (1720+j.val))) := by decide +kernel

theorem valid_part26 (j : Fin 64) : (1664+j.val<2205 → Valid (entry (1664+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 1664+j.val=1664+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (1664+8*a.val+b.val<2205 → Valid (entry (1664+8*a.val+b.val))) := by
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

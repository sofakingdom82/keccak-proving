import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(1600+j.val<2205 → Valid (entry (1600+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(1608+j.val<2205 → Valid (entry (1608+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(1616+j.val<2205 → Valid (entry (1616+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(1624+j.val<2205 → Valid (entry (1624+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(1632+j.val<2205 → Valid (entry (1632+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(1640+j.val<2205 → Valid (entry (1640+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(1648+j.val<2205 → Valid (entry (1648+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(1656+j.val<2205 → Valid (entry (1656+j.val))) := by decide +kernel

theorem valid_part25 (j : Fin 64) : (1600+j.val<2205 → Valid (entry (1600+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 1600+j.val=1600+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (1600+8*a.val+b.val<2205 → Valid (entry (1600+8*a.val+b.val))) := by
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

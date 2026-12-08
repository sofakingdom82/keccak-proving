import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(0+j.val<2205 → Valid (entry (0+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(8+j.val<2205 → Valid (entry (8+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(16+j.val<2205 → Valid (entry (16+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(24+j.val<2205 → Valid (entry (24+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(32+j.val<2205 → Valid (entry (32+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(40+j.val<2205 → Valid (entry (40+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(48+j.val<2205 → Valid (entry (48+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(56+j.val<2205 → Valid (entry (56+j.val))) := by decide +kernel

theorem valid_part0 (j : Fin 64) : (0+j.val<2205 → Valid (entry (0+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 0+j.val=0+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (0+8*a.val+b.val<2205 → Valid (entry (0+8*a.val+b.val))) := by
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

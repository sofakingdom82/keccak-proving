import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(384+j.val<2205 → Valid (entry (384+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(392+j.val<2205 → Valid (entry (392+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(400+j.val<2205 → Valid (entry (400+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(408+j.val<2205 → Valid (entry (408+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(416+j.val<2205 → Valid (entry (416+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(424+j.val<2205 → Valid (entry (424+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(432+j.val<2205 → Valid (entry (432+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(440+j.val<2205 → Valid (entry (440+j.val))) := by decide +kernel

theorem valid_part6 (j : Fin 64) : (384+j.val<2205 → Valid (entry (384+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 384+j.val=384+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (384+8*a.val+b.val<2205 → Valid (entry (384+8*a.val+b.val))) := by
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

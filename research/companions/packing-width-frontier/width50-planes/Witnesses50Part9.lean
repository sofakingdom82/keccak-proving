import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(576+j.val<2205 → Valid (entry (576+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(584+j.val<2205 → Valid (entry (584+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(592+j.val<2205 → Valid (entry (592+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(600+j.val<2205 → Valid (entry (600+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(608+j.val<2205 → Valid (entry (608+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(616+j.val<2205 → Valid (entry (616+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(624+j.val<2205 → Valid (entry (624+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(632+j.val<2205 → Valid (entry (632+j.val))) := by decide +kernel

theorem valid_part9 (j : Fin 64) : (576+j.val<2205 → Valid (entry (576+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 576+j.val=576+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (576+8*a.val+b.val<2205 → Valid (entry (576+8*a.val+b.val))) := by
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

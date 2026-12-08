import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(192+j.val<2893 → Valid (entry (192+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(200+j.val<2893 → Valid (entry (200+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(208+j.val<2893 → Valid (entry (208+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(216+j.val<2893 → Valid (entry (216+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(224+j.val<2893 → Valid (entry (224+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(232+j.val<2893 → Valid (entry (232+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(240+j.val<2893 → Valid (entry (240+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(248+j.val<2893 → Valid (entry (248+j.val))) := by decide +kernel

theorem valid_part3 (j : Fin 64) : (192+j.val<2893 → Valid (entry (192+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 192+j.val=192+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (192+8*a.val+b.val<2893 → Valid (entry (192+8*a.val+b.val))) := by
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

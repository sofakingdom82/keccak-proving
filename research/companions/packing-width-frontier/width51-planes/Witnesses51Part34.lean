import Data51
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(2176+j.val<2893 → Valid (entry (2176+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(2184+j.val<2893 → Valid (entry (2184+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(2192+j.val<2893 → Valid (entry (2192+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(2200+j.val<2893 → Valid (entry (2200+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(2208+j.val<2893 → Valid (entry (2208+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(2216+j.val<2893 → Valid (entry (2216+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(2224+j.val<2893 → Valid (entry (2224+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(2232+j.val<2893 → Valid (entry (2232+j.val))) := by decide +kernel

theorem valid_part34 (j : Fin 64) : (2176+j.val<2893 → Valid (entry (2176+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 2176+j.val=2176+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (2176+8*a.val+b.val<2893 → Valid (entry (2176+8*a.val+b.val))) := by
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

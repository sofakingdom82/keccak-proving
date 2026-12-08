import Data50
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem section0_valid : ∀ j : Fin 8,(704+j.val<2205 → Valid (entry (704+j.val))) := by decide +kernel
private theorem section1_valid : ∀ j : Fin 8,(712+j.val<2205 → Valid (entry (712+j.val))) := by decide +kernel
private theorem section2_valid : ∀ j : Fin 8,(720+j.val<2205 → Valid (entry (720+j.val))) := by decide +kernel
private theorem section3_valid : ∀ j : Fin 8,(728+j.val<2205 → Valid (entry (728+j.val))) := by decide +kernel
private theorem section4_valid : ∀ j : Fin 8,(736+j.val<2205 → Valid (entry (736+j.val))) := by decide +kernel
private theorem section5_valid : ∀ j : Fin 8,(744+j.val<2205 → Valid (entry (744+j.val))) := by decide +kernel
private theorem section6_valid : ∀ j : Fin 8,(752+j.val<2205 → Valid (entry (752+j.val))) := by decide +kernel
private theorem section7_valid : ∀ j : Fin 8,(760+j.val<2205 → Valid (entry (760+j.val))) := by decide +kernel

theorem valid_part11 (j : Fin 64) : (704+j.val<2205 → Valid (entry (704+j.val))) := by
  let q : Fin 8 := ⟨j.val/8,by have := j.isLt; omega⟩
  let r : Fin 8 := ⟨j.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 704+j.val=704+8*q.val+r.val := by dsimp [q,r]; omega
  rw [split]
  have valid (a : Fin 8) (b : Fin 8) : (704+8*a.val+b.val<2205 → Valid (entry (704+8*a.val+b.val))) := by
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

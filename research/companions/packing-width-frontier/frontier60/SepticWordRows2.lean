import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t2_0 : ∀ l r,test 2 0 l r=true := by decide +kernel
theorem t2_1 : ∀ l r,test 2 1 l r=true := by decide +kernel
theorem t2_3 : ∀ l r,test 2 3 l r=true := by decide +kernel
theorem t2_4 : ∀ l r,test 2 4 l r=true := by decide +kernel
theorem t2_5 : ∀ l r,test 2 5 l r=true := by decide +kernel
theorem t2_6 : ∀ l r,test 2 6 l r=true := by decide +kernel
theorem t2_7 : ∀ l r,test 2 7 l r=true := by decide +kernel
theorem w16 : ∀ u : Fin 4,simple (64+u.val) = decide (siteCount (64+u.val)≤1) := by decide +kernel
theorem w17 : ∀ u : Fin 4,simple (68+u.val) = decide (siteCount (68+u.val)≤1) := by decide +kernel
theorem w18 : ∀ u : Fin 4,simple (72+u.val) = decide (siteCount (72+u.val)≤1) := by decide +kernel
theorem w19 : ∀ u : Fin 4,simple (76+u.val) = decide (siteCount (76+u.val)≤1) := by decide +kernel
theorem w20 : ∀ u : Fin 4,simple (80+u.val) = decide (siteCount (80+u.val)≤1) := by decide +kernel
theorem w21 : ∀ u : Fin 4,simple (84+u.val) = decide (siteCount (84+u.val)≤1) := by decide +kernel
theorem w22 : ∀ u : Fin 4,simple (88+u.val) = decide (siteCount (88+u.val)≤1) := by decide +kernel
theorem w23 : ∀ u : Fin 4,simple (92+u.val) = decide (siteCount (92+u.val)≤1) := by decide +kernel
end SepticWordCheck

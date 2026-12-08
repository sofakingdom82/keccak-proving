import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t0_1 : ∀ l r,test 0 1 l r=true := by decide +kernel
theorem t0_2 : ∀ l r,test 0 2 l r=true := by decide +kernel
theorem t0_3 : ∀ l r,test 0 3 l r=true := by decide +kernel
theorem t0_4 : ∀ l r,test 0 4 l r=true := by decide +kernel
theorem t0_5 : ∀ l r,test 0 5 l r=true := by decide +kernel
theorem t0_6 : ∀ l r,test 0 6 l r=true := by decide +kernel
theorem t0_7 : ∀ l r,test 0 7 l r=true := by decide +kernel
theorem w0 : ∀ u : Fin 4,simple (0+u.val) = decide (siteCount (0+u.val)≤1) := by decide +kernel
theorem w1 : ∀ u : Fin 4,simple (4+u.val) = decide (siteCount (4+u.val)≤1) := by decide +kernel
theorem w2 : ∀ u : Fin 4,simple (8+u.val) = decide (siteCount (8+u.val)≤1) := by decide +kernel
theorem w3 : ∀ u : Fin 4,simple (12+u.val) = decide (siteCount (12+u.val)≤1) := by decide +kernel
theorem w4 : ∀ u : Fin 4,simple (16+u.val) = decide (siteCount (16+u.val)≤1) := by decide +kernel
theorem w5 : ∀ u : Fin 4,simple (20+u.val) = decide (siteCount (20+u.val)≤1) := by decide +kernel
theorem w6 : ∀ u : Fin 4,simple (24+u.val) = decide (siteCount (24+u.val)≤1) := by decide +kernel
theorem w7 : ∀ u : Fin 4,simple (28+u.val) = decide (siteCount (28+u.val)≤1) := by decide +kernel
end SepticWordCheck

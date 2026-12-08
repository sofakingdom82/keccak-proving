import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t6_0 : ∀ l r,test 6 0 l r=true := by decide +kernel
theorem t6_1 : ∀ l r,test 6 1 l r=true := by decide +kernel
theorem t6_2 : ∀ l r,test 6 2 l r=true := by decide +kernel
theorem t6_3 : ∀ l r,test 6 3 l r=true := by decide +kernel
theorem t6_4 : ∀ l r,test 6 4 l r=true := by decide +kernel
theorem t6_5 : ∀ l r,test 6 5 l r=true := by decide +kernel
theorem t6_7 : ∀ l r,test 6 7 l r=true := by decide +kernel
theorem w48 : ∀ u : Fin 4,simple (192+u.val) = decide (siteCount (192+u.val)≤1) := by decide +kernel
theorem w49 : ∀ u : Fin 4,simple (196+u.val) = decide (siteCount (196+u.val)≤1) := by decide +kernel
theorem w50 : ∀ u : Fin 4,simple (200+u.val) = decide (siteCount (200+u.val)≤1) := by decide +kernel
theorem w51 : ∀ u : Fin 4,simple (204+u.val) = decide (siteCount (204+u.val)≤1) := by decide +kernel
theorem w52 : ∀ u : Fin 4,simple (208+u.val) = decide (siteCount (208+u.val)≤1) := by decide +kernel
theorem w53 : ∀ u : Fin 4,simple (212+u.val) = decide (siteCount (212+u.val)≤1) := by decide +kernel
theorem w54 : ∀ u : Fin 4,simple (216+u.val) = decide (siteCount (216+u.val)≤1) := by decide +kernel
theorem w55 : ∀ u : Fin 4,simple (220+u.val) = decide (siteCount (220+u.val)≤1) := by decide +kernel
end SepticWordCheck

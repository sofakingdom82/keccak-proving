import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t3_0 : ∀ l r,test 3 0 l r=true := by decide +kernel
theorem t3_1 : ∀ l r,test 3 1 l r=true := by decide +kernel
theorem t3_2 : ∀ l r,test 3 2 l r=true := by decide +kernel
theorem t3_4 : ∀ l r,test 3 4 l r=true := by decide +kernel
theorem t3_5 : ∀ l r,test 3 5 l r=true := by decide +kernel
theorem t3_6 : ∀ l r,test 3 6 l r=true := by decide +kernel
theorem t3_7 : ∀ l r,test 3 7 l r=true := by decide +kernel
theorem w24 : ∀ u : Fin 4,simple (96+u.val) = decide (siteCount (96+u.val)≤1) := by decide +kernel
theorem w25 : ∀ u : Fin 4,simple (100+u.val) = decide (siteCount (100+u.val)≤1) := by decide +kernel
theorem w26 : ∀ u : Fin 4,simple (104+u.val) = decide (siteCount (104+u.val)≤1) := by decide +kernel
theorem w27 : ∀ u : Fin 4,simple (108+u.val) = decide (siteCount (108+u.val)≤1) := by decide +kernel
theorem w28 : ∀ u : Fin 4,simple (112+u.val) = decide (siteCount (112+u.val)≤1) := by decide +kernel
theorem w29 : ∀ u : Fin 4,simple (116+u.val) = decide (siteCount (116+u.val)≤1) := by decide +kernel
theorem w30 : ∀ u : Fin 4,simple (120+u.val) = decide (siteCount (120+u.val)≤1) := by decide +kernel
theorem w31 : ∀ u : Fin 4,simple (124+u.val) = decide (siteCount (124+u.val)≤1) := by decide +kernel
end SepticWordCheck

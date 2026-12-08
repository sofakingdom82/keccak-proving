import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t4_0 : ∀ l r,test 4 0 l r=true := by decide +kernel
theorem t4_1 : ∀ l r,test 4 1 l r=true := by decide +kernel
theorem t4_2 : ∀ l r,test 4 2 l r=true := by decide +kernel
theorem t4_3 : ∀ l r,test 4 3 l r=true := by decide +kernel
theorem t4_5 : ∀ l r,test 4 5 l r=true := by decide +kernel
theorem t4_6 : ∀ l r,test 4 6 l r=true := by decide +kernel
theorem t4_7 : ∀ l r,test 4 7 l r=true := by decide +kernel
theorem w32 : ∀ u : Fin 4,simple (128+u.val) = decide (siteCount (128+u.val)≤1) := by decide +kernel
theorem w33 : ∀ u : Fin 4,simple (132+u.val) = decide (siteCount (132+u.val)≤1) := by decide +kernel
theorem w34 : ∀ u : Fin 4,simple (136+u.val) = decide (siteCount (136+u.val)≤1) := by decide +kernel
theorem w35 : ∀ u : Fin 4,simple (140+u.val) = decide (siteCount (140+u.val)≤1) := by decide +kernel
theorem w36 : ∀ u : Fin 4,simple (144+u.val) = decide (siteCount (144+u.val)≤1) := by decide +kernel
theorem w37 : ∀ u : Fin 4,simple (148+u.val) = decide (siteCount (148+u.val)≤1) := by decide +kernel
theorem w38 : ∀ u : Fin 4,simple (152+u.val) = decide (siteCount (152+u.val)≤1) := by decide +kernel
theorem w39 : ∀ u : Fin 4,simple (156+u.val) = decide (siteCount (156+u.val)≤1) := by decide +kernel
end SepticWordCheck

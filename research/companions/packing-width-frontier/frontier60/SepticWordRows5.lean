import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t5_0 : ∀ l r,test 5 0 l r=true := by decide +kernel
theorem t5_1 : ∀ l r,test 5 1 l r=true := by decide +kernel
theorem t5_2 : ∀ l r,test 5 2 l r=true := by decide +kernel
theorem t5_3 : ∀ l r,test 5 3 l r=true := by decide +kernel
theorem t5_4 : ∀ l r,test 5 4 l r=true := by decide +kernel
theorem t5_6 : ∀ l r,test 5 6 l r=true := by decide +kernel
theorem t5_7 : ∀ l r,test 5 7 l r=true := by decide +kernel
theorem w40 : ∀ u : Fin 4,simple (160+u.val) = decide (siteCount (160+u.val)≤1) := by decide +kernel
theorem w41 : ∀ u : Fin 4,simple (164+u.val) = decide (siteCount (164+u.val)≤1) := by decide +kernel
theorem w42 : ∀ u : Fin 4,simple (168+u.val) = decide (siteCount (168+u.val)≤1) := by decide +kernel
theorem w43 : ∀ u : Fin 4,simple (172+u.val) = decide (siteCount (172+u.val)≤1) := by decide +kernel
theorem w44 : ∀ u : Fin 4,simple (176+u.val) = decide (siteCount (176+u.val)≤1) := by decide +kernel
theorem w45 : ∀ u : Fin 4,simple (180+u.val) = decide (siteCount (180+u.val)≤1) := by decide +kernel
theorem w46 : ∀ u : Fin 4,simple (184+u.val) = decide (siteCount (184+u.val)≤1) := by decide +kernel
theorem w47 : ∀ u : Fin 4,simple (188+u.val) = decide (siteCount (188+u.val)≤1) := by decide +kernel
end SepticWordCheck

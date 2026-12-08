import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t7_0 : ∀ l r,test 7 0 l r=true := by decide +kernel
theorem t7_1 : ∀ l r,test 7 1 l r=true := by decide +kernel
theorem t7_2 : ∀ l r,test 7 2 l r=true := by decide +kernel
theorem t7_3 : ∀ l r,test 7 3 l r=true := by decide +kernel
theorem t7_4 : ∀ l r,test 7 4 l r=true := by decide +kernel
theorem t7_5 : ∀ l r,test 7 5 l r=true := by decide +kernel
theorem t7_6 : ∀ l r,test 7 6 l r=true := by decide +kernel
theorem w56 : ∀ u : Fin 4,simple (224+u.val) = decide (siteCount (224+u.val)≤1) := by decide +kernel
theorem w57 : ∀ u : Fin 4,simple (228+u.val) = decide (siteCount (228+u.val)≤1) := by decide +kernel
theorem w58 : ∀ u : Fin 4,simple (232+u.val) = decide (siteCount (232+u.val)≤1) := by decide +kernel
theorem w59 : ∀ u : Fin 4,simple (236+u.val) = decide (siteCount (236+u.val)≤1) := by decide +kernel
theorem w60 : ∀ u : Fin 4,simple (240+u.val) = decide (siteCount (240+u.val)≤1) := by decide +kernel
theorem w61 : ∀ u : Fin 4,simple (244+u.val) = decide (siteCount (244+u.val)≤1) := by decide +kernel
theorem w62 : ∀ u : Fin 4,simple (248+u.val) = decide (siteCount (248+u.val)≤1) := by decide +kernel
theorem w63 : ∀ u : Fin 4,simple (252+u.val) = decide (siteCount (252+u.val)≤1) := by decide +kernel
end SepticWordCheck

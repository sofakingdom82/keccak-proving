import SepticWordCheck

namespace SepticWordCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem t1_0 : ∀ l r,test 1 0 l r=true := by decide +kernel
theorem t1_2 : ∀ l r,test 1 2 l r=true := by decide +kernel
theorem t1_3 : ∀ l r,test 1 3 l r=true := by decide +kernel
theorem t1_4 : ∀ l r,test 1 4 l r=true := by decide +kernel
theorem t1_5 : ∀ l r,test 1 5 l r=true := by decide +kernel
theorem t1_6 : ∀ l r,test 1 6 l r=true := by decide +kernel
theorem t1_7 : ∀ l r,test 1 7 l r=true := by decide +kernel
theorem w8 : ∀ u : Fin 4,simple (32+u.val) = decide (siteCount (32+u.val)≤1) := by decide +kernel
theorem w9 : ∀ u : Fin 4,simple (36+u.val) = decide (siteCount (36+u.val)≤1) := by decide +kernel
theorem w10 : ∀ u : Fin 4,simple (40+u.val) = decide (siteCount (40+u.val)≤1) := by decide +kernel
theorem w11 : ∀ u : Fin 4,simple (44+u.val) = decide (siteCount (44+u.val)≤1) := by decide +kernel
theorem w12 : ∀ u : Fin 4,simple (48+u.val) = decide (siteCount (48+u.val)≤1) := by decide +kernel
theorem w13 : ∀ u : Fin 4,simple (52+u.val) = decide (siteCount (52+u.val)≤1) := by decide +kernel
theorem w14 : ∀ u : Fin 4,simple (56+u.val) = decide (siteCount (56+u.val)≤1) := by decide +kernel
theorem w15 : ∀ u : Fin 4,simple (60+u.val) = decide (siteCount (60+u.val)≤1) := by decide +kernel
end SepticWordCheck

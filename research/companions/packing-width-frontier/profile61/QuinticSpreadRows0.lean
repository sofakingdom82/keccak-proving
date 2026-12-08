import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g0_1 : ∀ l r,testGrid 0 1 l r=true := by decide +kernel
theorem g0_2 : ∀ l r,testGrid 0 2 l r=true := by decide +kernel
theorem g0_3 : ∀ l r,testGrid 0 3 l r=true := by decide +kernel
theorem g0_4 : ∀ l r,testGrid 0 4 l r=true := by decide +kernel
theorem g0_5 : ∀ l r,testGrid 0 5 l r=true := by decide +kernel
theorem g0_6 : ∀ l r,testGrid 0 6 l r=true := by decide +kernel
theorem g0_7 : ∀ l r,testGrid 0 7 l r=true := by decide +kernel
end QuinticSpread

import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g6_0 : ∀ l r,testGrid 6 0 l r=true := by decide +kernel
theorem g6_1 : ∀ l r,testGrid 6 1 l r=true := by decide +kernel
theorem g6_2 : ∀ l r,testGrid 6 2 l r=true := by decide +kernel
theorem g6_3 : ∀ l r,testGrid 6 3 l r=true := by decide +kernel
theorem g6_4 : ∀ l r,testGrid 6 4 l r=true := by decide +kernel
theorem g6_5 : ∀ l r,testGrid 6 5 l r=true := by decide +kernel
theorem g6_7 : ∀ l r,testGrid 6 7 l r=true := by decide +kernel
end QuinticSpread

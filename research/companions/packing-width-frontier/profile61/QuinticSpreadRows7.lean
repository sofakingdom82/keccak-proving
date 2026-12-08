import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g7_0 : ∀ l r,testGrid 7 0 l r=true := by decide +kernel
theorem g7_1 : ∀ l r,testGrid 7 1 l r=true := by decide +kernel
theorem g7_2 : ∀ l r,testGrid 7 2 l r=true := by decide +kernel
theorem g7_3 : ∀ l r,testGrid 7 3 l r=true := by decide +kernel
theorem g7_4 : ∀ l r,testGrid 7 4 l r=true := by decide +kernel
theorem g7_5 : ∀ l r,testGrid 7 5 l r=true := by decide +kernel
theorem g7_6 : ∀ l r,testGrid 7 6 l r=true := by decide +kernel
end QuinticSpread

import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g5_0 : ∀ l r,testGrid 5 0 l r=true := by decide +kernel
theorem g5_1 : ∀ l r,testGrid 5 1 l r=true := by decide +kernel
theorem g5_2 : ∀ l r,testGrid 5 2 l r=true := by decide +kernel
theorem g5_3 : ∀ l r,testGrid 5 3 l r=true := by decide +kernel
theorem g5_4 : ∀ l r,testGrid 5 4 l r=true := by decide +kernel
theorem g5_6 : ∀ l r,testGrid 5 6 l r=true := by decide +kernel
theorem g5_7 : ∀ l r,testGrid 5 7 l r=true := by decide +kernel
end QuinticSpread

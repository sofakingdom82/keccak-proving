import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g3_0 : ∀ l r,testGrid 3 0 l r=true := by decide +kernel
theorem g3_1 : ∀ l r,testGrid 3 1 l r=true := by decide +kernel
theorem g3_2 : ∀ l r,testGrid 3 2 l r=true := by decide +kernel
theorem g3_4 : ∀ l r,testGrid 3 4 l r=true := by decide +kernel
theorem g3_5 : ∀ l r,testGrid 3 5 l r=true := by decide +kernel
theorem g3_6 : ∀ l r,testGrid 3 6 l r=true := by decide +kernel
theorem g3_7 : ∀ l r,testGrid 3 7 l r=true := by decide +kernel
end QuinticSpread

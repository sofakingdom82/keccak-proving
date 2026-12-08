import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g4_0 : ∀ l r,testGrid 4 0 l r=true := by decide +kernel
theorem g4_1 : ∀ l r,testGrid 4 1 l r=true := by decide +kernel
theorem g4_2 : ∀ l r,testGrid 4 2 l r=true := by decide +kernel
theorem g4_3 : ∀ l r,testGrid 4 3 l r=true := by decide +kernel
theorem g4_5 : ∀ l r,testGrid 4 5 l r=true := by decide +kernel
theorem g4_6 : ∀ l r,testGrid 4 6 l r=true := by decide +kernel
theorem g4_7 : ∀ l r,testGrid 4 7 l r=true := by decide +kernel
end QuinticSpread

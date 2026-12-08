import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g2_0 : ∀ l r,testGrid 2 0 l r=true := by decide +kernel
theorem g2_1 : ∀ l r,testGrid 2 1 l r=true := by decide +kernel
theorem g2_3 : ∀ l r,testGrid 2 3 l r=true := by decide +kernel
theorem g2_4 : ∀ l r,testGrid 2 4 l r=true := by decide +kernel
theorem g2_5 : ∀ l r,testGrid 2 5 l r=true := by decide +kernel
theorem g2_6 : ∀ l r,testGrid 2 6 l r=true := by decide +kernel
theorem g2_7 : ∀ l r,testGrid 2 7 l r=true := by decide +kernel
end QuinticSpread

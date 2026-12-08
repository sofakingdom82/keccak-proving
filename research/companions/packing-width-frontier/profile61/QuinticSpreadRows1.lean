import QuinticSpread
namespace QuinticSpread
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem g1_0 : ∀ l r,testGrid 1 0 l r=true := by decide +kernel
theorem g1_2 : ∀ l r,testGrid 1 2 l r=true := by decide +kernel
theorem g1_3 : ∀ l r,testGrid 1 3 l r=true := by decide +kernel
theorem g1_4 : ∀ l r,testGrid 1 4 l r=true := by decide +kernel
theorem g1_5 : ∀ l r,testGrid 1 5 l r=true := by decide +kernel
theorem g1_6 : ∀ l r,testGrid 1 6 l r=true := by decide +kernel
theorem g1_7 : ∀ l r,testGrid 1 7 l r=true := by decide +kernel
end QuinticSpread

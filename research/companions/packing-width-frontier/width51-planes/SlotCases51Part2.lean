import AvailableSites51
import FrontierPlane51
namespace SlotFilter51
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem omit2_6_18_41 : ¬AvailableSites51.Fits 5 6 18 41 0 4 1 := by decide +kernel

theorem omit2_10_18_37 : ¬AvailableSites51.Fits 5 10 18 37 0 4 1 := by decide +kernel

theorem omit2_12_18_37 : ¬AvailableSites51.Fits 5 12 18 37 0 4 1 := by decide +kernel
end SlotFilter51

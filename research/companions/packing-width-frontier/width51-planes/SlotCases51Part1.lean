import AvailableSites51
import FrontierPlane51
namespace SlotFilter51
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem omit1_6_10_35 : ¬AvailableSites51.Fits 5 6 10 35 0 4 2 := by decide +kernel

theorem omit1_6_10_49 : ¬AvailableSites51.Fits 5 6 10 49 0 4 2 := by decide +kernel

theorem omit1_6_24_35 : ¬AvailableSites51.Fits 5 6 24 35 0 4 2 := by decide +kernel

theorem omit1_6_24_41 : ¬AvailableSites51.Fits 5 6 24 41 0 4 2 := by decide +kernel

theorem omit1_10_20_35 : ¬AvailableSites51.Fits 5 10 20 35 0 4 2 := by decide +kernel

theorem omit1_10_20_37 : ¬AvailableSites51.Fits 5 10 20 37 0 4 2 := by decide +kernel

theorem omit1_12_20_35 : ¬AvailableSites51.Fits 5 12 20 35 0 4 2 := by decide +kernel

theorem omit1_12_20_37 : ¬AvailableSites51.Fits 5 12 20 37 0 4 2 := by decide +kernel
end SlotFilter51

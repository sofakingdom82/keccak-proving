import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at24 : check 5 24=true := by decide +kernel
private theorem at25 : check 5 25=true := by decide +kernel
private theorem at26 : check 5 26=true := by decide +kernel
private theorem at27 : check 5 27=true := by decide +kernel
private theorem at28 : check 5 28=true := by decide +kernel
private theorem at29 : check 5 29=true := by decide +kernel
private theorem at30 : check 5 30=true := by decide +kernel
private theorem at31 : check 5 31=true := by decide +kernel

theorem check5_3 : ∀ i : Fin 8,check 5 (24+i.val)=true := by
  intro i; fin_cases i
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31
end FrontierPlane51

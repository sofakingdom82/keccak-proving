import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at40 : check 5 40=true := by decide +kernel
private theorem at41 : check 5 41=true := by decide +kernel
private theorem at42 : check 5 42=true := by decide +kernel
private theorem at43 : check 5 43=true := by decide +kernel
private theorem at44 : check 5 44=true := by decide +kernel
private theorem at45 : check 5 45=true := by decide +kernel
private theorem at46 : check 5 46=true := by decide +kernel
private theorem at47 : check 5 47=true := by decide +kernel

theorem check5_5 : ∀ i : Fin 8,check 5 (40+i.val)=true := by
  intro i; fin_cases i
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
end FrontierPlane51

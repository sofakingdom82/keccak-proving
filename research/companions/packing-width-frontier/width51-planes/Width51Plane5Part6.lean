import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at48 : check 5 48=true := by decide +kernel
private theorem at49 : check 5 49=true := by decide +kernel
private theorem at50 : check 5 50=true := by decide +kernel
private theorem at51 : check 5 51=true := by decide +kernel
private theorem at52 : check 5 52=true := by decide +kernel
private theorem at53 : check 5 53=true := by decide +kernel
private theorem at54 : check 5 54=true := by decide +kernel
private theorem at55 : check 5 55=true := by decide +kernel

theorem check5_6 : ∀ i : Fin 8,check 5 (48+i.val)=true := by
  intro i; fin_cases i
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55
end FrontierPlane51

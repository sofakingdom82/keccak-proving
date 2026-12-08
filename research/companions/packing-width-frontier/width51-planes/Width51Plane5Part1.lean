import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at8 : check 5 8=true := by decide +kernel
private theorem at9 : check 5 9=true := by decide +kernel
private theorem at10 : check 5 10=true := by decide +kernel
private theorem at11 : check 5 11=true := by decide +kernel
private theorem at12 : check 5 12=true := by decide +kernel
private theorem at13 : check 5 13=true := by decide +kernel
private theorem at14 : check 5 14=true := by decide +kernel
private theorem at15 : check 5 15=true := by decide +kernel

theorem check5_1 : ∀ i : Fin 8,check 5 (8+i.val)=true := by
  intro i; fin_cases i
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
end FrontierPlane51

import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at0 : check 5 0=true := by decide +kernel
private theorem at1 : check 5 1=true := by decide +kernel
private theorem at2 : check 5 2=true := by decide +kernel
private theorem at3 : check 5 3=true := by decide +kernel
private theorem at4 : check 5 4=true := by decide +kernel
private theorem at5 : check 5 5=true := by decide +kernel
private theorem at6 : check 5 6=true := by decide +kernel
private theorem at7 : check 5 7=true := by decide +kernel

theorem check5_0 : ∀ i : Fin 8,check 5 (0+i.val)=true := by
  intro i; fin_cases i
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
end FrontierPlane51

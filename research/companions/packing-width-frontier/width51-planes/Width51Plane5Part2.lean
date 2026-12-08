import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at16 : check 5 16=true := by decide +kernel
private theorem at17 : check 5 17=true := by decide +kernel
private theorem at18 : check 5 18=true := by decide +kernel
private theorem at19 : check 5 19=true := by decide +kernel
private theorem at20 : check 5 20=true := by decide +kernel
private theorem at21 : check 5 21=true := by decide +kernel
private theorem at22 : check 5 22=true := by decide +kernel
private theorem at23 : check 5 23=true := by decide +kernel

theorem check5_2 : ∀ i : Fin 8,check 5 (16+i.val)=true := by
  intro i; fin_cases i
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
end FrontierPlane51

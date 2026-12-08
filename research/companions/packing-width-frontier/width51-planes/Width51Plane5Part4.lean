import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at32 : check 5 32=true := by decide +kernel
private theorem at33 : check 5 33=true := by decide +kernel
private theorem at34 : check 5 34=true := by decide +kernel
private theorem at35 : check 5 35=true := by decide +kernel
private theorem at36 : check 5 36=true := by decide +kernel
private theorem at37 : check 5 37=true := by decide +kernel
private theorem at38 : check 5 38=true := by decide +kernel
private theorem at39 : check 5 39=true := by decide +kernel

theorem check5_4 : ∀ i : Fin 8,check 5 (32+i.val)=true := by
  intro i; fin_cases i
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
end FrontierPlane51

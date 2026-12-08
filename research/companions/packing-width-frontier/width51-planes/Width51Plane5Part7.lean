import FrontierPlane51
namespace FrontierPlane51
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem at56 : check 5 56=true := by decide +kernel
private theorem at57 : check 5 57=true := by decide +kernel
private theorem at58 : check 5 58=true := by decide +kernel
private theorem at59 : check 5 59=true := by decide +kernel
private theorem at60 : check 5 60=true := by decide +kernel
private theorem at61 : check 5 61=true := by decide +kernel
private theorem at62 : check 5 62=true := by decide +kernel
private theorem at63 : check 5 63=true := by decide +kernel

theorem check5_7 : ∀ i : Fin 8,check 5 (56+i.val)=true := by
  intro i; fin_cases i
  · exact at56
  · exact at57
  · exact at58
  · exact at59
  · exact at60
  · exact at61
  · exact at62
  · exact at63
end FrontierPlane51

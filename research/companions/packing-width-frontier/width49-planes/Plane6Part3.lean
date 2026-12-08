import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at48 : check 6 48=true := by decide +kernel
private theorem at49 : check 6 49=true := by decide +kernel
private theorem at50 : check 6 50=true := by decide +kernel
private theorem at51 : check 6 51=true := by decide +kernel
private theorem at52 : check 6 52=true := by decide +kernel
private theorem at53 : check 6 53=true := by decide +kernel
private theorem at54 : check 6 54=true := by decide +kernel
private theorem at55 : check 6 55=true := by decide +kernel
private theorem at56 : check 6 56=true := by decide +kernel
private theorem at57 : check 6 57=true := by decide +kernel
private theorem at58 : check 6 58=true := by decide +kernel
private theorem at59 : check 6 59=true := by decide +kernel
private theorem at60 : check 6 60=true := by decide +kernel
private theorem at61 : check 6 61=true := by decide +kernel
private theorem at62 : check 6 62=true := by decide +kernel
private theorem at63 : check 6 63=true := by decide +kernel

theorem check6_3 : ∀ i : Fin 16,check 6 (48+i.val)=true := by
  intro i; fin_cases i
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55
  · exact at56
  · exact at57
  · exact at58
  · exact at59
  · exact at60
  · exact at61
  · exact at62
  · exact at63

#print axioms check6_3
end PlaneWords49

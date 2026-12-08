import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at64 : check 6 64=true := by decide +kernel
private theorem at65 : check 6 65=true := by decide +kernel
private theorem at66 : check 6 66=true := by decide +kernel
private theorem at67 : check 6 67=true := by decide +kernel
private theorem at68 : check 6 68=true := by decide +kernel
private theorem at69 : check 6 69=true := by decide +kernel
private theorem at70 : check 6 70=true := by decide +kernel
private theorem at71 : check 6 71=true := by decide +kernel
private theorem at72 : check 6 72=true := by decide +kernel
private theorem at73 : check 6 73=true := by decide +kernel
private theorem at74 : check 6 74=true := by decide +kernel
private theorem at75 : check 6 75=true := by decide +kernel
private theorem at76 : check 6 76=true := by decide +kernel
private theorem at77 : check 6 77=true := by decide +kernel
private theorem at78 : check 6 78=true := by decide +kernel
private theorem at79 : check 6 79=true := by decide +kernel

theorem check6_4 : ∀ i : Fin 16,check 6 (64+i.val)=true := by
  intro i; fin_cases i
  · exact at64
  · exact at65
  · exact at66
  · exact at67
  · exact at68
  · exact at69
  · exact at70
  · exact at71
  · exact at72
  · exact at73
  · exact at74
  · exact at75
  · exact at76
  · exact at77
  · exact at78
  · exact at79

#print axioms check6_4
end PlaneWords49

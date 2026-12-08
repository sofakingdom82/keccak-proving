import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at96 : check 6 96=true := by decide +kernel
private theorem at97 : check 6 97=true := by decide +kernel
private theorem at98 : check 6 98=true := by decide +kernel
private theorem at99 : check 6 99=true := by decide +kernel
private theorem at100 : check 6 100=true := by decide +kernel
private theorem at101 : check 6 101=true := by decide +kernel
private theorem at102 : check 6 102=true := by decide +kernel
private theorem at103 : check 6 103=true := by decide +kernel
private theorem at104 : check 6 104=true := by decide +kernel
private theorem at105 : check 6 105=true := by decide +kernel
private theorem at106 : check 6 106=true := by decide +kernel
private theorem at107 : check 6 107=true := by decide +kernel
private theorem at108 : check 6 108=true := by decide +kernel
private theorem at109 : check 6 109=true := by decide +kernel
private theorem at110 : check 6 110=true := by decide +kernel
private theorem at111 : check 6 111=true := by decide +kernel

theorem check6_6 : ∀ i : Fin 16,check 6 (96+i.val)=true := by
  intro i; fin_cases i
  · exact at96
  · exact at97
  · exact at98
  · exact at99
  · exact at100
  · exact at101
  · exact at102
  · exact at103
  · exact at104
  · exact at105
  · exact at106
  · exact at107
  · exact at108
  · exact at109
  · exact at110
  · exact at111

#print axioms check6_6
end PlaneWords49

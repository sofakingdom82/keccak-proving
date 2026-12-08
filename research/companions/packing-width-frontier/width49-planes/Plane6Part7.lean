import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at112 : check 6 112=true := by decide +kernel
private theorem at113 : check 6 113=true := by decide +kernel
private theorem at114 : check 6 114=true := by decide +kernel
private theorem at115 : check 6 115=true := by decide +kernel
private theorem at116 : check 6 116=true := by decide +kernel
private theorem at117 : check 6 117=true := by decide +kernel
private theorem at118 : check 6 118=true := by decide +kernel
private theorem at119 : check 6 119=true := by decide +kernel
private theorem at120 : check 6 120=true := by decide +kernel
private theorem at121 : check 6 121=true := by decide +kernel
private theorem at122 : check 6 122=true := by decide +kernel
private theorem at123 : check 6 123=true := by decide +kernel
private theorem at124 : check 6 124=true := by decide +kernel
private theorem at125 : check 6 125=true := by decide +kernel
private theorem at126 : check 6 126=true := by decide +kernel
private theorem at127 : check 6 127=true := by decide +kernel

theorem check6_7 : ∀ i : Fin 16,check 6 (112+i.val)=true := by
  intro i; fin_cases i
  · exact at112
  · exact at113
  · exact at114
  · exact at115
  · exact at116
  · exact at117
  · exact at118
  · exact at119
  · exact at120
  · exact at121
  · exact at122
  · exact at123
  · exact at124
  · exact at125
  · exact at126
  · exact at127

#print axioms check6_7
end PlaneWords49

import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at16 : check 6 16=true := by decide +kernel
private theorem at17 : check 6 17=true := by decide +kernel
private theorem at18 : check 6 18=true := by decide +kernel
private theorem at19 : check 6 19=true := by decide +kernel
private theorem at20 : check 6 20=true := by decide +kernel
private theorem at21 : check 6 21=true := by decide +kernel
private theorem at22 : check 6 22=true := by decide +kernel
private theorem at23 : check 6 23=true := by decide +kernel
private theorem at24 : check 6 24=true := by decide +kernel
private theorem at25 : check 6 25=true := by decide +kernel
private theorem at26 : check 6 26=true := by decide +kernel
private theorem at27 : check 6 27=true := by decide +kernel
private theorem at28 : check 6 28=true := by decide +kernel
private theorem at29 : check 6 29=true := by decide +kernel
private theorem at30 : check 6 30=true := by decide +kernel
private theorem at31 : check 6 31=true := by decide +kernel

theorem check6_1 : ∀ i : Fin 16,check 6 (16+i.val)=true := by
  intro i; fin_cases i
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31

#print axioms check6_1
end PlaneWords49

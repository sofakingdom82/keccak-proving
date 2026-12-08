import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at0 : check 6 0=true := by decide +kernel
private theorem at1 : check 6 1=true := by decide +kernel
private theorem at2 : check 6 2=true := by decide +kernel
private theorem at3 : check 6 3=true := by decide +kernel
private theorem at4 : check 6 4=true := by decide +kernel
private theorem at5 : check 6 5=true := by decide +kernel
private theorem at6 : check 6 6=true := by decide +kernel
private theorem at7 : check 6 7=true := by decide +kernel
private theorem at8 : check 6 8=true := by decide +kernel
private theorem at9 : check 6 9=true := by decide +kernel
private theorem at10 : check 6 10=true := by decide +kernel
private theorem at11 : check 6 11=true := by decide +kernel
private theorem at12 : check 6 12=true := by decide +kernel
private theorem at13 : check 6 13=true := by decide +kernel
private theorem at14 : check 6 14=true := by decide +kernel
private theorem at15 : check 6 15=true := by decide +kernel

theorem check6_0 : ∀ i : Fin 16,check 6 (0+i.val)=true := by
  intro i; fin_cases i
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15

#print axioms check6_0
end PlaneWords49

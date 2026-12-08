import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at32 : check 6 32=true := by decide +kernel
private theorem at33 : check 6 33=true := by decide +kernel
private theorem at34 : check 6 34=true := by decide +kernel
private theorem at35 : check 6 35=true := by decide +kernel
private theorem at36 : check 6 36=true := by decide +kernel
private theorem at37 : check 6 37=true := by decide +kernel
private theorem at38 : check 6 38=true := by decide +kernel
private theorem at39 : check 6 39=true := by decide +kernel
private theorem at40 : check 6 40=true := by decide +kernel
private theorem at41 : check 6 41=true := by decide +kernel
private theorem at42 : check 6 42=true := by decide +kernel
private theorem at43 : check 6 43=true := by decide +kernel
private theorem at44 : check 6 44=true := by decide +kernel
private theorem at45 : check 6 45=true := by decide +kernel
private theorem at46 : check 6 46=true := by decide +kernel
private theorem at47 : check 6 47=true := by decide +kernel

theorem check6_2 : ∀ i : Fin 16,check 6 (32+i.val)=true := by
  intro i; fin_cases i
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47

#print axioms check6_2
end PlaneWords49

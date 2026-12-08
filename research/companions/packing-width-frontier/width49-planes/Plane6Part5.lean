import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem at80 : check 6 80=true := by decide +kernel
private theorem at81 : check 6 81=true := by decide +kernel
private theorem at82 : check 6 82=true := by decide +kernel
private theorem at83 : check 6 83=true := by decide +kernel
private theorem at84 : check 6 84=true := by decide +kernel
private theorem at85 : check 6 85=true := by decide +kernel
private theorem at86 : check 6 86=true := by decide +kernel
private theorem at87 : check 6 87=true := by decide +kernel
private theorem at88 : check 6 88=true := by decide +kernel
private theorem at89 : check 6 89=true := by decide +kernel
private theorem at90 : check 6 90=true := by decide +kernel
private theorem at91 : check 6 91=true := by decide +kernel
private theorem at92 : check 6 92=true := by decide +kernel
private theorem at93 : check 6 93=true := by decide +kernel
private theorem at94 : check 6 94=true := by decide +kernel
private theorem at95 : check 6 95=true := by decide +kernel

theorem check6_5 : ∀ i : Fin 16,check 6 (80+i.val)=true := by
  intro i; fin_cases i
  · exact at80
  · exact at81
  · exact at82
  · exact at83
  · exact at84
  · exact at85
  · exact at86
  · exact at87
  · exact at88
  · exact at89
  · exact at90
  · exact at91
  · exact at92
  · exact at93
  · exact at94
  · exact at95

#print axioms check6_5
end PlaneWords49

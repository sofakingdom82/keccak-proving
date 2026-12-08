import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
theorem check5_5 : ∀ i : Fin 8,check 5 (40+i.val)=true := by decide +kernel
#print axioms check5_5
end PlaneWords49

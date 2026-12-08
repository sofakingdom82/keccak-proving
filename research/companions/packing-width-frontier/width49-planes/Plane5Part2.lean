import PlaneWords49
namespace PlaneWords49
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
theorem check5_2 : ∀ i : Fin 8,check 5 (16+i.val)=true := by decide +kernel
#print axioms check5_2
end PlaneWords49

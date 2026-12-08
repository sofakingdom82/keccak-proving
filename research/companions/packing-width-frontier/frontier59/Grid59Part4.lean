import Grid59Slice4T0
import Grid59Slice4T1
import Grid59Slice4T2
import Grid59Slice4T3
import Grid59Slice4T4
import Grid59Slice4T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case4 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 4+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 4 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice4T0 b c z bound
  · exact slice4T1 b c z bound
  · exact slice4T2 b c z bound
  · exact slice4T3 b c z bound
  · exact slice4T4 b c z bound
  · exact slice4T5 b c z bound

end
end Grid59

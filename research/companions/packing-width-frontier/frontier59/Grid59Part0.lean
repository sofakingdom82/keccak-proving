import Grid59Slice0T0
import Grid59Slice0T1
import Grid59Slice0T2
import Grid59Slice0T3
import Grid59Slice0T4
import Grid59Slice0T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case0 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 0+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 0 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice0T0 b c z bound
  · exact slice0T1 b c z bound
  · exact slice0T2 b c z bound
  · exact slice0T3 b c z bound
  · exact slice0T4 b c z bound
  · exact slice0T5 b c z bound

end
end Grid59

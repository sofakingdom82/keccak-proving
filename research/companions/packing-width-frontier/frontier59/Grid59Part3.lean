import Grid59Slice3T0
import Grid59Slice3T1
import Grid59Slice3T2
import Grid59Slice3T3
import Grid59Slice3T4
import Grid59Slice3T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case3 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 3+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 3 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice3T0 b c z bound
  · exact slice3T1 b c z bound
  · exact slice3T2 b c z bound
  · exact slice3T3 b c z bound
  · exact slice3T4 b c z bound
  · exact slice3T5 b c z bound

end
end Grid59

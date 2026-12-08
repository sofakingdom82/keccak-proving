import Grid59Slice1T0
import Grid59Slice1T1
import Grid59Slice1T2
import Grid59Slice1T3
import Grid59Slice1T4
import Grid59Slice1T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case1 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 1+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 1 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice1T0 b c z bound
  · exact slice1T1 b c z bound
  · exact slice1T2 b c z bound
  · exact slice1T3 b c z bound
  · exact slice1T4 b c z bound
  · exact slice1T5 b c z bound

end
end Grid59

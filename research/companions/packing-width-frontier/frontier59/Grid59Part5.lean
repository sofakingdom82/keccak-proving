import Grid59Slice5T0
import Grid59Slice5T1
import Grid59Slice5T2
import Grid59Slice5T3
import Grid59Slice5T4
import Grid59Slice5T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case5 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 5+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 5 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice5T0 b c z bound
  · exact slice5T1 b c z bound
  · exact slice5T2 b c z bound
  · exact slice5T3 b c z bound
  · exact slice5T4 b c z bound
  · exact slice5T5 b c z bound

end
end Grid59

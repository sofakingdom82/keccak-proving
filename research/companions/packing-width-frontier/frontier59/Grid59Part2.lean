import Grid59Slice2T0
import Grid59Slice2T1
import Grid59Slice2T2
import Grid59Slice2T3
import Grid59Slice2T4
import Grid59Slice2T5

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
theorem case2 (b : Fin 11) (c : Fin 16) (z : Fin 8) (t : Fin 6) (bound : 2+b.val≤11) : ∃ w : Certificate,Fits w.p (minimum 2 b.val c.val z.val t.val) := by
  fin_cases t
  · exact slice2T0 b c z bound
  · exact slice2T1 b c z bound
  · exact slice2T2 b c z bound
  · exact slice2T3 b c z bound
  · exact slice2T4 b c z bound
  · exact slice2T5 b c z bound

end
end Grid59

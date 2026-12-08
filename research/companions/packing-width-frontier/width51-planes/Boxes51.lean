import Boxes51Part41
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem integer_census (x : Row) (high : Fits x upper) (slots : x 0+x 1≤11) (many : 40≤loads x) (safe : ∀ i,¬Fits (bad i).p x) :
    ∃ i,x=endpoint i := by
  have low : Fits lower x := by intro j; fin_cases j <;> exact Nat.zero_le _
  exact node0.sound bad endpoint x slots many safe lower upper node0_ok low high

end Exhaustive51

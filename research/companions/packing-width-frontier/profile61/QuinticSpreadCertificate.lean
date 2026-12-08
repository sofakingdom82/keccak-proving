import QuinticSpreadRows0
import QuinticSpreadRows1
import QuinticSpreadRows2
import QuinticSpreadRows3
import QuinticSpreadRows4
import QuinticSpreadRows5
import QuinticSpreadRows6
import QuinticSpreadRows7

namespace QuinticSpread
open SepticWordCheck

theorem checked (a b : Key) (ne : a≠b) (l r : Line) : testGrid a b l r=true := by
  fin_cases a <;> fin_cases b
  · exact (ne rfl).elim
  · exact g0_1 l r
  · exact g0_2 l r
  · exact g0_3 l r
  · exact g0_4 l r
  · exact g0_5 l r
  · exact g0_6 l r
  · exact g0_7 l r
  · exact g1_0 l r
  · exact (ne rfl).elim
  · exact g1_2 l r
  · exact g1_3 l r
  · exact g1_4 l r
  · exact g1_5 l r
  · exact g1_6 l r
  · exact g1_7 l r
  · exact g2_0 l r
  · exact g2_1 l r
  · exact (ne rfl).elim
  · exact g2_3 l r
  · exact g2_4 l r
  · exact g2_5 l r
  · exact g2_6 l r
  · exact g2_7 l r
  · exact g3_0 l r
  · exact g3_1 l r
  · exact g3_2 l r
  · exact (ne rfl).elim
  · exact g3_4 l r
  · exact g3_5 l r
  · exact g3_6 l r
  · exact g3_7 l r
  · exact g4_0 l r
  · exact g4_1 l r
  · exact g4_2 l r
  · exact g4_3 l r
  · exact (ne rfl).elim
  · exact g4_5 l r
  · exact g4_6 l r
  · exact g4_7 l r
  · exact g5_0 l r
  · exact g5_1 l r
  · exact g5_2 l r
  · exact g5_3 l r
  · exact g5_4 l r
  · exact (ne rfl).elim
  · exact g5_6 l r
  · exact g5_7 l r
  · exact g6_0 l r
  · exact g6_1 l r
  · exact g6_2 l r
  · exact g6_3 l r
  · exact g6_4 l r
  · exact g6_5 l r
  · exact (ne rfl).elim
  · exact g6_7 l r
  · exact g7_0 l r
  · exact g7_1 l r
  · exact g7_2 l r
  · exact g7_3 l r
  · exact g7_4 l r
  · exact g7_5 l r
  · exact g7_6 l r
  · exact (ne rfl).elim

end QuinticSpread

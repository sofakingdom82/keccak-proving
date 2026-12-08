import ExactSite51
import PlaneResidues51

namespace AvailableSites51
open PlaceMaskModel (Site)
open ExactSite51 (available)
abbrev Exception := Option (Bool × Site)

/-- The Boolean records whether the block sharing the unique quadratic has
degree five. Other blocks must use the quadratic-free catalogue. -/
def permits (m a b c : Nat) (exc : Exception) (five : Bool) (j : Site) : Bool :=
  match exc with
  | none => available m (if five then 5 else 3) a b c false j
  | some (d,s) => if j=s then d==five && available m (if five then 5 else 3) a b c true j
      else available m (if five then 5 else 3) a b c false j

def sites (m a b c : Nat) (exc : Exception) (five : Bool) : Finset Site :=
  Finset.univ.filter fun j => permits m a b c exc five j=true

def Price (m a b c nc nq big : Nat) (exc : Exception) : Prop :=
  let C := sites m a b c exc false
  let Q := sites m a b c exc true
  let extra := if exc.isNone && !decide (PlaneResidues51.Covers m a b c) then 1 else 0
  nc≤C.card ∧ nq≤Q.card ∧ nc+nq≤(C∪Q).card ∧
    6≤min nq (Q.filter fun j => 5≤j.val).card+big+extra
instance (m a b c nc nq big : Nat) (exc : Exception) : Decidable (Price m a b c nc nq big exc) := by
  unfold Price; infer_instance

def Fits (m a b c nc nq big : Nat) := ∃ exc : Exception,Price m a b c nc nq big exc
instance (m a b c nc nq big : Nat) : Decidable (Fits m a b c nc nq big) := by unfold Fits; infer_instance

end AvailableSites51
